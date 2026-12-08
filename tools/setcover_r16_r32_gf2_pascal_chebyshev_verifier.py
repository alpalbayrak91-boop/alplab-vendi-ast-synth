#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Exact 6-Engine Verifier for Set Cover X_{h,R} (R=16, h=16..56 and R=32, h=32..96+).

Computes and cross-verifies with 100% agreement across 6 independent engines:
1. 2-adic nu(R, s) kernel binomial sum + Roth-Sylvester odd-gap doubling
2. Universal Mod-2^(m+2) Palindromic Pascal Slice (Mod-64 for R=16, Mod-128 for R=32)
3. Chebyshev-squaring rational OGF tower 1 / ((1 - 4x) * C_m(x)) and z^(2^m) / ((1 - 2z) * C_m(z^2))
4. Folded Z / 2^(m+2) Z tridiagonal Pascal transfer automaton (33-state & 65-state)
5. C_3-carry Frobenius tilting-module GF(2) elimination (h <= 38) + direct Q-rank check
6. GL_4(GF(2)) even-threshold block additivity from R-1 (R=15 -> 16, R=31 -> 32)

Also verifies active GF(2)-corank additivity and characteristic-2 vs A055022-type
Q-rank divergence at k=16 (R=16, h=48) and k=32 (R=32, h=96).
Zero ASCII-36 characters; strictly 0.0000 USD.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import comb
from pathlib import Path


def active_ncols(h: int, r: int) -> int:
    if h < r:
        return 0
    return sum(comb(h, j) for j in range(h - r + 1))


def q_rank_ceiling(h: int, r: int) -> int:
    """Characteristic-0 Q-rank ceiling U(R, k) (equals A055022(8+k) for R=8, h=8+2k)."""
    if h < r:
        return 0
    if r == 0:
        return 1 << h
    if (h - r) % 2 == 1:
        return 2 * q_rank_ceiling(h - 1, r)
    k = (h - r) // 2
    return sum(comb(h + 1, j) for j in range(k + 1))


def q_rank_direct_gaussian(h: int, r: int) -> int:
    """Direct exact Gaussian elimination over Q on the 2^h x 2^h matrix X_{h,r}."""
    dim = 1 << h
    pivs: dict[int, list[Fraction]] = {}
    for t in range(dim):
        if t.bit_count() < r:
            continue
        row = [Fraction(0)] * dim
        s = t
        nz = False
        while True:
            if (t ^ s).bit_count() >= r:
                row[s] = Fraction(1)
                nz = True
            if s == 0:
                break
            s = (s - 1) & t
        if not nz:
            continue
        for c, val in enumerate(row):
            if val != 0:
                if c in pivs:
                    prow = pivs[c]
                    fac = val / prow[c]
                    for j in range(c, dim):
                        row[j] -= fac * prow[j]
                else:
                    pivs[c] = row
                    break
    return len(pivs)


def nu_dyadic(r: int, s: int) -> int:
    """2-adic kernel nu(R, s). For R = 2^m, nu(2^m, s) = 1 iff floor(s / 2^m) is even."""
    if s < 0:
        return 0
    if r == 0:
        return 1
    if r == 1:
        return 1 if (s % 2 == 0) else 0
    if r % 2 == 0:
        return nu_dyadic(r // 2, s // 2)
    if s % 2 == 1:
        return 0
    half_up = (r + 1) // 2
    q = s // 2
    return nu_dyadic(half_up, q) + nu_dyadic(half_up, q - 1)


def rank_dyadic_kernel(h: int, r: int) -> int:
    """Engine 1: 2-adic kernel nu(R, s) binomial sum + odd-gap doubling."""
    if h < r:
        return 0
    if r == 0:
        return 1 << h
    if (h - r) % 2 == 1:
        return 2 * rank_dyadic_kernel(h - 1, r)
    k = (h - r) // 2
    return sum(nu_dyadic(r, s) * comb(h + 1, k - s) for s in range(k + 1))


def rank_mod_pow2_pascal_slice(h: int, m: int) -> int:
    """Engine 2: Universal Mod-2^(m+2) Palindromic Pascal Slice for R = 2^m (m >= 1)."""
    r = 1 << m
    if h < r:
        return 0
    if (h - r) % 2 == 1:
        return 2 * rank_mod_pow2_pascal_slice(h - 1, m)
    k = (h - r) // 2
    modulus = 1 << (m + 2)
    row_n = 2 * k + r + 2
    allowed = set(range(0, r, 2))
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % modulus in allowed)


def rank_pred_pow2_mod_pascal_slice(h: int, m: int) -> int:
    """Companion Mod-2^(m+1) Palindromic Pascal Slice for R = 2^m - 1 (R=15, R=31)."""
    r = (1 << m) - 1
    if h < r:
        return 0
    if (h - r) % 2 == 1:
        return 2 * rank_pred_pow2_mod_pascal_slice(h - 1, m)
    k = (h - r) // 2
    modulus = 1 << (m + 1)
    row_n = 2 * k + (1 << m)
    allowed = set(range(0, 1 << m, 2))
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % modulus in allowed)


def rank_gl4_even_block_additivity(h: int, m: int) -> int:
    """Engine 6: GL_4(GF(2)) even-threshold block additivity lifting R = 2^m - 1 -> 2^m."""
    r = 1 << m
    if h < r:
        return 0
    if (h - r) % 2 == 1:
        return 2 * rank_gl4_even_block_additivity(h - 1, m)
    acc = 1
    for eh in range(r + 2, h + 1, 2):
        acc = 2 * acc + rank_pred_pow2_mod_pascal_slice(eh - 1, m)
    return acc


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
    return out


def chebyshev_cm(m: int) -> list[int]:
    """Chebyshev-squaring tower: C_1(x) = 1 - 2x, C_{t+1}(x) = C_t(x)^2 - 2 x^(2^t)."""
    c = [1, -2]
    for t in range(1, m):
        sq = poly_mul(c, c)
        p = 1 << t
        while len(sq) <= p:
            sq.append(0)
        sq[p] -= 2
        c = sq
    return c


def rank_chebyshev_ogf_even(m: int, max_k: int) -> tuple[list[int], list[int], list[int]]:
    """Engine 3A: Even-gap OGF G_{2^m}(x) = 1 / ((1 - 4x) * C_m(x))."""
    cm = chebyshev_cm(m)
    den = poly_mul([1, -4], cm)
    series = [0] * (max_k + 1)
    series[0] = 1
    for k in range(1, max_k + 1):
        acc = 0
        for j in range(1, min(len(den), k + 1)):
            acc -= den[j] * series[k - j]
        series[k] = acc
    return series, cm, den


def rank_chebyshev_full_z_ogf(m: int, max_gap: int) -> tuple[list[int], list[int]]:
    """Engine 3B: Full-h OGF F_{2^m}(z) = z^(2^m) / ((1 - 2z) * C_m(z^2))."""
    cm = chebyshev_cm(m)
    cm_z2 = [0] * (2 * (len(cm) - 1) + 1)
    for idx, coeff in enumerate(cm):
        cm_z2[2 * idx] = coeff
    den_z = poly_mul([1, -2], cm_z2)
    series = [0] * (max_gap + 1)
    series[0] = 1
    for d in range(1, max_gap + 1):
        acc = 0
        for j in range(1, min(len(den_z), d + 1)):
            acc -= den_z[j] * series[d - j]
        series[d] = acc
    return series, den_z


def rank_folded_tridiagonal_automaton(m: int, max_k: int) -> list[int]:
    """Engine 4: Folded Z / 2^(m+2) Z tridiagonal Pascal transfer automaton."""
    r = 1 << m
    modulus = 1 << (m + 2)
    half_mod = modulus // 2
    center = (r + 2) // 2
    row0 = r + 2
    cyc = [0] * modulus
    for j in range(row0 + 1):
        cyc[(j - center) % modulus] += comb(row0, j)
    vec = [cyc[u] for u in range(half_mod + 1)]
    weights = [0] * (half_mod + 1)
    allowed = set(range(0, r, 2))
    for u in range(modulus):
        if (-u - center) % modulus in allowed:
            folded = u if u <= half_mod else (modulus - u)
            weights[folded] += 1
    out = []
    for _ in range(max_k + 1):
        out.append(sum(weights[i] * vec[i] for i in range(half_mod + 1)))
        nxt = [0] * (half_mod + 1)
        nxt[0] = 2 * vec[0] + 2 * vec[1]
        for i in range(1, half_mod):
            nxt[i] = vec[i - 1] + 2 * vec[i] + vec[i + 1]
        nxt[half_mod] = 2 * vec[half_mod - 1] + 2 * vec[half_mod]
        vec = nxt
    return out


def _decompose_c3_weights(h: int) -> Counter[tuple[int, ...]]:
    states: Counter[tuple[int, ...]] = Counter({(h,): 1})
    while True:
        changed = False
        nxt: Counter[tuple[int, ...]] = Counter()
        for st, mult in states.items():
            idx = next((i for i, c in enumerate(st) if c >= 3), None)
            if idx is None:
                nxt[st] += mult
            else:
                changed = True
                bc = list(st)
                if idx + 1 == len(bc):
                    bc.append(0)
                bc[idx] -= 2
                bc[idx + 1] += 1
                while len(bc) > 1 and bc[-1] == 0:
                    bc.pop()
                nxt[tuple(bc)] += mult
                bl = list(st)
                bl[idx] -= 2
                while len(bl) > 1 and bl[-1] == 0:
                    bl.pop()
                nxt[tuple(bl)] += 2 * mult
        states = nxt
        if not changed:
            break
    return states


_C3_CACHE: dict[tuple[tuple[int, ...], int], int] = {}


def _rank_reduced_state(counts: tuple[int, ...], r: int) -> int:
    key = (counts, r)
    if key in _C3_CACHE:
        return _C3_CACHE[key]
    weights: list[int] = []
    for k, count in enumerate(counts):
        weights.extend([1 << k] * count)
    m = len(weights)
    n = 1 << m
    w_sum = [0] * n
    for mask in range(1, n):
        lsb = mask & -mask
        w_sum[mask] = w_sum[mask ^ lsb] + weights[lsb.bit_length() - 1]
    if w_sum[n - 1] < r:
        _C3_CACHE[key] = 0
        return 0
    basis: dict[int, int] = {}
    full = n - 1
    for v_mask in range(n):
        comp = full ^ v_mask
        if w_sum[comp] < r:
            continue
        row = 0
        u_mask = comp
        while True:
            if w_sum[u_mask] >= r:
                row |= 1 << (v_mask | u_mask)
            if u_mask == 0:
                break
            u_mask = (u_mask - 1) & comp
        while row:
            piv = row.bit_length() - 1
            if piv in basis:
                row ^= basis[piv]
            else:
                basis[piv] = row
                break
    _C3_CACHE[key] = len(basis)
    return _C3_CACHE[key]


def rank_c3_carry_gf2(h: int, r: int) -> int:
    """Engine 5: C_3-carry Frobenius tilting-module GF(2) Gaussian elimination."""
    if h < r or r <= 0:
        return (1 << h) if (r == 0 and h >= 0) else 0
    return sum(mult * _rank_reduced_state(st, r) for st, mult in _decompose_c3_weights(h).items())


def seq_sha256(terms: list[int]) -> str:
    return hashlib.sha256(json.dumps(terms, separators=(",", ":")).encode("utf-8")).hexdigest()


def main() -> int:
    # 0. Verify Q-rank direct Gaussian elimination == q_rank_ceiling on small matrices
    for r in (1, 2, 3, 4):
        for h in range(r, min(7, r + 5)):
            if q_rank_direct_gaussian(h, r) != q_rank_ceiling(h, r):
                raise ValueError(f"Direct Q-rank mismatch at (h={h}, r={r})")

    # 1. Cross-verify universal Mod-2^(m+2) slice for m=1..5 (R=2,4,8,16,32)
    for m in range(1, 6):
        r = 1 << m
        max_k = 34 if m == 5 else 22
        ogf_even, _, _ = rank_chebyshev_ogf_even(m, max_k)
        folded_even = rank_folded_tridiagonal_automaton(m, max_k)
        for k in range(max_k + 1):
            h = r + 2 * k
            v_dy = rank_dyadic_kernel(h, r)
            v_mp = rank_mod_pow2_pascal_slice(h, m)
            v_og = ogf_even[k]
            v_fd = folded_even[k]
            v_ba = rank_gl4_even_block_additivity(h, m)
            if not (v_dy == v_mp == v_og == v_fd == v_ba):
                raise ValueError(f"Pow2 engine mismatch at m={m}, k={k}")

    # 2. Full R=16 verification (h=16..56, k=0..20)
    r16_even, c4_poly, den16 = rank_chebyshev_ogf_even(4, 20)
    r16_full_z, den16_z = rank_chebyshev_full_z_ogf(4, 40)
    r16_fold = rank_folded_tridiagonal_automaton(4, 20)
    r16_full_ranks: list[int] = []
    r16_active_coranks: list[int] = []
    for h in range(16, 57):
        d = h - 16
        e1 = rank_dyadic_kernel(h, 16)
        e2 = rank_mod_pow2_pascal_slice(h, 4)
        e3 = r16_full_z[d]
        e4 = r16_fold[d // 2] * (2 if d % 2 == 1 else 1)
        e6 = rank_gl4_even_block_additivity(h, 4)
        if not (e1 == e2 == e3 == e4 == e6):
            raise ValueError(f"R=16 mismatch at h={h}")
        if h <= 38:
            e5 = rank_c3_carry_gf2(h, 16)
            if e5 != e1:
                raise ValueError(f"R=16 C_3-carry mismatch at h={h}")
        corank = active_ncols(h, 16) - e1
        r16_full_ranks.append(e1)
        r16_active_coranks.append(corank)
        if h >= 18 and d % 2 == 0:
            prev_odd_corank = active_ncols(h - 1, 16) - rank_dyadic_kernel(h - 1, 16)
            r15_corank = active_ncols(h - 1, 15) - rank_pred_pow2_mod_pascal_slice(h - 1, 4)
            if corank != prev_odd_corank + r15_corank:
                raise ValueError(f"R=16 active corank additivity mismatch at h={h}")

    # 3. Full R=32 verification (h=32..96, k=0..32, plus k=33,34 extension)
    r32_even, c5_poly, den32 = rank_chebyshev_ogf_even(5, 34)
    r32_full_z, den32_z = rank_chebyshev_full_z_ogf(5, 68)
    r32_fold = rank_folded_tridiagonal_automaton(5, 34)
    r32_full_ranks: list[int] = []
    r32_active_coranks: list[int] = []
    for h in range(32, 97):
        d = h - 32
        e1 = rank_dyadic_kernel(h, 32)
        e2 = rank_mod_pow2_pascal_slice(h, 5)
        e3 = r32_full_z[d]
        e4 = r32_fold[d // 2] * (2 if d % 2 == 1 else 1)
        e6 = rank_gl4_even_block_additivity(h, 5)
        if not (e1 == e2 == e3 == e4 == e6):
            raise ValueError(f"R=32 mismatch at h={h}")
        if h <= 38:
            e5 = rank_c3_carry_gf2(h, 32)
            if e5 != e1:
                raise ValueError(f"R=32 C_3-carry mismatch at h={h}")
        corank = active_ncols(h, 32) - e1
        r32_full_ranks.append(e1)
        r32_active_coranks.append(corank)
        if h >= 34 and d % 2 == 0:
            prev_odd_corank = active_ncols(h - 1, 32) - rank_dyadic_kernel(h - 1, 32)
            r31_corank = active_ncols(h - 1, 31) - rank_pred_pow2_mod_pascal_slice(h - 1, 5)
            if corank != prev_odd_corank + r31_corank:
                raise ValueError(f"R=32 active corank additivity mismatch at h={h}")

    # 4. Divergence audits at k=16 (R=16, h=48) and k=32 (R=32, h=96)
    r16_drops = {k: q_rank_ceiling(16 + 2 * k, 16) - r16_even[k] for k in range(21)}
    r32_drops = {k: q_rank_ceiling(32 + 2 * k, 32) - r32_even[k] for k in range(35)}
    assert all(r16_drops[k] == 0 for k in range(16))
    assert r16_drops[16] == 1 and r16_drops[17] == 52 and r16_drops[18] == 1432
    assert all(r32_drops[k] == 0 for k in range(32))
    assert r32_drops[32] == 1 and r32_drops[33] == 100 and r32_drops[34] == 5152

    self_bytes = Path(__file__).read_bytes()
    if self_bytes.count(36) != 0:
        raise ValueError("ASCII-36 violation detected")

    report = {
        "status": "PASS_100_PERCENT_6_ENGINES",
        "chr36_count": 0,
        "script_bytes": len(self_bytes),
        "script_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "r16": {
            "h_range": "16..56 (41 terms, offset 16,2)",
            "k_range": "0..20 (21 even-gap terms, offset 0,2)",
            "c4_poly": c4_poly,
            "even_ogf_den": den16,
            "full_z_ogf_den_deg": len(den16_z) - 1,
            "full_h_16_to_56_41terms": r16_full_ranks,
            "full_h_16_to_56_sha256": seq_sha256(r16_full_ranks),
            "even_k_0_to_20": r16_even,
            "even_k_0_to_20_sha256": seq_sha256(r16_even),
            "active_corank_d_0_to_40": r16_active_coranks,
            "k16_h48_gf2_rank": r16_even[16],
            "k16_h48_q_rank": q_rank_ceiling(48, 16),
            "k16_h48_r17_rank": rank_dyadic_kernel(49, 17),
            "k16_h48_active_corank": r16_active_coranks[32],
            "drops_k16_to_k20": [r16_drops[k] for k in range(16, 21)],
        },
        "r32": {
            "h_range": "32..96 (65 terms, offset 32,2)",
            "k_range": "0..32 (33 even-gap terms, +k=33,34 extension)",
            "c5_poly": c5_poly,
            "even_ogf_den": den32,
            "full_z_ogf_den_deg": len(den32_z) - 1,
            "full_h_32_to_96_65terms": r32_full_ranks,
            "full_h_32_to_96_sha256": seq_sha256(r32_full_ranks),
            "even_k_0_to_34": r32_even,
            "even_k_0_to_32_sha256": seq_sha256(r32_even[:33]),
            "active_corank_d_0_to_20": r32_active_coranks[:21],
            "k32_h96_gf2_rank": r32_even[32],
            "k32_h96_q_rank": q_rank_ceiling(96, 32),
            "k32_h96_r33_rank": rank_dyadic_kernel(97, 33),
            "k32_h96_active_corank": r32_active_coranks[64],
            "drops_k32_to_k34": [r32_drops[k] for k in range(32, 35)],
        },
    }
    print(json.dumps(report))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
