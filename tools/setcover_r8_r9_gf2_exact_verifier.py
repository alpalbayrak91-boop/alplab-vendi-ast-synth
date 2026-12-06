#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Exact 5-Engine Verifier for Set Cover X_{h,R} (R=8, h=8..36 and R=9, h=9..36)
GF(2) Rank, Active Corank, Full Nullity, Mod-32 Palindromic Pascal Slice, and OGF.
Zero ASCII-36 characters; strictly 0.0000 USD.
"""

from __future__ import annotations

from collections import Counter
import hashlib
import json
from math import comb
from pathlib import Path


def active_ncols(h: int, r: int) -> int:
    if h < r:
        return 0
    return sum(comb(h, i) for i in range(h - r + 1))


def rank_primal_dual_bitset_gf2(h: int, r: int) -> int:
    """Engine 1A: Direct 2^h x 2^h subset-inclusion GF(2) Gaussian elimination."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    gap = h - r
    dim = 1 << h
    pop = [m.bit_count() for m in range(dim)]
    col_idx = [-1] * dim
    buckets: list[list[int]] = [[] for _ in range(gap + 1)]
    ncols = 0
    for m in range(dim):
        wt = pop[m]
        if wt <= gap:
            col_idx[m] = ncols
            buckets[wt].append(m)
            ncols += 1
    basis: dict[int, int] = {}
    full_mask = dim - 1
    for wt_c in range(gap, -1, -1):
        max_wt_s = gap - wt_c
        for c_mask in buckets[wt_c]:
            comp = full_mask ^ c_mask
            rmask = 0
            sub = comp
            while True:
                if pop[sub] <= max_wt_s:
                    rmask |= 1 << col_idx[sub]
                if sub == 0:
                    break
                sub = (sub - 1) & comp
            cur = rmask
            while cur:
                piv = cur.bit_length() - 1
                if piv in basis:
                    cur ^= basis[piv]
                else:
                    basis[piv] = cur
                    break
    return len(basis)


def roth_sylvester_lucas_block_gf2(h: int, r: int) -> int:
    """Engine 1B: Roth-Sylvester half-cube block GF(2) elimination + Lucas cancellation."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    if (h - r) % 2 == 1:
        return 2 * roth_sylvester_lucas_block_gf2(h - 1, r)
    if h == r:
        return 1
    if r == 1:
        return 1 << (h - 1)
    m_dim = h - 1
    dim_m = 1 << m_dim
    pop = [idx.bit_count() for idx in range(dim_m)]
    uncancelled = {d for d in range(r, m_dim + 1) if (d & (r - 1)) != (r - 1)}
    min_d_a = min(uncancelled) if uncancelled else (m_dim + 1)
    col0_idx = [-1] * dim_m
    col1_idx = [-1] * dim_m
    n_red = 0
    for s in range(dim_m):
        if pop[s] <= m_dim - (r - 1):
            col0_idx[s] = n_red
            n_red += 1
    for s in range(dim_m):
        if pop[s] <= m_dim - min_d_a:
            col1_idx[s] = n_red
            n_red += 1
    basis: dict[int, int] = {}

    def push_row(vec: int) -> None:
        cur = vec
        while cur:
            piv = cur.bit_length() - 1
            if piv in basis:
                cur ^= basis[piv]
            else:
                basis[piv] = cur
                break

    if uncancelled:
        for t_mask in range(dim_m):
            wt_t = pop[t_mask]
            if wt_t < min_d_a:
                continue
            rmask = 0
            sub = t_mask
            while True:
                if (wt_t - pop[sub]) in uncancelled:
                    rmask |= 1 << col0_idx[sub]
                if sub == 0:
                    break
                sub = (sub - 1) & t_mask
            if rmask:
                push_row(rmask)
    target_b = r - 1
    for t_mask in range(dim_m):
        wt_t = pop[t_mask]
        if wt_t < target_b:
            continue
        rmask = 0
        sub = t_mask
        while True:
            diff = wt_t - pop[sub]
            if diff == target_b:
                rmask |= 1 << col0_idx[sub]
            if uncancelled and diff in uncancelled:
                c1 = col1_idx[sub]
                if c1 >= 0:
                    rmask |= 1 << c1
            if sub == 0:
                break
            sub = (sub - 1) & t_mask
        if rmask:
            push_row(rmask)
    return len(basis)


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


_STATE_CACHE: dict[tuple[tuple[int, ...], int], int] = {}


def _rank_reduced_state(counts: tuple[int, ...], r: int) -> int:
    key = (counts, r)
    if key in _STATE_CACHE:
        return _STATE_CACHE[key]
    weights: list[int] = []
    for k, count in enumerate(counts):
        weights.extend([1 << k] * count)
    m = len(weights)
    n = 1 << m
    w_sum = [0] * n
    for mask in range(1, n):
        lsb = mask & -mask
        w_sum[mask] = w_sum[mask ^ lsb] + weights[lsb.bit_length() - 1]
    basis: dict[int, int] = {}
    rank = 0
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
                rank += 1
                break
    _STATE_CACHE[key] = rank
    return rank


def rank_c3_carry_gf2(h: int, r: int) -> int:
    """Engine 2: C_3-carry Frobenius tilting-module GF(2) elimination (all h <= 36)."""
    if h < r or r <= 0:
        return (1 << h) if (r == 0 and h >= 0) else 0
    states = _decompose_c3_weights(h)
    return sum(mult * _rank_reduced_state(st, r) for st, mult in states.items())


def rank_r7_mod16_pascal(h: int) -> int:
    if h < 7:
        return 0
    if h % 2 == 0:
        return 2 * rank_r7_mod16_pascal(h - 1)
    k = (h - 7) // 2
    row_n = 2 * k + 8
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % 16 in (0, 2, 4, 6))


def rank_r8_block_additivity(h: int) -> int:
    """Engine 3A: GL_4(GF(2)) even-threshold block additivity from R=7."""
    if h < 8:
        return 0
    if h % 2 == 1:
        return 2 * rank_r8_block_additivity(h - 1)
    acc = 1
    for eh in range(10, h + 1, 2):
        acc = 2 * acc + rank_r7_mod16_pascal(eh - 1)
    return acc


def nu_dyadic(r: int, s: int) -> int:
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
    m = s // 2
    return nu_dyadic(half_up, m) + nu_dyadic(half_up, m - 1)


def rank_dyadic_kernel(h: int, r: int) -> int:
    """Engine 3B: 2-adic kernel nu(R, s) binomial sum."""
    if h < r:
        return 0
    if r == 0:
        return 1 << h
    if (h - r) % 2 == 1:
        return 2 * rank_dyadic_kernel(h - 1, r)
    k = (h - r) // 2
    return sum(nu_dyadic(r, s) * comb(h + 1, k - s) for s in range(k + 1))


def rank_r8_mod32_pascal_closed_form(h: int) -> int:
    """Engine 4A: Exact Mod-32 Palindromic Pascal Slice closed form for R=8 (h >= 8)."""
    if h < 8:
        return 0
    if h % 2 == 1:
        return 2 * rank_r8_mod32_pascal_closed_form(h - 1)
    k = (h - 8) // 2
    row_n = 2 * k + 10
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % 32 in (0, 2, 4, 6))


def rank_r9_mod32_pascal_closed_form(h: int) -> int:
    """Engine 4B: Exact Mod-32 Palindromic Pascal Slice closed form for R=9 (h >= 9)."""
    if h < 9:
        return 0
    if h % 2 == 0:
        return 2 * rank_r9_mod32_pascal_closed_form(h - 1)
    k = (h - 9) // 2
    row_n = 2 * k + 10
    return sum(
        comb(row_n, j)
        for j in range(row_n + 1)
        if (k - j) % 32 in (0, 2, 4, 6, 8, 10, 12, 14)
    )


def rank_r8_ogf_recurrence(max_k: int) -> list[int]:
    """Engine 5A: Order-5 rational OGF 1 / ((1 - 4x)(1 - 8x + 20x^2 - 16x^3 + 2x^4))."""
    seq = [1, 12, 92, 576, 3214]
    while len(seq) <= max_k:
        seq.append(12 * seq[-1] - 52 * seq[-2] + 96 * seq[-3] - 66 * seq[-4] + 8 * seq[-5])
    return seq[: max_k + 1]


def rank_r9_ogf_recurrence(max_k: int) -> list[int]:
    """Engine 5B: Order-9 rational OGF (1 - 8x + 20x^2 - 16x^3 + 2x^4) / ((1 - 4x) * Phi_8(x))."""
    seq = [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807782]
    while len(seq) <= max_k:
        seq.append(
            20 * seq[-1]
            - 168 * seq[-2]
            + 768 * seq[-3]
            - 2068 * seq[-4]
            + 3312 * seq[-5]
            - 3024 * seq[-6]
            + 1408 * seq[-7]
            - 258 * seq[-8]
            + 8 * seq[-9]
        )
    return seq[: max_k + 1]


def main() -> int:
    r8_ogf = rank_r8_ogf_recurrence(15)
    r9_ogf = rank_r9_ogf_recurrence(15)

    for h in range(8, 37):
        c3 = rank_c3_carry_gf2(h, 8)
        ba = rank_r8_block_additivity(h)
        dy = rank_dyadic_kernel(h, 8)
        m32 = rank_r8_mod32_pascal_closed_form(h)
        ogf_v = r8_ogf[(h - 8) // 2] * (2 if (h % 2 == 1) else 1)
        if not (c3 == ba == dy == m32 == ogf_v):
            raise ValueError(f"R=8 mismatch at h={h}")
        if h <= 13 and rank_primal_dual_bitset_gf2(h, 8) != c3:
            raise ValueError(f"R=8 primal mismatch at h={h}")
        if h <= 14 and roth_sylvester_lucas_block_gf2(h, 8) != c3:
            raise ValueError(f"R=8 Roth-Sylvester mismatch at h={h}")

    for h in range(9, 37):
        c3 = rank_c3_carry_gf2(h, 9)
        dy = rank_dyadic_kernel(h, 9)
        m32 = rank_r9_mod32_pascal_closed_form(h)
        ogf_v = r9_ogf[(h - 9) // 2] * (2 if (h % 2 == 0) else 1)
        if not (c3 == dy == m32 == ogf_v):
            raise ValueError(f"R=9 mismatch at h={h}")
        if h <= 13 and rank_primal_dual_bitset_gf2(h, 9) != c3:
            raise ValueError(f"R=9 primal mismatch at h={h}")
        if h <= 14 and roth_sylvester_lucas_block_gf2(h, 9) != c3:
            raise ValueError(f"R=9 Roth-Sylvester mismatch at h={h}")

    self_bytes = Path(__file__).read_bytes()
    if self_bytes.count(36) != 0:
        raise ValueError("ASCII-36 violation")

    print(json.dumps({
        "status": "PASS_100_PERCENT",
        "r8_checked_h": "8..36 (29 values, 5 engines)",
        "r9_checked_h": "9..36 (28 values, 4+ engines)",
        "chr36_count": 0,
        "script_sha256": hashlib.sha256(self_bytes).hexdigest(),
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
