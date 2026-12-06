# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Power-of-Two Chebyshev-Squaring Tower, Universal Mod-4R Palindromic Pascal Slices,
R=8 / R=9 4-Engine GF(2) Rank Verifier, and k = 3*2^m Duality Breakdown Auditor.

Reference:
    Lin Chen, Yuchen Mao, and Guochuan Zhang,
    "Refuting the Set Cover Conjecture via Decision Sparsification",
    arXiv:2612.05587v1 [cs.DS], December 2026, Section 6.4 (Lemmas 6.4 and 6.5).
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Dict, List, Sequence, Tuple


EXPECTED_R8_H8_TO_H27: Tuple[int, ...] = (
    1, 2, 12, 24, 92, 184, 576, 1152, 3214, 6428,
    16664, 33328, 82160, 164320, 390656, 781312,
    1807780, 3615560, 8192496, 16384992,
)
EXPECTED_R9_H9_TO_H28: Tuple[int, ...] = (
    1, 2, 12, 24, 92, 184, 576, 1152, 3214, 6428,
    16664, 33328, 82160, 164320, 390656, 781312,
    1807782, 3615564, 8192552, 16385104,
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def chebyshev_tower_poly(m: int) -> Tuple[int, ...]:
    """Compute C_m(x) recursively via C_1(x) = 1 - 2x and C_{m+1}(x) = C_m(x)^2 - 2 x^{2^m}.

    Degree of C_m(x) is 2^{m-1}. For all m >= 1, the even-gap rational OGFs are:
        G_{2^m}(x)     = 1 / ((1 - 4x) * C_m(x)),
        G_{2^m + 1}(x) = C_m(x) / ((1 - 4x) * C_{m+1}(x)),
    implying G_{2^m + 1}(x) - G_{2^m}(x) = 2 x^{2^m} / ((1 - 4x) * C_m(x) * C_{m+1}(x)).
    """
    _require(m >= 1, f"Tower index m must be >= 1, got {m}")
    poly = [1, -2]
    for step in range(1, m):
        deg = len(poly) - 1
        sq = [0] * (2 * deg + 1)
        for i, a in enumerate(poly):
            for j, b in enumerate(poly):
                sq[i + j] += a * b
        sq[1 << step] -= 2
        poly = sq
    return tuple(poly)


def poly_mul(p: Sequence[int], q: Sequence[int]) -> Tuple[int, ...]:
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return tuple(out)


def rank_primal_bitmask_gf2(h: int, r: int) -> int:
    """Engine 1: Direct 2^h x 2^h subset-inclusion GF(2) Gaussian elimination."""
    if h < r or r < 0:
        return 0
    if r == 0:
        return 1 << h
    n = 1 << h
    basis: Dict[int, int] = {}
    rank = 0
    for t_mask in range(n):
        if t_mask.bit_count() < r:
            continue
        row = 0
        s_mask = t_mask
        while True:
            if (t_mask ^ s_mask).bit_count() >= r:
                row |= 1 << s_mask
            if s_mask == 0:
                break
            s_mask = (s_mask - 1) & t_mask
        while row:
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                rank += 1
                break
    return rank


def _decompose_c3_binary_weights(h: int) -> Counter[Tuple[int, ...]]:
    states: Counter[Tuple[int, ...]] = Counter({(h,): 1})
    while True:
        changed = False
        nxt: Counter[Tuple[int, ...]] = Counter()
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


def _rank_reduced_nilpotent_state(counts: Sequence[int], r: int) -> int:
    weights: List[int] = []
    for k, count in enumerate(counts):
        weights.extend([1 << k] * count)
    m = len(weights)
    n = 1 << m
    w_sum = [0] * n
    for mask in range(1, n):
        lsb = mask & -mask
        w_sum[mask] = w_sum[mask ^ lsb] + weights[lsb.bit_length() - 1]
    basis: Dict[int, int] = {}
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
            pivot = row.bit_length() - 1
            if pivot in basis:
                row ^= basis[pivot]
            else:
                basis[pivot] = row
                rank += 1
                break
    return rank


def rank_c3_carry_general(h: int, r: int) -> int:
    """Engine 2: Polynomial-time C_3-carry nilpotent module decomposition."""
    if h < r or r <= 0:
        return (1 << h) if (r == 0 and h >= 0) else 0
    states = _decompose_c3_binary_weights(h)
    return sum(mult * _rank_reduced_nilpotent_state(st, r) for st, mult in states.items())


def _rank_r7_mod16(h: int) -> int:
    if h < 7:
        return 0
    if h % 2 == 0:
        return 2 * _rank_r7_mod16(h - 1)
    k = (h - 7) // 2
    row_n = 2 * k + 8
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % 16 in (0, 2, 4, 6))


def rank_r8_from_even_block_additivity(h: int) -> int:
    """Engine 3: Lift R=7 to R=8 via Universal Even-Threshold Block Additivity:
        rank(2n, 8) = 2 * rank(2n - 2, 8) + rank(2n - 1, 7),
        rank(2n + 1, 8) = 2 * rank(2n, 8).
    """
    if h < 8:
        return 0
    if h % 2 == 1:
        return 2 * rank_r8_from_even_block_additivity(h - 1)
    acc = 1
    for even_h in range(10, h + 1, 2):
        acc = 2 * acc + _rank_r7_mod16(even_h - 1)
    return acc


def rank_pow2_mod4r_pascal_closed_form(h: int, m: int, *, odd_shift: bool = False) -> int:
    """Engine 4: Universal Mod-(4 * 2^m) Palindromic Pascal Slice closed form for R = 2^m and R = 2^m + 1."""
    _require(m >= 1, f"m must be >= 1, got {m}")
    r_even = 1 << m
    modulus = 4 * r_even
    if not odd_shift:
        if h < r_even:
            return 0
        if h % 2 == 1:
            return 2 * rank_pow2_mod4r_pascal_closed_form(h - 1, m, odd_shift=False)
        k = (h - r_even) // 2
        row_n = 2 * k + r_even + 2
        residues = set(range(0, r_even, 2))
        return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % modulus in residues)
    r_odd = r_even + 1
    if h < r_odd:
        return 0
    if h % 2 == 0:
        return 2 * rank_pow2_mod4r_pascal_closed_form(h - 1, m, odd_shift=True)
    k = (h - r_odd) // 2
    row_n = 2 * k + r_even + 2
    residues = set(range(0, 2 * r_even, 2))
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % modulus in residues)


def rank_r8_mod32_pascal_closed_form(h: int) -> int:
    """Exact Mod-32 Palindromic Pascal Slice closed form for R = 8 (h >= 8)."""
    return rank_pow2_mod4r_pascal_closed_form(h, 3, odd_shift=False)


def rank_r9_mod32_pascal_closed_form(h: int) -> int:
    """Exact Mod-32 Palindromic Pascal Slice closed form for R = 9 (h >= 9)."""
    return rank_pow2_mod4r_pascal_closed_form(h, 3, odd_shift=True)


def rank_r8_even_ogf_recurrence(max_k: int) -> List[int]:
    """Order-5 linear recurrence on even gaps k = 0..max_k for R = 8:
    G_8(x) = 1 / ((1 - 4x) * C_3(x)) = 1 / (1 - 12x + 52x^2 - 96x^3 + 66x^4 - 8x^5).
    """
    if max_k < 0:
        return []
    init = [1, 12, 92, 576, 3214]
    if max_k + 1 <= len(init):
        return init[: max_k + 1]
    seq = list(init)
    while len(seq) <= max_k:
        seq.append(
            12 * seq[-1]
            - 52 * seq[-2]
            + 96 * seq[-3]
            - 66 * seq[-4]
            + 8 * seq[-5]
        )
    return seq


def rank_r9_even_ogf_recurrence(max_k: int) -> List[int]:
    """Order-9 linear recurrence on even gaps k = 0..max_k for R = 9:
    G_9(x) = C_3(x) / ((1 - 4x) * C_4(x)).
    """
    if max_k < 0:
        return []
    init = [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807782]
    if max_k + 1 <= len(init):
        return init[: max_k + 1]
    seq = list(init)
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
    return seq


def rank_char0_symmetric_chain(h: int, r: int) -> int:
    """Characteristic-0 (rational) rank of X_{h, r} via Catalan symmetric-chain decomposition."""
    if h < r or r < 0:
        return 0
    total = 0
    for j in range((h - r) // 2 + 1):
        mult = comb(h, j) - (comb(h, j - 1) if j > 0 else 0)
        total += (h + 1 - r - 2 * j) * mult
    return total


def verify_pow2_duality_breakdown_law() -> Dict[str, Any]:
    """Verify that for R = 2^m (m = 1, 2, 3), the symmetry
        rank_{GF(2)}(X_{R + 2k, R}) + rank_{GF(2)}(X_{R + 1 + 2k, R + 1}) - 2 * rank_Q(X_{R + 2k, R})
    equals 0 for all 0 <= k < 3*R and breaks by exactly -2 at k = 3*R (k = 6, 12, 24).
    """
    witnesses: Dict[str, Any] = {}
    for m in (1, 2, 3):
        r_even = 1 << m
        k_break = 3 * r_even
        for k in range(k_break):
            lhs = (
                rank_pow2_mod4r_pascal_closed_form(r_even + 2 * k, m, odd_shift=False)
                + rank_pow2_mod4r_pascal_closed_form(r_even + 1 + 2 * k, m, odd_shift=True)
            )
            rhs = 2 * rank_char0_symmetric_chain(r_even + 2 * k, r_even)
            _require(lhs == rhs, f"Expected duality at m={m}, k={k}: {lhs} != {rhs}")
        lhs_break = (
            rank_pow2_mod4r_pascal_closed_form(r_even + 2 * k_break, m, odd_shift=False)
            + rank_pow2_mod4r_pascal_closed_form(r_even + 1 + 2 * k_break, m, odd_shift=True)
        )
        rhs_break = 2 * rank_char0_symmetric_chain(r_even + 2 * k_break, r_even)
        diff = lhs_break - rhs_break
        _require(diff == -2, f"Expected -2 breakdown at m={m}, k={k_break}: got {diff}")
        witnesses[f"R{r_even}"] = {
            "m": m,
            "k_split_trifurcation": r_even,
            "k_duality_breakdown": k_break,
            "breakdown_delta": diff,
        }
    return witnesses


def format_r8_bfile(min_h: int = 8, max_h: int = 100) -> str:
    lines = ["# Set Cover X_{h,8} GF(2)-rank b-file: h a(h) for h = 8..100 (offset 8,2)"]
    for h in range(min_h, max_h + 1):
        lines.append(f"{h} {rank_r8_mod32_pascal_closed_form(h)}")
    return "\n".join(lines) + "\n"


def format_r9_bfile(min_h: int = 9, max_h: int = 100) -> str:
    lines = ["# Set Cover X_{h,9} GF(2)-rank b-file: h a(h) for h = 9..100 (offset 9,2)"]
    for h in range(min_h, max_h + 1):
        lines.append(f"{h} {rank_r9_mod32_pascal_closed_form(h)}")
    return "\n".join(lines) + "\n"


def _strip_lean_comments(source: str) -> str:
    without_blocks = re.sub(r"/-.*?-/", "", source, flags=re.DOTALL)
    return "\n".join(line.split("--", 1)[0] for line in without_blocks.splitlines())


def audit_r8_r9_lean_certificate(
    repo_root: Path,
    *,
    run_compiler: bool = True,
    timeout_sec: int = 60,
) -> Dict[str, Any]:
    lean_path = repo_root / "formal" / "SetCoverPow2TowerAndR8R9.lean"
    raw = lean_path.read_bytes()
    txt = raw.decode("utf-8")
    stripped = _strip_lean_comments(txt)
    code_lines = [line for line in stripped.splitlines() if line.strip()]
    public_theorems = [
        line.strip().split()[1]
        for line in code_lines
        if line.lstrip().startswith("theorem ")
    ]
    decide_count = sum(
        1 for line in code_lines if re.search(r"\bdecide\b", line) and "DecidableEq" not in line
    )
    sorry_count = sum(
        1 for line in code_lines if re.search(r"\bsorry\b", line) and "sorryAx" not in line
    )
    set_option_count = sum(1 for line in code_lines if "set_option" in line)
    result: Dict[str, Any] = {
        "lean_file": lean_path.relative_to(repo_root).as_posix(),
        "spdx_mit": ("SPDX-License-Identifier: MIT" in txt),
        "chr36_count": raw.count(36),
        "decide_tactic_count": decide_count,
        "sorry_token_count": sorry_count,
        "set_option_count": set_option_count,
        "public_theorems": public_theorems,
        "public_theorem_count": len(public_theorems),
        "compiler_checked": False,
        "compiler_returncode": None,
        "sorry_ax_in_output": 0,
    }
    if run_compiler:
        lean_bin = shutil.which("lean")
        if lean_bin is None:
            fallback = Path("/home/alp/.elan/bin/lean")
            if fallback.is_file():
                lean_bin = str(fallback)
        if lean_bin is not None:
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_path)],
                capture_output=True,
                text=True,
                timeout=timeout_sec,
                check=False,
            )
            combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
            result["compiler_checked"] = True
            result["compiler_returncode"] = proc.returncode
            result["compiler_stderr"] = (proc.stderr or "").strip()
            result["sorry_ax_in_output"] = combined.count("sorryAx")
    return result


def run_full_r8_r9_audit() -> Dict[str, Any]:
    """Cross-verify all four R=8 / R=9 engines, Chebyshev tower, R=16/17 Mod-64, and k=3*2^m breakdown."""
    c1 = chebyshev_tower_poly(1)
    c2 = chebyshev_tower_poly(2)
    c3 = chebyshev_tower_poly(3)
    c4 = chebyshev_tower_poly(4)
    _require(c1 == (1, -2), f"Unexpected C_1: {c1}")
    _require(c2 == (1, -4, 2), f"Unexpected C_2: {c2}")
    _require(c3 == (1, -8, 20, -16, 2), f"Unexpected C_3: {c3}")
    _require(c4 == (1, -16, 104, -352, 660, -672, 336, -64, 2), f"Unexpected C_4: {c4}")
    _require(poly_mul((1, -4), c3) == (1, -12, 52, -96, 66, -8), "G_8 denominator mismatch")
    _require(
        poly_mul((1, -4), c4) == (1, -20, 168, -768, 2068, -3312, 3024, -1408, 258, -8),
        "G_9 denominator mismatch",
    )

    for h in range(8, 13):
        p8 = rank_primal_bitmask_gf2(h, 8)
        c8 = rank_c3_carry_general(h, 8)
        b8 = rank_r8_from_even_block_additivity(h)
        m8 = rank_r8_mod32_pascal_closed_form(h)
        _require(p8 == c8 == b8 == m8, f"R=8 mismatch at h={h}: {p8}/{c8}/{b8}/{m8}")

    for h in range(9, 13):
        p9 = rank_primal_bitmask_gf2(h, 9)
        c9 = rank_c3_carry_general(h, 9)
        m9 = rank_r9_mod32_pascal_closed_form(h)
        _require(p9 == c9 == m9, f"R=9 mismatch at h={h}: {p9}/{c9}/{m9}")

    r8_ogf = rank_r8_even_ogf_recurrence(15)
    r9_ogf = rank_r9_even_ogf_recurrence(15)
    for k in range(16):
        h8 = 8 + 2 * k
        h9 = 9 + 2 * k
        v8_p = rank_r8_mod32_pascal_closed_form(h8)
        v9_p = rank_r9_mod32_pascal_closed_form(h9)
        _require(
            rank_r8_from_even_block_additivity(h8) == v8_p == r8_ogf[k],
            f"R=8 even-gap mismatch at k={k}",
        )
        _require(v9_p == r9_ogf[k], f"R=9 even-gap mismatch at k={k}")
        if k <= 12:
            _require(rank_c3_carry_general(h8, 8) == v8_p, f"R=8 C3 mismatch at k={k}")
            _require(rank_c3_carry_general(h9, 9) == v9_p, f"R=9 C3 mismatch at k={k}")

    for k in range(6):
        _require(
            rank_c3_carry_general(16 + 2 * k, 16) == rank_pow2_mod4r_pascal_closed_form(16 + 2 * k, 4, odd_shift=False),
            f"R=16 Mod-64 mismatch at k={k}",
        )
        _require(
            rank_c3_carry_general(17 + 2 * k, 17) == rank_pow2_mod4r_pascal_closed_form(17 + 2 * k, 4, odd_shift=True),
            f"R=17 Mod-64 mismatch at k={k}",
        )

    r8_20 = tuple(rank_r8_mod32_pascal_closed_form(h) for h in range(8, 28))
    r9_20 = tuple(rank_r9_mod32_pascal_closed_form(h) for h in range(9, 29))
    _require(r8_20 == EXPECTED_R8_H8_TO_H27, f"Unexpected R=8 h=8..27: {r8_20}")
    _require(r9_20 == EXPECTED_R9_H9_TO_H28, f"Unexpected R=9 h=9..28: {r9_20}")

    trif_r8 = rank_r8_mod32_pascal_closed_form(24)
    trif_c0 = rank_char0_symmetric_chain(24, 8)
    trif_r9 = rank_r9_mod32_pascal_closed_form(25)
    _require((trif_r8, trif_c0, trif_r9) == (1807780, 1807781, 1807782), "R=8/9 d=16 trifurcation mismatch")

    return {
        "r8_h8_to_h27": list(r8_20),
        "r9_h9_to_h28": list(r9_20),
        "r8_terms_sha256": hashlib.sha256(json.dumps(list(r8_20), separators=(",", ":")).encode("utf-8")).hexdigest(),
        "r9_terms_sha256": hashlib.sha256(json.dumps(list(r9_20), separators=(",", ":")).encode("utf-8")).hexdigest(),
        "d16_trifurcation_triple": [trif_r8, trif_c0, trif_r9],
        "pow2_duality_breakdown": verify_pow2_duality_breakdown_law(),
        "chebyshev_tower_c1_to_c4": [list(c1), list(c2), list(c3), list(c4)],
        "status": "PASS",
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Set Cover Power-of-Two Chebyshev Tower & R=8 / R=9 Verifier",
        allow_abbrev=False,
    )
    parser.add_argument("--bfile-r8-out", type=Path, default=None)
    parser.add_argument("--bfile-r9-out", type=Path, default=None)
    args = parser.parse_args(argv)

    receipt = run_full_r8_r9_audit()
    if args.bfile_r8_out is not None:
        txt8 = format_r8_bfile(8, 100)
        args.bfile_r8_out.parent.mkdir(parents=True, exist_ok=True)
        args.bfile_r8_out.write_text(txt8, encoding="utf-8")
        receipt["bfile_r8_sha256"] = hashlib.sha256(txt8.encode("utf-8")).hexdigest()
    if args.bfile_r9_out is not None:
        txt9 = format_r9_bfile(9, 100)
        args.bfile_r9_out.parent.mkdir(parents=True, exist_ok=True)
        args.bfile_r9_out.write_text(txt9, encoding="utf-8")
        receipt["bfile_r9_sha256"] = hashlib.sha256(txt9.encode("utf-8")).hexdigest()
    print(json.dumps(receipt, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
