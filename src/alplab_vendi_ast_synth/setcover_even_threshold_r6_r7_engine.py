# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Even-Threshold GL_4(GF(2)) Block Additivity Engine, R=6 & R=7 Mod-16 Pascal
Closed Forms, 2-Adic LSB Trifurcation Verifier, and Vendi VS_2 AST Selector.

Reference:
    Lin Chen, Yuchen Mao, and Guochuan Zhang,
    "Refuting the Set Cover Conjecture via Decision Sparsification",
    arXiv:2612.05587v1 [cs.DS], December 2026, Section 6.4 (Lemmas 6.4 and 6.5).
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import inspect
import json
from math import comb
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any, Dict, List, Sequence, Tuple


EXPECTED_R6_H6_TO_H19: Tuple[int, ...] = (
    1, 2, 10, 20, 66, 132, 364, 728, 1822, 3644, 8604, 17208, 39140, 78280
)
EXPECTED_R7_H7_TO_H20: Tuple[int, ...] = (
    1, 2, 10, 20, 68, 136, 392, 784, 2062, 4124, 10236, 20472, 48832, 97664
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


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
    """C_3-coprime module reduction 3 @ w -> 1*(w, 2w) + 2*(w) on GF(2)[y_1..y_h]/(y_i^2)."""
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
    """Exact GF(2) ideal dimension on reduced binary-weight state (c_k <= 2)."""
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
    """Engine 2: Polynomial-time C_3-carry module decomposition for arbitrary (h, r)."""
    if h < r or r <= 0:
        return (1 << h) if (r == 0 and h >= 0) else 0
    states = _decompose_c3_binary_weights(h)
    return sum(mult * _rank_reduced_nilpotent_state(st, r) for st, mult in states.items())


def rank_r5_closed_form(h: int) -> int:
    """Exact closed form for threshold R = 5 (used by Engine 3 block-additivity lift to R = 6)."""
    if h < 5:
        return 0
    if h % 2 == 0:
        return 2 * rank_r5_closed_form(h - 1)
    n = (h + 1) // 2
    bound = (n // 8) + 2
    defect = 0
    for t in range(-bound, bound + 1):
        j = n + 1 + 8 * t
        if 0 <= j <= 2 * n:
            defect += comb(2 * n, j) if (t % 2 == 0) else -comb(2 * n, j)
    return (1 << (2 * n - 2)) - defect


def rank_r6_from_even_block_additivity(h: int) -> int:
    """Engine 3: Compute rank_{GF(2)}(X_{h, 6}) via Universal Even-Even Block Additivity:
        rank(2n, 6) = rank(2n-1, 6) + rank(2n-1, 5) = 2 * rank(2n-2, 6) + rank(2n-1, 5),
        rank(2n+1, 6) = 2 * rank(2n, 6).
    """
    if h < 6:
        return 0
    if h % 2 == 1:
        return 2 * rank_r6_from_even_block_additivity(h - 1)
    acc = 1
    for even_h in range(8, h + 1, 2):
        acc = 2 * acc + rank_r5_closed_form(even_h - 1)
    return acc


def rank_r6_mod16_pascal_closed_form(h: int) -> int:
    """Engine 4A: Exact Mod-16 Palindromic Pascal Slice closed form for R = 6 (h >= 6)."""
    if h < 6:
        return 0
    if h % 2 == 1:
        return 2 * rank_r6_mod16_pascal_closed_form(h - 1)
    k = (h - 6) // 2
    row_n = 2 * k + 8
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % 16 in (0, 4))


def rank_r7_mod16_pascal_closed_form(h: int) -> int:
    """Engine 4B: Exact Mod-16 Palindromic Pascal Slice closed form for R = 7 (h >= 7)."""
    if h < 7:
        return 0
    if h % 2 == 0:
        return 2 * rank_r7_mod16_pascal_closed_form(h - 1)
    k = (h - 7) // 2
    row_n = 2 * k + 8
    return sum(comb(row_n, j) for j in range(row_n + 1) if (k - j) % 16 in (0, 2, 4, 6))


def rank_r6_even_ogf_recurrence(max_k: int) -> List[int]:
    """Order-6 linear recurrence on even gaps k = 0..max_k for R = 6:
    OGF = (1 - 4x + 2x^2) / ((1 - 2x)(1 - 4x)(1 - 8x + 20x^2 - 16x^3 + 2x^4)).
    """
    if max_k < 0:
        return []
    init = [1, 10, 66, 364, 1822, 8604]
    if max_k + 1 <= len(init):
        return init[: max_k + 1]
    seq = list(init)
    while len(seq) <= max_k:
        seq.append(
            14 * seq[-1]
            - 76 * seq[-2]
            + 200 * seq[-3]
            - 258 * seq[-4]
            + 140 * seq[-5]
            - 16 * seq[-6]
        )
    return seq


def rank_r7_even_ogf_recurrence(max_k: int) -> List[int]:
    """Order-5 linear recurrence on even gaps k = 0..max_k for R = 7:
    OGF = (1 - 2x) / ((1 - 4x)(1 - 8x + 20x^2 - 16x^3 + 2x^4)).
    """
    if max_k < 0:
        return []
    init = [1, 10, 68, 392, 2062]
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


def rank_char0_symmetric_chain(h: int, r: int) -> int:
    """Characteristic-0 (rational) rank of X_{h, r} via Catalan symmetric-chain decomposition."""
    if h < r or r < 0:
        return 0
    total = 0
    for j in range((h - r) // 2 + 1):
        mult = comb(h, j) - (comb(h, j - 1) if j > 0 else 0)
        total += (h + 1 - r - 2 * j) * mult
    return total


def verify_lsb_trifurcation_law() -> Dict[str, Any]:
    """Verify the 2-adic valuation trifurcation law: for even R >= 2 with lsb(R) = R & -R,
    (rank_{GF(2)}(X_{R+d, R}), rank_Q(X_{R+d, R}), rank_{GF(2)}(X_{R+1+d, R+1}))
    agree for all even gaps 0 <= d < 2*lsb(R) and split by (-1, 0, +1) at d = 2*lsb(R).
    """
    witnesses: Dict[str, Any] = {}
    for r_even in (2, 4, 6, 10):
        lsb = r_even & -r_even
        d_split = 2 * lsb
        shared_prefix: List[int] = []
        for d in range(0, d_split, 2):
            v_even_gf2 = rank_c3_carry_general(r_even + d, r_even)
            v_char0 = rank_char0_symmetric_chain(r_even + d, r_even)
            v_odd_gf2 = rank_c3_carry_general(r_even + 1 + d, r_even + 1)
            _require(
                v_even_gf2 == v_char0 == v_odd_gf2,
                f"Expected prefix agreement at R={r_even}, d={d}: {v_even_gf2}/{v_char0}/{v_odd_gf2}",
            )
            shared_prefix.append(v_char0)
        s_even = rank_c3_carry_general(r_even + d_split, r_even)
        s_char0 = rank_char0_symmetric_chain(r_even + d_split, r_even)
        s_odd = rank_c3_carry_general(r_even + 1 + d_split, r_even + 1)
        _require(
            (s_even, s_char0, s_odd) == (s_char0 - 1, s_char0, s_char0 + 1),
            f"Expected (-1, 0, +1) split at R={r_even}, d={d_split}: got {s_even}/{s_char0}/{s_odd}",
        )
        witnesses[f"R{r_even}"] = {
            "lsb": lsb,
            "d_split": d_split,
            "shared_even_gap_prefix": shared_prefix,
            "trifurcation_triple": [s_even, s_char0, s_odd],
        }
    return witnesses


def format_r6_bfile(min_h: int = 6, max_h: int = 100) -> str:
    """Format OEIS b-file for R = 6 (mathematical offset 6,2)."""
    lines = ["# Set Cover X_{h,6} GF(2)-rank b-file: h a(h) for h = 6..100 (offset 6,2)"]
    for h in range(min_h, max_h + 1):
        lines.append(f"{h} {rank_r6_mod16_pascal_closed_form(h)}")
    return "\n".join(lines) + "\n"


def format_r7_bfile(min_h: int = 7, max_h: int = 100) -> str:
    """Format OEIS b-file for R = 7 (mathematical offset 7,2)."""
    lines = ["# Set Cover X_{h,7} GF(2)-rank b-file: h a(h) for h = 7..100 (offset 7,2)"]
    for h in range(min_h, max_h + 1):
        lines.append(f"{h} {rank_r7_mod16_pascal_closed_form(h)}")
    return "\n".join(lines) + "\n"


def _strip_lean_comments(source: str) -> str:
    """Remove Lean 4 `/- ... -/` block comments and `--` line comments."""
    without_blocks = re.sub(r"/-.*?-\/", "", source, flags=re.DOTALL)
    clean_lines = [
        line.split("--", 1)[0]
        for line in without_blocks.splitlines()
    ]
    return "\n".join(clean_lines)


def audit_r6_r7_lean_certificate(
    repo_root: Path,
    *,
    run_compiler: bool = True,
    timeout_sec: int = 60,
) -> Dict[str, Any]:
    """Audit `formal/SetCoverEvenThresholdBlockAdditivityAndR6R7.lean` hygiene and `--trust=0` build."""
    lean_path = repo_root / "formal" / "SetCoverEvenThresholdBlockAdditivityAndR6R7.lean"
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


def run_full_r6_r7_audit() -> Dict[str, Any]:
    """Cross-verify all four R=6/R=7 engines, even-even block additivity, and LSB trifurcation."""
    for h in range(6, 13):
        p6 = rank_primal_bitmask_gf2(h, 6)
        c6 = rank_c3_carry_general(h, 6)
        b6 = rank_r6_from_even_block_additivity(h)
        m6 = rank_r6_mod16_pascal_closed_form(h)
        _require(p6 == c6 == b6 == m6, f"R=6 mismatch at h={h}: {p6}/{c6}/{b6}/{m6}")

    for h in range(7, 13):
        p7 = rank_primal_bitmask_gf2(h, 7)
        c7 = rank_c3_carry_general(h, 7)
        m7 = rank_r7_mod16_pascal_closed_form(h)
        _require(p7 == c7 == m7, f"R=7 mismatch at h={h}: {p7}/{c7}/{m7}")

    r6_ogf = rank_r6_even_ogf_recurrence(15)
    r7_ogf = rank_r7_even_ogf_recurrence(15)
    for k in range(16):
        h6 = 6 + 2 * k
        h7 = 7 + 2 * k
        _require(
            rank_c3_carry_general(h6, 6) == rank_r6_from_even_block_additivity(h6) == rank_r6_mod16_pascal_closed_form(h6) == r6_ogf[k],
            f"R=6 even-gap mismatch at k={k}",
        )
        _require(
            rank_c3_carry_general(h7, 7) == rank_r7_mod16_pascal_closed_form(h7) == r7_ogf[k],
            f"R=7 even-gap mismatch at k={k}",
        )

    for n in range(1, 11):
        even_h = 2 * n
        for r_half in range(1, n + 1):
            r_even = 2 * r_half
            lhs = rank_c3_carry_general(even_h, r_even)
            rhs = rank_c3_carry_general(even_h - 1, r_even) + rank_c3_carry_general(even_h - 1, r_even - 1)
            _require(lhs == rhs, f"Even-even block additivity failed at h={even_h}, R={r_even}")

    r6_14 = tuple(rank_r6_mod16_pascal_closed_form(h) for h in range(6, 20))
    r7_14 = tuple(rank_r7_mod16_pascal_closed_form(h) for h in range(7, 21))
    _require(r6_14 == EXPECTED_R6_H6_TO_H19, f"Unexpected R=6 h=6..19: {r6_14}")
    _require(r7_14 == EXPECTED_R7_H7_TO_H20, f"Unexpected R=7 h=7..20: {r7_14}")

    from alplab_vendi_ast_synth.setcover_r5_c3_carry_verifier import select_diverse_setcover_r5_ast_engines

    primal_src = inspect.getsource(rank_primal_bitmask_gf2)
    pool = {
        "a0_primal_bitmask": primal_src,
        "a1_primal_sybil_alpha": primal_src.replace("t_mask", "alpha_t").replace("s_mask", "beta_s"),
        "a2_primal_sybil_gamma": primal_src.replace("t_mask", "gamma_t").replace("pivot", "lead_bit"),
        "b0_c3_carry": inspect.getsource(rank_c3_carry_general),
        "c0_even_block_lift": inspect.getsource(rank_r6_from_even_block_additivity),
        "d0_mod16_pascal": inspect.getsource(rank_r6_mod16_pascal_closed_form),
    }
    vendi_sel = select_diverse_setcover_r5_ast_engines(pool, k=4, incumbent_id="a0_primal_bitmask")
    _require("a1_primal_sybil_alpha" not in vendi_sel["selected_ids"], "Sybil clone alpha must be rejected")
    _require("a2_primal_sybil_gamma" not in vendi_sel["selected_ids"], "Sybil clone gamma must be rejected")

    return {
        "r6_h6_to_h19": list(r6_14),
        "r7_h7_to_h20": list(r7_14),
        "r6_terms_sha256": hashlib.sha256(json.dumps(list(r6_14), separators=(",", ":")).encode("utf-8")).hexdigest(),
        "r7_terms_sha256": hashlib.sha256(json.dumps(list(r7_14), separators=(",", ":")).encode("utf-8")).hexdigest(),
        "lsb_trifurcation": verify_lsb_trifurcation_law(),
        "vendi_vs2_selection": {
            "selected_ids": vendi_sel["selected_ids"],
            "vendi_vs2_exact": f"{vendi_sel['vendi_vs2_exact_num']}/{vendi_sel['vendi_vs2_exact_den']}",
            "vendi_vs2_float": vendi_sel["vendi_vs2_float"],
            "naive_vs2_float": vendi_sel["naive_vs2_float"],
        },
        "status": "PASS",
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Set Cover Even-Threshold Block Additivity & R=6 / R=7 Verifier",
        allow_abbrev=False,
    )
    parser.add_argument("--bfile-r6-out", type=Path, default=None)
    parser.add_argument("--bfile-r7-out", type=Path, default=None)
    args = parser.parse_args(argv)

    receipt = run_full_r6_r7_audit()
    if args.bfile_r6_out is not None:
        txt6 = format_r6_bfile(6, 100)
        args.bfile_r6_out.parent.mkdir(parents=True, exist_ok=True)
        args.bfile_r6_out.write_text(txt6, encoding="utf-8")
        receipt["bfile_r6_sha256"] = hashlib.sha256(txt6.encode("utf-8")).hexdigest()
    if args.bfile_r7_out is not None:
        txt7 = format_r7_bfile(7, 100)
        args.bfile_r7_out.parent.mkdir(parents=True, exist_ok=True)
        args.bfile_r7_out.write_text(txt7, encoding="utf-8")
        receipt["bfile_r7_sha256"] = hashlib.sha256(txt7.encode("utf-8")).hexdigest()
    print(json.dumps(receipt, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
