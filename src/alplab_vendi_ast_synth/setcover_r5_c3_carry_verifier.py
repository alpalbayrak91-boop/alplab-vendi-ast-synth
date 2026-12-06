# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
r"""Clean-room COI=0 Carbon Verifier, C3-Carry Algebraic Engine, and Vendi AST Diversity Selector
for OEIS-21307-BBE819-1 (Threshold-5 Set Cover Decision-Sparsifier GF(2) Rank).

Reference:
    Lin Chen, Yuchen Mao, and Guochuan Zhang,
    "Refuting the Set Cover Conjecture via Decision Sparsification",
    arXiv:2612.05587v1 [cs.DS], December 2026, Section 6.4 (Lemmas 6.4 and 6.5).

Definition:
    Exact GF(2)-rank of the 2^h x 2^h Boolean matrix
        X_{h,5}[T, S] = 1 (mod 2) iff S subseteq T and |T \ S| >= 5,
    for subsets T, S of {1, ..., h}, h >= 5 (mathematical OEIS offset 5,2).

Algebraic & Algorithmic Contributions (Package OEIS-CARBON-SETCOVER-R5-20261208):
1. Engine A (`rank_primal_bitmask_gf2`): Direct 2^h x 2^h subset-inclusion GF(2) Gaussian elimination.
2. Engine B (`rank_zeta_lucas_gf2`): Right-multiplication by Boolean Zeta involution Z_h (Z_h^2 = I over GF(2)),
   reducing entries to Lucas parity sum_{j=0}^{r-1} C(|T \ U|, j) mod 2.
3. Engine C (`rank_c3_carry_module`): Exploits |C_3| = 3 coprime to char(GF(2)) = 2 on
   R_h = GF(2)[y_1..y_h]/(y_i^2): every triple at binary weight w = 2^k splits into
   1 * (w, 2w) + 2 * (w), collapsing heavy generators w >= 8 > 5 into 2^(m-1) Jordan blocks.
4. Engine D (`rank_r5_closed_form` & `rank_r5_recurrence_sequence`):
   - Odd h = 2n - 1 >= 5: a(2n - 1) = 2^(2n - 2) - sum_{t in Z} (-1)^t * C(2n, n + 1 + 8*t)
   - Even h = 2n >= 6:    a(2n)     = 2 * a(2n - 1)
   - Rational G.F. (h >= 5): (1 - 4*x^2 + 2*x^4) / ((1 - 2*x) * (1 - 8*x^2 + 20*x^4 - 16*x^6 + 2*x^8)).
5. KONU-4 AST Diversity Operator (`select_diverse_setcover_r5_ast_engines`):
   Alpha-invariant AST structural feature extractor + exact Rational q=2 Vendi Score (VS_2)
   greedy selector anchored on incumbent, rejecting alpha-renamed Sybil clones.
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction
import hashlib
import json
from math import comb, sqrt
from pathlib import Path
import shutil
import subprocess
from typing import Dict, List, Mapping, Optional, Sequence, Tuple


CANDIDATE_ID = "OEIS-21307-BBE819-1"
EXPECTED_H5_TO_H16: Tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920
)
EXPECTED_H17: int = 21932
EXPECTED_H5_TO_H24: Tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920,
    21932, 43864, 95344, 190688, 409476, 818952, 1742688, 3485376
)


def _require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def rank_primal_bitmask_gf2(h: int, r: int = 5) -> int:
    """Engine A: Exact 2^h x 2^h primal bitmask Gaussian elimination over GF(2)."""
    if h < r or r < 0:
        return 0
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


def rank_zeta_lucas_gf2(h: int, r: int = 5) -> int:
    """Engine B: Exact GF(2) rank via right-multiplication by Boolean Zeta involution Z_h."""
    if h < r or r <= 0:
        return 0
    n = 1 << h
    active_diff = [False] * (h + 1)
    for d in range(1, h + 1):
        parity = 0
        for j in range(min(r, d + 1)):
            if (d & j) == j:
                parity ^= 1
        active_diff[d] = bool(parity)

    basis: Dict[int, int] = {}
    rank = 0
    for t_mask in range(1, n):
        row = 0
        u_mask = (t_mask - 1) & t_mask
        while True:
            d = (t_mask ^ u_mask).bit_count()
            if active_diff[d]:
                row |= 1 << u_mask
            if u_mask == 0:
                break
            u_mask = (u_mask - 1) & t_mask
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
    """Decompose h weight-1 nilpotent generators via C_3 coprime module splitting:
    3 @ w -> 1 * (1 @ w, 1 @ 2w) + 2 * (1 @ w).
    """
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
                branch_carry = list(st)
                if idx + 1 == len(branch_carry):
                    branch_carry.append(0)
                branch_carry[idx] -= 2
                branch_carry[idx + 1] += 1
                while len(branch_carry) > 1 and branch_carry[-1] == 0:
                    branch_carry.pop()
                nxt[tuple(branch_carry)] += mult

                branch_local = list(st)
                branch_local[idx] -= 2
                while len(branch_local) > 1 and branch_local[-1] == 0:
                    branch_local.pop()
                nxt[tuple(branch_local)] += 2 * mult
        states = nxt
        if not changed:
            break
    return states


def _rank_reduced_nilpotent_state(counts: Sequence[int], r: int) -> int:
    """Exact GF(2) multiplication ideal dimension on reduced binary-weight state (c_k <= 2)."""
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


def rank_c3_carry_module(h: int, r: int = 5) -> int:
    """Engine C: Polynomial-time C_3-coprime binary-carry module decomposition over GF(4)/GF(2)."""
    if h < r or r <= 0:
        return 0
    states = _decompose_c3_binary_weights(h)
    return sum(mult * _rank_reduced_nilpotent_state(st, r) for st, mult in states.items())


def rank_r5_closed_form(h: int) -> int:
    """Engine D1: Exact period-16 anti-periodic binomial reflection closed form for R = 5."""
    if h < 5:
        return 0
    if h % 2 == 0:
        return 2 * rank_r5_closed_form(h - 1)
    n = (h + 1) // 2
    defect = 0
    bound = (n // 8) + 2
    for t in range(-bound, bound + 1):
        j = n + 1 + 8 * t
        if 0 <= j <= 2 * n:
            if t % 2 == 0:
                defect += comb(2 * n, j)
            else:
                defect -= comb(2 * n, j)
    return (1 << (2 * n - 2)) - defect


def rank_r5_recurrence_sequence(max_h: int) -> List[int]:
    """Engine D2: Exact order-9 integer linear recurrence for R = 5 (h = 5..max_h)."""
    if max_h < 5:
        return []
    init = [1, 2, 8, 16, 46, 92, 232, 464, 1094]
    count = max_h - 4
    if count <= len(init):
        return init[:count]
    seq = list(init)
    while len(seq) < count:
        nxt = (
            2 * seq[-1]
            + 8 * seq[-2]
            - 16 * seq[-3]
            - 20 * seq[-4]
            + 40 * seq[-5]
            + 16 * seq[-6]
            - 32 * seq[-7]
            - 2 * seq[-8]
            + 4 * seq[-9]
        )
        seq.append(nxt)
    return seq


def rank_r4_closed_form(h: int) -> int:
    """Exact mod-8 binomial closed form for R = 4 (h >= 4)."""
    if h < 4:
        return 0
    if h % 2 == 1:
        return 2 * rank_r4_closed_form(h - 1)
    n = (h + 2) // 2
    total = 0
    bound = (n // 4) + 2
    for t in range(-bound, bound + 1):
        j = n + 3 + 8 * t
        if 0 <= j <= 2 * n:
            total += comb(2 * n, j)
    return total


def a182542_closed_form(n: int) -> int:
    """OEIS A182542(n) = 2^(2n-2) - C(2n, n-1) for n >= 3."""
    if n < 3:
        return 0
    return (1 << (2 * n - 2)) - comb(2 * n, n - 1)


def chen_mao_zhang_lemma65_upper_bound(h: int, r: int = 5) -> int:
    """Upper bound U(h, R) = 2 * sum_{i=0}^{floor((h-R)/2)} C(h, i) from Lemma 6.5 of arXiv:2612.05587v1."""
    if h < r:
        return 0
    j0 = (h - r) // 2
    return 2 * sum(comb(h, i) for i in range(j0 + 1))


def verify_trifurcation_at_ninth_term() -> Dict[str, object]:
    """Verify the exact 1092 / 1093 / 1094 trifurcation at the 9th sequence position (2n = 14, n = 7)."""
    r4_c3 = rank_c3_carry_module(12, 4)
    r4_cf = rank_r4_closed_form(12)
    a182542_val = a182542_closed_form(7)
    r5_c3 = rank_c3_carry_module(13, 5)
    r5_cf = rank_r5_closed_form(13)

    _require(r4_c3 == 1092 and r4_cf == 1092, f"Expected R=4(h=12)=1092, got {r4_c3}/{r4_cf}")
    _require(a182542_val == 1093, f"Expected A182542(7)=1093, got {a182542_val}")
    _require(r5_c3 == 1094 and r5_cf == 1094, f"Expected R=5(h=13)=1094, got {r5_c3}/{r5_cf}")

    prefix_agreement: List[int] = []
    for n in range(3, 7):
        v4 = rank_r4_closed_form(2 * n - 2)
        va = a182542_closed_form(n)
        v5 = rank_r5_closed_form(2 * n - 1)
        _require(v4 == va == v5, f"Prefix disagreement at n={n}: {v4}, {va}, {v5}")
        prefix_agreement.append(v5)
    _require(tuple(prefix_agreement) == (1, 8, 46, 232), f"Unexpected prefix {prefix_agreement}")

    return {
        "shared_odd_prefix_n3_to_n6": prefix_agreement,
        "ninth_term_r4_h12": r4_cf,
        "fifth_odd_a182542_n7": a182542_val,
        "ninth_term_r5_h13": r5_cf,
        "atomic_binomial_split_2n14": {
            "C_14_10_plus_C_14_2": comb(14, 10) + comb(14, 2),
            "minus_C_14_14_in_r4": -comb(14, 14),
            "plus_C_14_0_in_r5": comb(14, 0),
        },
    }


def extract_alpha_invariant_ast_vector(source_code: str) -> Tuple[int, ...]:
    """Extract an 8-dimensional alpha-renaming-invariant AST structural feature vector."""
    tree = ast.parse(source_code)
    for_count = 0
    while_count = 0
    if_count = 0
    bitop_count = 0
    addsub_count = 0
    call_comb_count = 0
    subscript_count = 0
    return_count = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.For):
            for_count += 1
        elif isinstance(node, ast.While):
            while_count += 1
        elif isinstance(node, ast.If):
            if_count += 1
        elif isinstance(node, (ast.BitXor, ast.BitAnd, ast.BitOr, ast.LShift, ast.RShift)):
            bitop_count += 1
        elif isinstance(node, (ast.Add, ast.Sub, ast.Mult)):
            addsub_count += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in ("comb", "Counter"):
                call_comb_count += 3
            else:
                call_comb_count += 1
        elif isinstance(node, ast.Subscript):
            subscript_count += 1
        elif isinstance(node, ast.Return):
            return_count += 1

    vec = (
        for_count,
        while_count,
        if_count,
        bitop_count,
        addsub_count,
        call_comb_count,
        subscript_count,
        return_count,
    )
    if all(v == 0 for v in vec):
        return (1, 0, 0, 0, 0, 0, 0, 0)
    return vec


def vendi_score_q2_exact(vectors: Sequence[Tuple[int, ...]]) -> Fraction:
    """Compute exact order-2 Vendi Score VS_2 = 1 / tr((K / m)^2) using squared-cosine kernel
    so that each vector has exact unit self-similarity K_{i,i} = 1 without square roots:
        K_{i,j} = (<u_i, u_j>^2) / (||u_i||_2^2 * ||u_j||_2^2) in Q intersect [0, 1].
    """
    m = len(vectors)
    _require(m >= 1, "At least one vector is required for Vendi Score")
    norm_sq = [sum(x * x for x in v) for v in vectors]
    for ns in norm_sq:
        _require(ns > 0, "Feature vector must be non-zero")

    frob_sq = Fraction(0, 1)
    for i in range(m):
        for j in range(m):
            dot = sum(a * b for a, b in zip(vectors[i], vectors[j]))
            k_ij = Fraction(dot * dot, norm_sq[i] * norm_sq[j])
            frob_sq += k_ij * k_ij
    mean_purity = frob_sq / (m * m)
    return Fraction(1, 1) / mean_purity


def select_diverse_setcover_r5_ast_engines(
    pool: Mapping[str, str],
    *,
    k: int,
    incumbent_id: str,
) -> Dict[str, object]:
    """Greedy Incumbent-Anchored Exact-Rational VS_2 AST Selector (KONU-4 showcase operator)."""
    _require(incumbent_id in pool, f"Incumbent {incumbent_id} missing from pool")
    _require(1 <= k <= len(pool), f"Invalid subset size k={k} for pool of size {len(pool)}")

    features: Dict[str, Tuple[int, ...]] = {
        cid: extract_alpha_invariant_ast_vector(src) for cid, src in pool.items()
    }
    ordered_ids = list(pool.keys())
    naive_ids = ordered_ids[:k]
    naive_vs2 = vendi_score_q2_exact([features[cid] for cid in naive_ids])

    selected: List[str] = [incumbent_id]
    while len(selected) < k:
        best_cid: Optional[str] = None
        best_score = Fraction(-1, 1)
        for cid in ordered_ids:
            if cid in selected:
                continue
            trial = selected + [cid]
            score = vendi_score_q2_exact([features[x] for x in trial])
            if score > best_score:
                best_score = score
                best_cid = cid
        _require(best_cid is not None, "Failed to select next candidate")
        selected.append(best_cid)

    final_vs2 = vendi_score_q2_exact([features[cid] for cid in selected])
    return {
        "selected_ids": selected,
        "naive_ids": naive_ids,
        "vendi_vs2_exact_num": final_vs2.numerator,
        "vendi_vs2_exact_den": final_vs2.denominator,
        "vendi_vs2_float": float(final_vs2),
        "naive_vs2_float": float(naive_vs2),
        "feature_vectors": {cid: list(vec) for cid, vec in features.items()},
        "asymptotic_chebyshev16_base": sqrt(2.0 + sqrt(2.0 + sqrt(2.0))),
    }


def audit_setcover_r5_lean_certificate(
    repo_root: Path,
    *,
    run_compiler: bool = True,
    timeout_sec: int = 60,
) -> Dict[str, object]:
    """Audit `formal/SetCoverR5C3CarryAndTrifurcation.lean` for hygiene and optional `lean --trust=0` check."""
    lean_path = repo_root / "formal" / "SetCoverR5C3CarryAndTrifurcation.lean"
    raw = lean_path.read_bytes()
    txt = raw.decode("utf-8")

    public_theorems = [
        line.strip().split()[1]
        for line in txt.splitlines()
        if line.startswith("theorem ")
    ]
    print_axioms_lines = [
        line.strip()
        for line in txt.splitlines()
        if line.startswith("#print axioms ")
    ]
    decide_lines = [
        idx + 1
        for idx, line in enumerate(txt.splitlines())
        if "decide" in line and not line.lstrip().startswith("--") and not line.lstrip().startswith("/-!") and not line.lstrip().startswith("/-")
    ]

    result: Dict[str, object] = {
        "lean_file": lean_path.relative_to(repo_root).as_posix(),
        "spdx_mit": ("SPDX-License-Identifier: MIT" in txt),
        "chr36_count": raw.count(36),
        "set_option_count": txt.count("set_option"),
        "sorry_token_count": sum(
            1
            for line in txt.splitlines()
            if "sorry" in line and not line.lstrip().startswith("--") and "sorryAx" not in line
        ),
        "public_theorems": public_theorems,
        "public_theorem_count": len(public_theorems),
        "print_axioms_count": len(print_axioms_lines),
        "decide_line_numbers": decide_lines,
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
                [lean_bin, "--trust=0", str(lean_path)],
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


def format_bfile(min_h: int = 5, max_h: int = 100) -> str:
    """Generate OEIS b-file lines 'h a(h)' for h = min_h..max_h."""
    lines = ["# OEIS-21307-BBE819-1 b-file: h a(h) for h = 5..100 (offset 5,2)"]
    for h in range(min_h, max_h + 1):
        lines.append(f"{h} {rank_r5_closed_form(h)}")
    return "\n".join(lines) + "\n"


def run_full_audit() -> Dict[str, object]:
    """Run full four-engine cross-verification and return deterministic JSON audit receipt."""
    for h in range(5, 13):
        va = rank_primal_bitmask_gf2(h, 5)
        vb = rank_zeta_lucas_gf2(h, 5)
        vc = rank_c3_carry_module(h, 5)
        vd = rank_r5_closed_form(h)
        _require(va == vb == vc == vd, f"Engine mismatch at h={h}: {va}, {vb}, {vc}, {vd}")

    rec_seq = rank_r5_recurrence_sequence(40)
    for h in range(5, 41):
        vc = rank_c3_carry_module(h, 5)
        vd1 = rank_r5_closed_form(h)
        vd2 = rec_seq[h - 5]
        ub = chen_mao_zhang_lemma65_upper_bound(h, 5)
        _require(vc == vd1 == vd2, f"C3/ClosedForm/Recurrence mismatch at h={h}")
        _require(vd1 <= ub, f"Lemma 6.5 upper bound violated at h={h}")

    h5_16 = tuple(rank_c3_carry_module(h, 5) for h in range(5, 17))
    h17 = rank_c3_carry_module(17, 5)
    h5_24 = tuple(rank_c3_carry_module(h, 5) for h in range(5, 25))
    _require(h5_16 == EXPECTED_H5_TO_H16, f"h5_16 mismatch: {h5_16}")
    _require(h17 == EXPECTED_H17, f"h17 mismatch: {h17}")
    _require(h5_24 == EXPECTED_H5_TO_H24, f"h5_24 mismatch: {h5_24}")

    trifurcation = verify_trifurcation_at_ninth_term()
    return {
        "candidate_id": CANDIDATE_ID,
        "mathematical_offset": "5,2",
        "pg17_table_offset_meta_note": (
            "public.alplab_oeis_adaylari stores ofset=1 from pipe split; "
            "mathematical OEIS offset is 5,2 (h >= 5)"
        ),
        "verified_h5_to_h16": list(h5_16),
        "verified_h17": h17,
        "extended_h5_to_h24": list(h5_24),
        "trifurcation": trifurcation,
        "lemma65_comparison_h5_to_h17": [
            {
                "h": h,
                "exact_gf2_rank": rank_r5_closed_form(h),
                "lemma65_upper_bound": chen_mao_zhang_lemma65_upper_bound(h, 5),
            }
            for h in range(5, 18)
        ],
        "status": "PASS",
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="COI=0 Carbon Verifier for OEIS-21307-BBE819-1",
        allow_abbrev=False,
    )
    parser.add_argument("--bfile-out", type=Path, default=None, help="Optional path to write h=5..100 b-file")
    parser.add_argument("--json-out", type=Path, default=None, help="Optional path to write JSON audit receipt")
    args = parser.parse_args(argv)

    receipt = run_full_audit()
    if args.bfile_out is not None:
        btxt = format_bfile(5, 100)
        args.bfile_out.parent.mkdir(parents=True, exist_ok=True)
        args.bfile_out.write_text(btxt, encoding="utf-8")
        receipt["bfile_sha256"] = hashlib.sha256(btxt.encode("utf-8")).hexdigest()
    if args.json_out is not None:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(receipt, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
