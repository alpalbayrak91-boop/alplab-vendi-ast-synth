# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02 Showcase Engine (v7.2.0).

Ordered-WL + Schur-Hadamard Gram Vendi-Pareto Incumbent-as-Ingredient (IaI)
AST Splicer, Declaration-Boundary FormalConjectures Radar, and Independent
Exact Rational/Combinatorial Verifier.

Currency policy: 0.0000 USD (strictly zero ASCII-36 symbols).
Dependencies: Python 3.10+ standard library only.
"""
from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
import json
import math
import re
from typing import Dict, List, Optional, Sequence, Tuple


# ---------------------------------------------------------------------------
# 1. Comment-Aware Top-Level Lean 4 Declaration Scanner (Fixes FC-SCAN-1..3)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class FcDeclarationRecord:
    file_path: str
    decl_kind: str
    decl_name: str
    category: Optional[str]
    has_direct_sorry: bool
    has_formal_proof_tag: bool
    transitive_sorry_poisoned: bool
    conflicting_prs: Tuple[int, ...]
    status: str


def strip_lean_comments(text: str) -> str:
    """Strip nested /- ... -/ block comments and -- line comments preserving newlines."""
    out: List[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0 and not in_str:
            if ch == '"':
                in_str = True
                out.append(ch)
                i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    out.append(" ")
                    i += 1
                continue
            out.append(ch)
            i += 1
        elif in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
    return "".join(out)


_TOP_DECL_RE = re.compile(
    r"^(?P<attrs>(?:\s*@\[[^\]]*\]\s*)*)"
    r"(?P<mods>(?:(?:private|protected|noncomputable|unsafe|partial)\s+)*)"
    r"(?P<kind>theorem|lemma|def|abbrev|inductive|structure)\s+"
    r"(?P<name>[^\s:({\[]+)",
    re.MULTILINE,
)


def _mentions_symbol(segment: str, sym: str) -> bool:
    return bool(re.search(r"(?<![\w.])" + re.escape(sym) + r"(?![\w'])", segment))


def scan_fc_declaration_sorries(
    source_text: str,
    file_path: str,
    open_prs: Sequence[Dict[str, object]] = (),
) -> List[FcDeclarationRecord]:
    """Two-pass Lean 4 declaration scanner fixing FC-SCAN-1, FC-SCAN-2, and FC-SCAN-3."""
    clean = strip_lean_comments(source_text)
    matches = list(_TOP_DECL_RE.finditer(clean))
    stem = file_path.rsplit("/", 1)[-1].removesuffix(".lean").lower()

    parsed: List[Dict[str, object]] = []
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        segment = clean[start:end]
        attrs = m.group("attrs") or ""
        kind = m.group("kind")
        name = m.group("name")
        cat_match = re.search(r"@\[\s*category\s+([^,\]]+)", attrs)
        category = cat_match.group(1).strip() if cat_match else None
        has_formal_proof = "formal_proof" in attrs
        has_sorry = bool(re.search(r"\bsorry\b", segment))
        parsed.append(
            {
                "kind": kind,
                "name": name,
                "category": category,
                "has_formal_proof": has_formal_proof,
                "has_sorry": has_sorry,
                "segment": segment,
            }
        )

    # Pass 2: propagate transitive sorry taint across Classical.epsilon / Classical.choose
    # and sorry-backed existence/specification lemmas (e.g. OEIS/368630, OEIS/396843).
    tainted_symbols: set[str] = {
        str(d["name"]) for d in parsed if bool(d["has_sorry"]) and d["category"] != "test"
    }
    choice_defs: set[str] = {
        str(d["name"])
        for d in parsed
        if d["kind"] in ("def", "abbrev")
        and ("Classical.epsilon" in str(d["segment"]) or "Classical.choose" in str(d["segment"]))
    }
    # If file has any non-test sorry theorem (e.g. exists_unique_sequence := sorry),
    # any Classical.epsilon / Classical.choose def whose spec relies on sorry is poisoned.
    if tainted_symbols and choice_defs:
        tainted_symbols |= choice_defs

    changed = True
    while changed:
        changed = False
        for d in parsed:
            nm = str(d["name"])
            if nm in tainted_symbols or d["category"] == "test":
                continue
            seg = str(d["segment"])
            if any(_mentions_symbol(seg, ts) for ts in tainted_symbols):
                tainted_symbols.add(nm)
                changed = True

    records: List[FcDeclarationRecord] = []
    for d in parsed:
        kind = str(d["kind"])
        name = str(d["name"])
        category = d["category"] if isinstance(d["category"], str) else None
        has_formal_proof = bool(d["has_formal_proof"])
        has_sorry = bool(d["has_sorry"])
        seg = str(d["segment"])

        transitive_poisoned = any(
            ts != name and _mentions_symbol(seg, ts) for ts in tainted_symbols
        )

        pr_hits: List[int] = []
        for pr in open_prs:
            pr_num = int(pr["number"])
            title = str(pr.get("title", "")).lower()
            files = [str(f).lower() for f in pr.get("files", [])]
            file_hit = (
                file_path.lower() in files
                or any(file_path.lower().endswith(f) for f in files if f)
                or bool(re.search(r"\b" + re.escape(stem) + r"\b", title))
            )
            if not file_hit:
                continue
            specific_ak = re.findall(r"\ba_\d+\b", title)
            if specific_ak and re.fullmatch(r"a_\d+", name.lower()):
                if name.lower() in specific_ak:
                    pr_hits.append(pr_num)
            else:
                pr_hits.append(pr_num)

        if not has_sorry:
            status = "ALREADY_PROVED"
        elif has_formal_proof:
            status = "HAS_EXTERNAL_PROOF_LINK"
        elif transitive_poisoned:
            status = "TRANSITIVE_SORRY_BLOCKED"
        elif pr_hits:
            status = "OPEN_PR_CONFLICT"
        elif category == "test":
            status = "ACTIONABLE_ZERO_PR_TEST"
        else:
            status = "OPEN_CONJECTURE_OR_SOLVED_VARIANT"

        records.append(
            FcDeclarationRecord(
                file_path=file_path,
                decl_kind=kind,
                decl_name=name,
                category=category,
                has_direct_sorry=has_sorry,
                has_formal_proof_tag=has_formal_proof,
                transitive_sorry_poisoned=transitive_poisoned,
                conflicting_prs=tuple(sorted(set(pr_hits))),
                status=status,
            )
        )
    return records


# ---------------------------------------------------------------------------
# 2. Ordered-WL + Schur-Hadamard Gram Vendi-Pareto IaI AST Splicer
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class AstOperatorCandidate:
    operator_id: str
    domain_family: str
    target_theorem: str
    quality_score: float
    python_ast_source: str


def extract_ordered_wl_features(source: str, max_depth: int = 2) -> Counter[str]:
    """Extract position-aware Ordered Weisfeiler-Lehman subtree hashes up to max_depth."""
    tree = ast.parse(source)
    feats: Counter[str] = Counter()

    def visit(node: ast.AST) -> Tuple[str, ...]:
        base = type(node).__name__
        if isinstance(node, ast.BinOp):
            base = f"BinOp:{type(node.op).__name__}"
        elif isinstance(node, ast.Compare):
            ops = ",".join(type(op).__name__ for op in node.ops)
            base = f"Compare:{ops}"
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            base = f"Call:{node.func.id}"
        elif isinstance(node, ast.Constant):
            base = f"Const:{type(node.value).__name__}"

        child_labels = [visit(ch) for ch in ast.iter_child_nodes(node)]
        labels_by_d: List[str] = [base]
        feats[f"d0:{base}"] += 1
        for d in range(1, max_depth + 1):
            if not child_labels:
                cur = f"{base}()"
            else:
                parts = [
                    f"{pos}:{cl[min(d - 1, len(cl) - 1)]}"
                    for pos, cl in enumerate(child_labels)
                ]
                cur = hashlib.sha256(f"{base}({','.join(parts)})".encode("utf-8")).hexdigest()[:12]
            labels_by_d.append(cur)
            feats[f"d{d}:{cur}"] += 1
        return tuple(labels_by_d)

    visit(tree)
    return feats


def _cosine_counter(a: Counter[str], b: Counter[str]) -> float:
    na = math.sqrt(sum(v * v for v in a.values()))
    nb = math.sqrt(sum(v * v for v in b.values()))
    if na == 0.0 or nb == 0.0:
        return 0.0
    common = set(a.keys()) & set(b.keys())
    dot = sum(a[k] * b[k] for k in common)
    return max(0.0, min(1.0, dot / (na * nb)))


def build_schur_gram_matrix(
    candidates: Sequence[AstOperatorCandidate],
    alpha: float = 0.35,
    wl_depth: int = 2,
) -> List[List[float]]:
    """Construct PSD unit-diagonal Schur-Hadamard Gram matrix K_Schur."""
    if not (0.0 <= alpha <= 1.0):
        raise ValueError("alpha must lie in [0.0, 1.0]")
    feats = [extract_ordered_wl_features(c.python_ast_source, max_depth=wl_depth) for c in candidates]
    n = len(candidates)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            g_owl = _cosine_counter(feats[i], feats[j])
            g_dom = 1.0 if candidates[i].domain_family == candidates[j].domain_family else 0.0
            val = alpha * g_owl + (1.0 - alpha) * (g_owl * g_dom)
            gram[i][j] = val
            gram[j][i] = val
    return gram


def symmetric_eigenvalues_jacobi(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Pure-stdlib cyclic Jacobi symmetric eigenvalue solver."""
    n = len(mat)
    if n == 0:
        return []
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off_norm += a[p][q] * a[p][q]
        if math.sqrt(off_norm) < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau) if tau != 0.0 else 1.0
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    return sorted([a[i][i] for i in range(n)], reverse=True)


def compute_vendi_metrics(
    gram: Sequence[Sequence[float]],
    qualities: Optional[Sequence[float]] = None,
) -> Dict[str, float]:
    """Compute exact VS_1 (von Neumann entropy exponential), VS_2 (collision), and qVS."""
    n = len(gram)
    if n == 0:
        return {"vs1": 0.0, "vs2": 0.0, "qvs1": 0.0, "qvs2": 0.0, "min_eig": 0.0}
    eigs = symmetric_eigenvalues_jacobi(gram)
    min_eig = min(eigs)
    probs = [max(0.0, lam / float(n)) for lam in eigs]
    total_p = sum(probs)
    if total_p > 0:
        probs = [p / total_p for p in probs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    sum_sq = sum(p * p for p in probs)
    vs2 = (1.0 / sum_sq) if sum_sq > 0 else 0.0
    mean_q = (sum(qualities) / len(qualities)) if qualities else 1.0
    return {
        "vs1": vs1,
        "vs2": vs2,
        "qvs1": mean_q * vs1,
        "qvs2": mean_q * vs2,
        "min_eig": min_eig,
    }


def select_iai_vendi_pareto_subset(
    candidates: Sequence[AstOperatorCandidate],
    k: int = 6,
    alpha: float = 0.35,
) -> Dict[str, object]:
    """Incumbent-as-Ingredient (IaI) greedy Vendi-Pareto subset splicer vs top-k quality baseline."""
    if k <= 0 or k > len(candidates):
        raise ValueError("k must satisfy 1 <= k <= len(candidates)")
    full_gram = build_schur_gram_matrix(candidates, alpha=alpha)

    def sub_metrics(indices: Sequence[int]) -> Dict[str, float]:
        sub_g = [[full_gram[i][j] for j in indices] for i in indices]
        sub_q = [candidates[i].quality_score for i in indices]
        return compute_vendi_metrics(sub_g, sub_q)

    quality_ranked = sorted(range(len(candidates)), key=lambda idx: (-candidates[idx].quality_score, idx))[:k]
    baseline_stats = sub_metrics(quality_ranked)

    selected: List[int] = [quality_ranked[0]]
    remaining = [idx for idx in range(len(candidates)) if idx != selected[0]]
    while len(selected) < k:
        best_idx = remaining[0]
        best_score = -1.0
        for cand_idx in remaining:
            trial = selected + [cand_idx]
            m_stats = sub_metrics(trial)
            if m_stats["qvs1"] > best_score + 1e-12:
                best_score = m_stats["qvs1"]
                best_idx = cand_idx
        selected.append(best_idx)
        remaining.remove(best_idx)

    iai_stats = sub_metrics(selected)
    ablation_rows: List[Dict[str, float]] = []
    for abl_alpha in (0.0, 0.35, 0.50, 1.0):
        g_abl = build_schur_gram_matrix([candidates[i] for i in selected], alpha=abl_alpha)
        q_abl = [candidates[i].quality_score for i in selected]
        st = compute_vendi_metrics(g_abl, q_abl)
        ablation_rows.append(
            {
                "alpha": abl_alpha,
                "vs1": round(st["vs1"], 6),
                "vs2": round(st["vs2"], 6),
                "qvs1": round(st["qvs1"], 6),
                "min_eig": round(st["min_eig"], 9),
            }
        )

    return {
        "selected_operator_ids": [candidates[i].operator_id for i in selected],
        "selected_domains": [candidates[i].domain_family for i in selected],
        "baseline_operator_ids": [candidates[i].operator_id for i in quality_ranked],
        "iai_metrics": {key: round(val, 6) for key, val in iai_stats.items()},
        "baseline_metrics": {key: round(val, 6) for key, val in baseline_stats.items()},
        "vs1_gain_ratio": round(iai_stats["vs1"] / max(1e-12, baseline_stats["vs1"]), 6),
        "qvs1_gain_delta": round(iai_stats["qvs1"] - baseline_stats["qvs1"], 6),
        "ablation": ablation_rows,
    }


def default_k4_operator_pool() -> List[AstOperatorCandidate]:
    """12 AST proof/synthesis operators across 6 mathematical families (with near-duplicate distractors)."""
    return [
        AstOperatorCandidate(
            operator_id="OP-PS-SUBST-TRUNC-1",
            domain_family="power_series_truncation",
            target_theorem="OeisA158110.a_2",
            quality_score=0.995,
            python_ast_source="def ps_exp_subst(n, q, m):\n    acc = [Fraction(0)] * (n + 1)\n    acc[0] = Fraction(1)\n    return sum(acc[d] for d in range(n + 1))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-PS-SUBST-TRUNC-DUP1",
            domain_family="power_series_truncation",
            target_theorem="OeisA158110.a_1",
            quality_score=0.994,
            python_ast_source="def ps_exp_subst_b(n, q, m):\n    buf = [Fraction(0)] * (n + 1)\n    buf[0] = Fraction(1)\n    return sum(buf[d] for d in range(n + 1))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-PS-SUBST-TRUNC-DUP2",
            domain_family="power_series_truncation",
            target_theorem="OeisA158110.a_0",
            quality_score=0.993,
            python_ast_source="def ps_exp_subst_c(n, q, m):\n    arr = [Fraction(0)] * (n + 1)\n    arr[0] = Fraction(1)\n    return sum(arr[d] for d in range(n + 1))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-PS-SUBST-TRUNC-DUP3",
            domain_family="power_series_truncation",
            target_theorem="OeisA158110.a_3",
            quality_score=0.992,
            python_ast_source="def ps_exp_subst_d(n, q, m):\n    vec = [Fraction(0)] * (n + 1)\n    vec[0] = Fraction(1)\n    return sum(vec[d] for d in range(n + 1))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-PS-SUBST-TRUNC-DUP4",
            domain_family="power_series_truncation",
            target_theorem="OeisA158110.a_3_alt",
            quality_score=0.991,
            python_ast_source="def ps_exp_subst_e(n, q, m):\n    res = [Fraction(0)] * (n + 1)\n    res[0] = Fraction(1)\n    return sum(res[d] for d in range(n + 1))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-PS-SUBST-TRUNC-DUP5",
            domain_family="power_series_truncation",
            target_theorem="OeisA158110.a_2_alt",
            quality_score=0.990,
            python_ast_source="def ps_exp_subst_f(n, q, m):\n    out = [Fraction(0)] * (n + 1)\n    out[0] = Fraction(1)\n    return sum(out[d] for d in range(n + 1))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-POLY-MSS-NATDEG",
            domain_family="polynomial_natdegree_squeeze",
            target_theorem="Arxiv.2602.05192.finiteAdditiveConvolution_degree",
            quality_score=0.985,
            python_ast_source="def mss_conv_deg(p, q):\n    n = len(p) - 1\n    lead = p[n] * q[n]\n    return n if lead != 0 else -1\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-ADD-GREEDY-INTERVAL",
            domain_family="greedy_interval_induction",
            target_theorem="Erdos359.erdos_359.variants.isGoodFor_1_low_values",
            quality_score=0.982,
            python_ast_source="def next_avoid(seq):\n    banned = {sum(seq[i:j+1]) for i in range(len(seq)) for j in range(i, len(seq))}\n    m = seq[-1] + 1\n    while m in banned:\n        m += 1\n    return m\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-BOOL-OWNER-BIJECTION",
            domain_family="boolean_block_owner_bijection",
            target_theorem="StrongSensitivityConjecture.nisanExample_blockSensitivity",
            quality_score=0.988,
            python_ast_source="def owner_index(i, m):\n    if i < 2 * m:\n        return i\n    return 2 * m + ((i - 2 * m) // 2)\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-EUCL-GRAM3-DET",
            domain_family="euclidean_gram3_determinant",
            target_theorem="Erdos91.erdos_91.test.unitSquare_optimal",
            quality_score=0.978,
            python_ast_source="def gram3_det(g11, g22, g33, g12, g13, g23):\n    return (g11 * (g22 * g33 - g23 * g23)\n            - g12 * (g12 * g33 - g23 * g13)\n            + g13 * (g12 * g23 - g22 * g13))\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-HYP-OFFDIAG-EXCESS",
            domain_family="hypergraph_offdiag_excess",
            target_theorem="Erdos21.card_twelve_five_v20_impossible",
            quality_score=0.989,
            python_ast_source="def hypergraph_v4_gap(v_count, n4_count, edge_k_list):\n    lhs = n4_count * (n4_count - 1)\n    rhs = sum(k * (k - 1) for k in edge_k_list)\n    return lhs > rhs and (n4_count + 3 * v_count <= 66)\n",
        ),
        AstOperatorCandidate(
            operator_id="OP-QUTRIT-HESSE-CYCLOTOMIC",
            domain_family="cyclotomic_frame_overlap",
            target_theorem="OpenQuantumProblem23.hasSICPOVM_three",
            quality_score=0.986,
            python_ast_source="def cyclotomic_norm_sq(a, b):\n    return a * a - a * b + b * b\n",
        ),
    ]


# ---------------------------------------------------------------------------
# 3. Independent Exact Rational / Combinatorial Dual Verifier
# ---------------------------------------------------------------------------

def verify_oeis_a158110(max_n: int = 4) -> List[Fraction]:
    """Exact Q[[X]] composition exp(sum_{k>=1} 2^(k^3) x^k / k) up to degree max_n."""
    log_s = [Fraction(0)] + [Fraction(2 ** (k ** 3), k) for k in range(1, max_n + 1)]

    def poly_mul(p: List[Fraction], q: List[Fraction]) -> List[Fraction]:
        res = [Fraction(0)] * (max_n + 1)
        for i, pi in enumerate(p):
            if pi == 0:
                continue
            for j in range(max_n + 1 - i):
                res[i + j] += pi * q[j]
        return res

    out = [Fraction(0)] * (max_n + 1)
    pow_l = [Fraction(1 if i == 0 else 0) for i in range(max_n + 1)]
    fact = 1
    for d in range(max_n + 1):
        if d > 0:
            fact *= d
            pow_l = poly_mul(pow_l, log_s)
        inv_f = Fraction(1, fact)
        for k in range(max_n + 1):
            out[k] += inv_f * pow_l[k]
    return out


def verify_firstproof4_degree() -> bool:
    """Verify finiteAdditiveConvolution degree preservation on exact rational polynomials n=0..4."""
    for n in range(0, 5):
        p = [Fraction((-1) ** i * (i + 2), 1) for i in range(n)] + [Fraction(3, 2)]
        q = [Fraction(i + 1, 3) for i in range(n)] + [Fraction(-5, 7)]
        conv = [Fraction(0)] * (n + 1)
        for k in range(n + 1):
            ck = Fraction(0)
            denom = math.factorial(n) * math.factorial(n - k)
            for i in range(k + 1):
                j = k - i
                num = math.factorial(n - i) * math.factorial(n - j)
                ck += Fraction(num, denom) * p[n - i] * q[n - j]
            conv[n - k] = ck
        if conv[n] == 0 or conv[n] != p[n] * q[n]:
            return False
    return True


def verify_erdos359_sequence(num_terms: int = 10) -> List[int]:
    """Compute exact greedy consecutive-sum-avoiding sequence starting at A(0)=1."""
    seq = [1]
    while len(seq) < num_terms:
        banned = set()
        m_len = len(seq)
        for a in range(m_len):
            s = 0
            for b in range(a, m_len):
                s += seq[b]
                banned.add(s)
        cand = seq[-1] + 1
        while cand in banned:
            cand += 1
        seq.append(cand)
    return seq


def verify_nisan_example_small_n() -> Dict[str, Dict[str, int]]:
    """Exact hypercube sensitivity (n=4, 8) and symmetry-reduced exact block sensitivity (n=4, 8)."""
    results: Dict[str, Dict[str, int]] = {}
    for n in (4, 8):
        half = n // 2
        accept = {half, half + 1}

        def f_wt(w: int) -> bool:
            return w in accept

        max_s = 0
        for bits in itertools.product((0, 1), repeat=n):
            w = sum(bits)
            fx = f_wt(w)
            s_x = sum(1 for b in bits if f_wt(w - 1 if b == 1 else w + 1) != fx)
            if s_x > max_s:
                max_s = s_x

        max_bs = 0
        for w in range(n + 1):
            fx = f_wt(w)
            valid_types: List[Tuple[int, int]] = []
            for o in range(w + 1):
                for z in range(n - w + 1):
                    if o + z == 0:
                        continue
                    if f_wt(w - o + z) != fx:
                        valid_types.append((o, z))
            minimal_types = [
                (o, z)
                for (o, z) in valid_types
                if not any(
                    (o2 <= o and z2 <= z and (o2, z2) != (o, z))
                    for (o2, z2) in valid_types
                )
            ]
            dp = [[0] * (n - w + 1) for _ in range(w + 1)]
            for o_cost, z_cost in minimal_types:
                for uo in range(o_cost, w + 1):
                    for uz in range(z_cost, n - w + 1):
                        cand = dp[uo - o_cost][uz - z_cost] + 1
                        if cand > dp[uo][uz]:
                            dp[uo][uz] = cand
            best_w = max(max(row) for row in dp)
            if best_w > max_bs:
                max_bs = best_w
        results[f"n={n}"] = {"sensitivity": max_s, "block_sensitivity": max_bs}
    return results


def verify_erdos21_degree_profiles() -> Dict[str, object]:
    """Enumerate all (v_count, n2, n3, n4) profiles for |F|=12, 5-uniform intersecting families."""
    profile_rows: List[Dict[str, object]] = []
    for v_count in range(15, 22):
        for n4 in range(0, v_count + 1):
            n3 = 60 - 2 * v_count - 2 * n4
            n2 = v_count - n3 - n4
            if n2 < 0 or n3 < 0:
                continue
            sum_pairs = 2 * n2 + 6 * n3 + 12 * n4
            if sum_pairs < 132:
                continue
            excess = sum_pairs - 132
            target_sum_k = 4 * n4
            need_offdiag = n4 * (n4 - 1)
            witness_count = 0

            def backtrack(pos: int, max_k: int, rem_k: int, rem_exc: int, acc_off: int) -> None:
                nonlocal witness_count
                if pos == 12:
                    if rem_k == 0 and acc_off >= need_offdiag:
                        witness_count += 1
                    return
                rem_slots = 12 - pos
                if rem_k < 0 or rem_k > rem_slots * max_k:
                    return
                for kv in range(min(max_k, rem_k), -1, -1):
                    exc_need = 0 if kv <= 2 else (kv - 2)
                    if exc_need <= rem_exc:
                        backtrack(pos + 1, kv, rem_k - kv, rem_exc - exc_need, acc_off + kv * (kv - 1))

            backtrack(0, 5, target_sum_k, excess, 0)
            profile_rows.append(
                {
                    "V": v_count,
                    "n2": n2,
                    "n3": n3,
                    "n4": n4,
                    "excess": excess,
                    "n4_plus_3V": n4 + 3 * v_count,
                    "k_vector_witnesses": witness_count,
                }
            )
    v20_witnesses = sum(int(r["k_vector_witnesses"]) for r in profile_rows if r["V"] == 20)
    v21_witnesses = sum(int(r["k_vector_witnesses"]) for r in profile_rows if r["V"] == 21)
    v19_ge10_witnesses = sum(
        int(r["k_vector_witnesses"]) for r in profile_rows if r["V"] == 19 and int(r["n4"]) >= 10
    )
    return {
        "total_pair_feasible_profiles": len(profile_rows),
        "v20_k_witnesses": v20_witnesses,
        "v21_k_witnesses": v21_witnesses,
        "v19_n4_ge_10_k_witnesses": v19_ge10_witnesses,
        "profiles": profile_rows,
    }


def verify_hesse_sic_povm_cyclotomic() -> Dict[str, object]:
    """Exact Q(omega) (omega^2 = -1 - omega) verification of the 9 Hesse qutrit vectors."""
    Cy = Tuple[Fraction, Fraction]
    zero: Cy = (Fraction(0), Fraction(0))
    one: Cy = (Fraction(1), Fraction(0))
    minus_one: Cy = (Fraction(-1), Fraction(0))
    minus_omega: Cy = (Fraction(0), Fraction(-1))
    minus_omega2: Cy = (Fraction(1), Fraction(1))

    def cy_add(x: Cy, y: Cy) -> Cy:
        return (x[0] + y[0], x[1] + y[1])

    def cy_mul(x: Cy, y: Cy) -> Cy:
        ac = x[0] * y[0]
        bd = x[1] * y[1]
        ad_bc = x[0] * y[1] + x[1] * y[0]
        return (ac - bd, ad_bc - bd)

    def cy_conj(x: Cy) -> Cy:
        return (x[0] - x[1], -x[1])

    def cy_norm_sq(x: Cy) -> Fraction:
        prod = cy_mul(cy_conj(x), x)
        assert prod[1] == 0
        return prod[0]

    raw_vecs: List[Tuple[Cy, Cy, Cy]] = [
        (zero, one, minus_one),
        (zero, one, minus_omega),
        (zero, one, minus_omega2),
        (minus_one, zero, one),
        (minus_omega, zero, one),
        (minus_omega2, zero, one),
        (one, minus_one, zero),
        (one, minus_omega, zero),
        (one, minus_omega2, zero),
    ]
    norms = []
    off_overlaps = []
    for i in range(9):
        ip_ii = zero
        for c in range(3):
            ip_ii = cy_add(ip_ii, cy_mul(cy_conj(raw_vecs[i][c]), raw_vecs[i][c]))
        assert ip_ii[1] == 0
        norms.append(ip_ii[0] * Fraction(1, 2))
        for j in range(9):
            if i == j:
                continue
            ip_ij = zero
            for c in range(3):
                ip_ij = cy_add(ip_ij, cy_mul(cy_conj(raw_vecs[i][c]), raw_vecs[j][c]))
            ov = cy_norm_sq(ip_ij) * Fraction(1, 4)
            off_overlaps.append(ov)
    return {
        "num_vectors": len(raw_vecs),
        "all_unit_norm": all(v == Fraction(1, 1) for v in norms),
        "num_ordered_offdiag_pairs": len(off_overlaps),
        "all_offdiag_quarter": all(v == Fraction(1, 4) for v in off_overlaps),
    }


def verify_all_math_claims() -> Dict[str, object]:
    a158110 = verify_oeis_a158110(3)
    fp4_ok = verify_firstproof4_degree()
    e359 = verify_erdos359_sequence(8)
    nisan = verify_nisan_example_small_n()
    e21 = verify_erdos21_degree_profiles()
    hesse = verify_hesse_sic_povm_cyclotomic()
    splicer = select_iai_vendi_pareto_subset(default_k4_operator_pool(), k=6, alpha=0.35)
    return {
        "oeis_a158110_0_to_3": [int(x) for x in a158110],
        "firstproof4_degree_preserved": fp4_ok,
        "erdos359_0_to_7": e359,
        "nisan_small_n": nisan,
        "erdos21_summary": {
            "total_pair_feasible_profiles": e21["total_pair_feasible_profiles"],
            "v20_k_witnesses": e21["v20_k_witnesses"],
            "v21_k_witnesses": e21["v21_k_witnesses"],
            "v19_n4_ge_10_k_witnesses": e21["v19_n4_ge_10_k_witnesses"],
        },
        "hesse_d3_sicpovm": hesse,
        "vendi_splicer": splicer,
    }


if __name__ == "__main__":
    print(json.dumps(verify_all_math_claims(), indent=2, sort_keys=True))
