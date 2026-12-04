#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02: FormalConjectures Vendi AST + Open-PR Collision Radar.

Implements:
  1. Declaration-scoped Lean 4 scanner supporting Unicode identifiers (e.g. tau_two),
     guillemet namespaces (e.g. Arxiv.<<0805.3777>>), and comment stripping.
  2. Intra-file transitive sorry taint detector (catching Classical.epsilon sorry traps
     such as OEIS/396843 source_existence -> series_spec -> a_2).
  3. Multi-surface collision filter across upstream open PRs, fork branches, and local
     formal/*.lean theorems.
  4. 12-channel normalized mathematical-domain & AST kernel with Vendi Score
     (VS_1, VS_2; Friedman & Dieng 2023 arXiv:2210.02410, Pasarkar & Dieng 2023 arXiv:2310.12952)
     greedy maximum-diversity subset selection.

Cost policy: 0.0000 USD (pure Python 3 stdlib).
"""
from __future__ import annotations

from dataclasses import dataclass
import math
from pathlib import Path
import re
from typing import List, Sequence, Set, Tuple

MODULE_VERSION = "1.0.0"
COST_POLICY = "0.0000 USD"

_DECL_BOUNDARY_RE = re.compile(
    r"(?m)^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|unsafe\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure|class)\s+([^\s({:\[]+)"
)
_CAT_RE = re.compile(r"@\[category\s+([^\]]+)\]")
_NS_RE = re.compile(r"(?m)^namespace\s+([^\s]+)")

AST_CHANNELS: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("modular_power_series", ("PowerSeries", "RamanujanTau", "coeff", "pochhammer", "Modular")),
    ("diophantine_equidist", ("fract", "AccumulationPoint", "Tendsto", "nhds", "Equidistribution")),
    ("multilinear_zariski", ("Holor", "cprank", "Matrix", "det", "Polynomial", "Dense", "IsOpen")),
    ("extremal_combinatorics", ("SimpleGraph", "CliqueFree", "Finset", "maximalLength", "sSup")),
    ("algebraic_structures", ("Semiring", "Ideal", "MvPolynomial", "Subgroup", "IsCyclic")),
    ("number_theory_divisors", ("Prime", "divisors", "Perfect", "ModEq", "ZMod", "gcd")),
    ("measure_convex_geometry", ("MeasureTheory", "volume", "Convex", "Euclidean", "MetricSpace")),
    ("computability_complexity", ("TM2", "Complexity", "Turing", "Computable", "BPP")),
    ("complex_harmonic_analysis", ("Complex", "Analytic", "deriv", "Gamma", "Normed")),
    ("inductive_order_lattice", ("sInf", "csSup", "BddAbove", "IsGreatest", "IsLeast", "Filter")),
    ("homological_category", ("CategoryTheory", "Cohomology", "Module", "LinearEquiv")),
    ("group_symmetry_dynamics", ("DihedralGroup", "alternatingGroup", "Perm", "Periodic")),
)


@dataclass(frozen=True)
class LeanTargetRecord:
    rel_path: str
    namespace: str
    name: str
    category: str
    has_direct_sorry: bool
    has_transitive_helper_sorry: bool
    open_pr_collision: bool
    repo_collision: bool
    features: Tuple[float, ...]

    @property
    def full_name(self) -> str:
        return f"{self.namespace}.{self.name}" if self.namespace else self.name


def split_guillemet_namespace(ns: str) -> List[str]:
    """Split Lean namespace on dots outside French guillemets."""
    parts: List[str] = []
    buf: List[str] = []
    in_guil = False
    for ch in ns.strip():
        if ch == "\u00ab":
            in_guil = True
            buf.append(ch)
        elif ch == "\u00bb":
            in_guil = False
            buf.append(ch)
        elif ch == "." and not in_guil:
            if buf:
                parts.append("".join(buf))
                buf = []
        else:
            buf.append(ch)
    if buf:
        parts.append("".join(buf))
    return parts


def strip_lean_comments(text: str) -> str:
    out: List[str] = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            while i < n and text[i] != "\n":
                i += 1
            continue
        if text[i : i + 2] == "/-":
            depth += 1
            i += 2
            continue
        if depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(text[i])
        i += 1
    return "".join(out)


def extract_feature_vector(rel_path: str, category: str, body: str) -> Tuple[float, ...]:
    blob = f"{rel_path} {category} {body}"
    raw: List[float] = []
    for _, tokens in AST_CHANNELS:
        hits = sum(1.0 for tok in tokens if tok in blob)
        raw.append(hits)
    norm = math.sqrt(sum(v * v for v in raw))
    if norm <= 1e-12:
        unif = 1.0 / math.sqrt(len(AST_CHANNELS))
        return tuple(unif for _ in AST_CHANNELS)
    return tuple(v / norm for v in raw)


def scan_lean_file(
    rel_path: str,
    text: str,
    pr_blob_lower: str = "",
    seen_theorems: Set[str] | None = None,
    fork_files: Set[str] | None = None,
) -> List[LeanTargetRecord]:
    seen = seen_theorems or set()
    forks = fork_files or set()
    cleaned = strip_lean_comments(text)
    ns_match = _NS_RE.search(cleaned)
    ns = ".".join(split_guillemet_namespace(ns_match.group(1))) if ns_match else ""
    matches = list(_DECL_BOUNDARY_RE.finditer(cleaned))
    decls: List[Tuple[str, str, str, str, str]] = []
    sorry_decls: Set[str] = set()
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
        chunk = cleaned[start:end]
        after_name = cleaned[m.end() : end]
        kind, name = m.group(1), m.group(2)
        header_prefix = cleaned[start : m.end()]
        cat_m = _CAT_RE.findall(header_prefix)
        cat = cat_m[-1].strip() if cat_m else ""
        has_sorry = bool(re.search(r"\bsorry\b", after_name))
        if has_sorry:
            sorry_decls.add(name)
        decls.append((kind, name, cat, chunk, after_name))

    changed = True
    while changed:
        changed = False
        for kind, name, _, _, after_name in decls:
            if name in sorry_decls:
                continue
            if kind in ("def", "abbrev", "lemma"):
                if any(re.search(rf"(?<![\w']){re.escape(h)}(?![\w'])", after_name) for h in sorry_decls):
                    sorry_decls.add(name)
                    changed = True

    stem = Path(rel_path).stem.lower()
    stem_pr = len(stem) >= 4 and stem in pr_blob_lower
    records: List[LeanTargetRecord] = []
    for kind, name, cat, chunk, after_name in decls:
        if kind not in ("theorem", "lemma") or not cat:
            continue
        if "research open" in cat or "formal_proof" in cat:
            continue
        has_sorry = bool(re.search(r"\bsorry\b", after_name))
        if not has_sorry:
            continue
        trans_sorry = any(
            h != name and bool(re.search(rf"(?<![\w']){re.escape(h)}(?![\w'])", after_name))
            for h in sorry_decls
        )
        short = name.split(".")[-1]
        pr_hit = (
            stem_pr
            or (rel_path in forks)
            or (name.lower() in pr_blob_lower)
            or (len(short) >= 5 and short.lower() in pr_blob_lower)
        )
        repo_hit = (name in seen) or (short in seen) or (f"{ns}.{name}" in seen)
        feats = extract_feature_vector(rel_path, cat, chunk)
        records.append(
            LeanTargetRecord(
                rel_path=rel_path,
                namespace=ns,
                name=name,
                category=cat,
                has_direct_sorry=has_sorry,
                has_transitive_helper_sorry=trans_sorry,
                open_pr_collision=pr_hit,
                repo_collision=repo_hit,
                features=feats,
            )
        )
    return records


def jacobi_eigenvalues_sym(mat: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    """Pure-stdlib cyclic Jacobi solver for real symmetric matrices."""
    n = len(mat)
    if n == 0:
        return []
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter):
        p, q, best = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > best:
                    best = abs(a[i][j])
                    p, q = i, j
        if best < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            t = 1.0
        else:
            tau = diff / (2.0 * a[p][q])
            t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp, arq = a[r][p], a[r][q]
                a[r][p] = a[p][r] = c * arp - s * arq
                a[r][q] = a[q][r] = s * arp + c * arq
    return [max(0.0, a[i][i]) for i in range(n)]


def compute_vendi_scores(vectors: Sequence[Sequence[float]]) -> Tuple[float, float]:
    """Return (VS_1, VS_2) on normalized similarity matrix K_ij = <x_i, x_j> / n."""
    n = len(vectors)
    if n == 0:
        return (0.0, 0.0)
    if n == 1:
        return (1.0, 1.0)
    gram = [
        [sum(vectors[i][d] * vectors[j][d] for d in range(len(vectors[0]))) / n for j in range(n)]
        for i in range(n)
    ]
    eigs = jacobi_eigenvalues_sym(gram)
    total = sum(eigs)
    if total <= 1e-15:
        return (1.0, 1.0)
    probs = [lam / total for lam in eigs if lam > 1e-14]
    vs1 = math.exp(-sum(p * math.log(p) for p in probs))
    vs2 = 1.0 / sum(p * p for p in probs)
    return (vs1, vs2)


def greedy_vendi_select(records: Sequence[LeanTargetRecord], k: int) -> Tuple[List[LeanTargetRecord], float, float]:
    eligible = [
        r for r in records
        if not r.open_pr_collision and not r.repo_collision and not r.has_transitive_helper_sorry
    ]
    chosen: List[LeanTargetRecord] = []
    remaining = list(eligible)
    while len(chosen) < k and remaining:
        best_idx = 0
        best_vs1 = -1.0
        for idx, cand in enumerate(remaining):
            vs1, _ = compute_vendi_scores([r.features for r in chosen] + [cand.features])
            if vs1 > best_vs1 + 1e-12:
                best_vs1 = vs1
                best_idx = idx
        chosen.append(remaining.pop(best_idx))
    vs1, vs2 = compute_vendi_scores([r.features for r in chosen])
    return chosen, vs1, vs2
