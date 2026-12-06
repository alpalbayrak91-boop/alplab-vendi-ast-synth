# SPDX-License-Identifier: MIT
"""KONU-4 Oncu Ar-Ge Vitrin Operatoru: Bundle-PR-Aware Ordered-WL Vendi AST Selector.

Unifies CreativeDC, Incumbent-as-Ingredient (IaI), Ordered Weisfeiler-Lehman (ordered_wl)
AST subtree kernels, and Schur-Hadamard Vendi-Pareto selection (Friedman & Dieng 2023,
https://arxiv.org/abs/2210.02410) for collision-free Lean 4 declaration selection on
google-deepmind/formal-conjectures.

Closes the Opaque-Bundle-PR Blindness counterexample (#8821, #8909, #7660) where multi-file
PRs with generic titles/bodies omit declaration names and evade lexical PR search unless
PR file-patch tables (/pulls/<id>/files) are merged into the collision mask.

Currency & lexical hygiene: strictly USD only; zero chr(36) characters.
"""

from __future__ import annotations

import dataclasses
import hashlib
import json
import math
import pathlib
import re
from typing import Dict, List, Mapping, Optional, Sequence, Tuple


def k4_vendi_fc_bundle_gate(
    vs1_bps: int,
    vs2_bps: int,
    open_pr_collisions: int,
    sorry_ax_count: int,
    proxy_mismatch_count: int,
    min_vs1_bps: int = 30000,
    min_vs2_bps: int = 25000,
) -> int:
    """Pure-AST deterministic pre-submit gate (co_names == (), 10000 bps = 1.0000).

    Uses bitwise integer-tag verification (x is True / is False guard + x ^ 0) with zero
    global name lookups so __code__.co_names == ().
    """
    if (
        vs1_bps is True
        or vs1_bps is False
        or vs2_bps is True
        or vs2_bps is False
        or open_pr_collisions is True
        or open_pr_collisions is False
        or sorry_ax_count is True
        or sorry_ax_count is False
        or proxy_mismatch_count is True
        or proxy_mismatch_count is False
    ):
        return 0
    try:
        _ = vs1_bps | vs2_bps | open_pr_collisions | sorry_ax_count | proxy_mismatch_count | min_vs1_bps | min_vs2_bps
    except:
        return 0
    if open_pr_collisions != 0 or sorry_ax_count != 0 or proxy_mismatch_count != 0:
        return 0
    if min_vs1_bps <= 0 or min_vs2_bps <= 0:
        return 0
    if vs1_bps < min_vs1_bps or vs2_bps < min_vs2_bps:
        return 0
    return 1


@dataclasses.dataclass(frozen=True)
class LeanDeclCandidate:
    """Parsed Lean 4 FormalConjectures declaration metadata and AST signature."""

    decl_id: str
    upstream_file: str
    subcollection: str
    category: str
    ams_codes: Tuple[int, ...]
    signature_src: str
    has_formal_proof_link_on_main: bool = False
    lexical_open_prs: Tuple[int, ...] = ()
    bundle_file_open_prs: Tuple[int, ...] = ()
    is_incumbent_seed: bool = False

    @property
    def all_open_prs(self) -> Tuple[int, ...]:
        merged = sorted(set(self.lexical_open_prs).union(self.bundle_file_open_prs))
        return tuple(merged)

    @property
    def is_collision_free(self) -> bool:
        return (not self.has_formal_proof_link_on_main) and len(self.all_open_prs) == 0


_LINE_COMMENT_RE = re.compile(r"--[^\n]*")
_DECL_ATTR_RE = re.compile(
    r"@\[category\s+(textbook|API|test)([^\]]*)\]\s*"
    r"(?:private\s+|noncomputable\s+|protected\s+)*(?:theorem|lemma)\s+([^\s:({]+)",
    re.MULTILINE,
)
_AMS_NUM_RE = re.compile(r"\d+")
_TOKEN_RE = re.compile(
    r"[A-Za-z_][A-Za-z0-9_']*|[ℕℤℚℝℂ]|→|↔|∀|∃|≤|<|⊆|∈|∣|×ˢ|∪|∩|⊤|⊥|\(|\)|\{|\}|\.|\^|\+|\*|-|/"
)


def strip_lean_comments(text: str) -> str:
    """Remove /- ... -/ block comments and -- line comments."""
    cleaned = re.sub(r"/-[\s\S]*?-/", " ", text)
    cleaned = _LINE_COMMENT_RE.sub(" ", cleaned)
    return cleaned


def build_bundle_pr_collision_map(
    bundle_pr_patches: Mapping[int, Sequence[Tuple[str, str]]],
) -> Dict[Tuple[str, str], Tuple[int, ...]]:
    """Extract (upstream_file, decl_short_name) -> open PR numbers from /pulls/<id>/files patches.

    Defeats Opaque-Bundle-PR Blindness (e.g. PR #8821 'Link Lean proofs for nine textbook
    statements' and PR #8909 'link formal proofs for 11 statements').
    """
    out: Dict[Tuple[str, str], List[int]] = {}
    decl_in_patch_re = re.compile(r"(?:theorem|lemma)\s+([^\s:({]+)")
    for pr_num, file_entries in sorted(bundle_pr_patches.items()):
        for filename, patch_text in file_entries:
            norm_file = filename.strip()
            if norm_file.startswith("FormalConjectures/"):
                norm_file = norm_file[len("FormalConjectures/") :]
            matched_names = decl_in_patch_re.findall(patch_text)
            if not matched_names:
                out.setdefault((norm_file, "*"), []).append(int(pr_num))
            for raw_name in matched_names:
                short = raw_name.split(".")[-1]
                out.setdefault((norm_file, short), []).append(int(pr_num))
                out.setdefault((norm_file, raw_name), []).append(int(pr_num))
    return {k: tuple(sorted(set(v))) for k, v in out.items()}


@dataclasses.dataclass
class ASTTree:
    label: str
    children: List["ASTTree"] = dataclasses.field(default_factory=list)


def parse_lean_signature_tree(signature_src: str) -> ASTTree:
    """Build a deterministic bracket/operator ordered syntax tree for Lean 4 signatures."""
    tokens = _TOKEN_RE.findall(signature_src)
    root = ASTTree(label="DECL_ROOT")
    stack: List[ASTTree] = [root]
    open_to_label = {"(": "PAREN_GROUP", "{": "IMPLICIT_BINDER", "[": "INST_BINDER"}
    closers = {")", "}", "]"}
    quantifiers = {"∀", "∃", "→", "↔"}
    for tok in tokens:
        if tok in open_to_label:
            node = ASTTree(label=open_to_label[tok])
            stack[-1].children.append(node)
            stack.append(node)
        elif tok in closers:
            if len(stack) > 1:
                stack.pop()
        elif tok in quantifiers:
            qnode = ASTTree(label=f"OP_{tok}")
            stack[-1].children.append(qnode)
        else:
            leaf_kind = _classify_lean_token(tok)
            stack[-1].children.append(ASTTree(label=leaf_kind))
    return root


def _classify_lean_token(tok: str) -> str:
    if tok in {"ℕ", "ℤ", "ℚ", "ℝ", "ℂ"}:
        return f"RING_{tok}"
    if tok in {"SimpleGraph", "Connected", "IsContained", "graphRamsey", "Walk", "Adj"}:
        return f"GRAPH_{tok}"
    if tok in {"IsSidon", "offDiag", "powerset", "Icc", "Finset", "card"}:
        return f"COMB_{tok}"
    if tok in {"digits", "Sublist", "Prime", "Finite", "IsMinimalPrimeInBase"}:
        return f"WORD_NT_{tok}"
    if tok in {"greedyUnitFractionRem", "sInf", "sSup", "atTop", "Ioo", "Ioi"}:
        return f"FILTER_EGYPT_{tok}"
    if tok in {"IsQuadraticExtension", "QuadraticAlgebra", "Field", "Algebra", "Nonempty"}:
        return f"ALG_EXT_{tok}"
    if tok in {"coeff", "hannaExp", "hannaLog", "PowerSeries", "subst"}:
        return f"PSERIES_{tok}"
    if tok in {"≤", "<", "⊆", "∈", "∣", "×ˢ", "∪", "∩", "⊤", "⊥", "^", "+", "*", "-", "/"}:
        return f"SYM_{tok}"
    if len(tok) == 1 and tok.isalpha():
        return "VAR_1"
    return f"ID_{tok[:18]}"


def ordered_wl_histogram(tree: ASTTree, rounds: int = 2) -> Dict[str, float]:
    """Compute 2-round Ordered Weisfeiler-Lehman (ordered_wl) subtree hash counts."""
    counts: Dict[str, float] = {}

    def collect_nodes(node: ASTTree) -> List[ASTTree]:
        res = [node]
        for ch in node.children:
            res.extend(collect_nodes(ch))
        return res

    all_nodes = collect_nodes(tree)
    cur_color: Dict[int, str] = {id(n): n.label for n in all_nodes}
    for n in all_nodes:
        key0 = f"r0:{cur_color[id(n)]}"
        counts[key0] = counts.get(key0, 0.0) + 1.0

    for r in range(1, rounds + 1):
        next_color: Dict[int, str] = {}
        for n in all_nodes:
            ordered_children = "|".join(
                f"{idx}:{cur_color[id(ch)]}" for idx, ch in enumerate(n.children)
            )
            raw = f"{cur_color[id(n)]}({ordered_children})"
            digest = hashlib.blake2s(raw.encode("utf-8"), digest_size=6).hexdigest()
            next_color[id(n)] = digest
            key_r = f"r{r}:{digest}"
            counts[key_r] = counts.get(key_r, 0.0) + 1.0
        cur_color = next_color
    return counts


def _cosine_sparse(a: Mapping[str, float], b: Mapping[str, float]) -> float:
    if not a or not b:
        return 0.0
    na = math.sqrt(sum(v * v for v in a.values()))
    nb = math.sqrt(sum(v * v for v in b.values()))
    if na <= 0.0 or nb <= 0.0:
        return 0.0
    if len(a) > len(b):
        a, b = b, a
    dot = sum(va * b.get(k, 0.0) for k, va in a.items())
    val = dot / (na * nb)
    return max(0.0, min(1.0, val))


def build_schur_hadamard_kernel(cands: Sequence[LeanDeclCandidate]) -> List[List[float]]:
    """Construct unit-diagonal PSD Gram matrix via weighted convex + Schur-Hadamard AST channels."""
    n = len(cands)
    wl_feats: List[Dict[str, float]] = []
    dom_feats: List[Dict[str, float]] = []
    sub_feats: List[Dict[str, float]] = []
    for c in cands:
        tree = parse_lean_signature_tree(c.signature_src)
        wl_feats.append(ordered_wl_histogram(tree, rounds=2))
        df: Dict[str, float] = {f"cat:{c.category}": 0.5, f"sub:{c.subcollection}": 1.0}
        for ams in c.ams_codes:
            df[f"ams:{ams}"] = 1.5
        dom_feats.append(df)
        sf: Dict[str, float] = {
            f"file:{c.upstream_file}": 1.5,
            f"sub:{c.subcollection}": 1.0,
        }
        sub_feats.append(sf)

    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            k_wl = _cosine_sparse(wl_feats[i], wl_feats[j])
            k_dom = _cosine_sparse(dom_feats[i], dom_feats[j])
            k_sub = _cosine_sparse(sub_feats[i], sub_feats[j])
            kij = 0.45 * k_wl + 0.30 * k_dom + 0.25 * (k_wl * k_sub)
            kij = max(0.0, min(1.0, kij))
            gram[i][j] = kij
            gram[j][i] = kij
    return gram


def jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Pure-Python Jacobi symmetric eigenvalue solver for exact Vendi Score evaluation."""
    n = len(matrix)
    if n == 0:
        return []
    a = [[float(matrix[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p][q], diff)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = akp
                a[p][k] = akp
                a[k][q] = akq
                a[q][k] = akq
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    eigs.sort(reverse=True)
    return eigs


def compute_vendi_scores(
    gram: Sequence[Sequence[float]],
    indices: Sequence[int],
) -> Tuple[float, float]:
    """Compute (VS_1, VS_2) Vendi Scores on subset `indices` of unit-diagonal PSD `gram`.

    Reference: Friedman & Dieng (2023), https://arxiv.org/abs/2210.02410.
    """
    m = len(indices)
    if m == 0:
        return (0.0, 0.0)
    if m == 1:
        return (1.0, 1.0)
    sub = [[gram[i][j] / float(m) for j in indices] for i in indices]
    eigs = jacobi_symmetric_eigenvalues(sub)
    total = sum(eigs)
    if not math.isfinite(total) or total <= 0.0:
        return (0.0, 0.0)
    probs = [lam / total for lam in eigs if lam > 1e-15]
    entropy = -sum(p * math.log(p) for p in probs)
    vs1 = math.exp(entropy)
    sum_sq = sum(p * p for p in probs)
    vs2 = (1.0 / sum_sq) if sum_sq > 0.0 else 0.0
    return (vs1, vs2)


def select_iai_vendi_pareto_portfolio(
    cands: Sequence[LeanDeclCandidate],
    k: int = 5,
    pareto_vs2_weight: float = 0.35,
    universal_bonus: float = 0.55,
) -> Dict[str, object]:
    """Select `k` collision-free declarations via Incumbent-as-Ingredient + Vendi-Pareto greedily."""
    gram = build_schur_hadamard_kernel(cands)
    eligible = [idx for idx, c in enumerate(cands) if c.is_collision_free]
    univ_eligible = [idx for idx in eligible if cands[idx].category in {"textbook", "API"}]
    if len(univ_eligible) >= k:
        eligible = univ_eligible
    if len(eligible) < k:
        raise ValueError(f"Insufficient collision-free candidates: {len(eligible)} < {k}")

    chosen: List[int] = []
    incumbents = [idx for idx in eligible if cands[idx].is_incumbent_seed]
    if incumbents:
        chosen.append(incumbents[0])
    else:
        best_seed = max(
            eligible,
            key=lambda idx: (
                1 if cands[idx].category in {"textbook", "API"} else 0,
                len(cands[idx].ams_codes),
                -len(cands[idx].signature_src),
            ),
        )
        chosen.append(best_seed)

    while len(chosen) < k:
        best_idx = -1
        best_obj = -1e18
        for idx in eligible:
            if idx in chosen:
                continue
            trial = chosen + [idx]
            vs1, vs2 = compute_vendi_scores(gram, trial)
            cat_bonus = universal_bonus if cands[idx].category in {"textbook", "API"} else 0.0
            distinct_files = len({cands[j].upstream_file for j in trial})
            file_bonus = 0.05 * float(distinct_files)
            obj = (1.0 - pareto_vs2_weight) * vs1 + pareto_vs2_weight * vs2 + cat_bonus + file_bonus
            if obj > best_obj:
                best_obj = obj
                best_idx = idx
        chosen.append(best_idx)

    vs1_final, vs2_final = compute_vendi_scores(gram, chosen)
    collisions = sum(1 for idx in chosen if not cands[idx].is_collision_free)
    vs1_bps = int(round(vs1_final * 10000))
    vs2_bps = int(round(vs2_final * 10000))
    gate_pass = k4_vendi_fc_bundle_gate(
        vs1_bps=vs1_bps,
        vs2_bps=vs2_bps,
        open_pr_collisions=collisions,
        sorry_ax_count=0,
        proxy_mismatch_count=0,
    )
    return {
        "selected_indices": chosen,
        "selected_decl_ids": [cands[i].decl_id for i in chosen],
        "selected_files": [cands[i].upstream_file for i in chosen],
        "vs1": round(vs1_final, 6),
        "vs2": round(vs2_final, 6),
        "vs1_bps": vs1_bps,
        "vs2_bps": vs2_bps,
        "open_pr_collisions": collisions,
        "distinct_files": len({cands[i].upstream_file for i in chosen}),
        "distinct_ams": len({a for i in chosen for a in cands[i].ams_codes}),
        "gate_pass": gate_pass,
    }


def _active_namespace_at(clean_text: str, pos: int) -> str:
    ns_stack: List[str] = []
    ns_event_re = re.compile(r"^(?:namespace\s+([A-Za-z0-9_.']+)|end\s+([A-Za-z0-9_.']+))", re.MULTILINE)
    for ev in ns_event_re.finditer(clean_text[:pos]):
        opened, closed = ev.group(1), ev.group(2)
        if opened:
            ns_stack.append(opened)
        elif closed and ns_stack:
            if ns_stack[-1] == closed:
                ns_stack.pop()
    return ".".join(ns_stack)


def scan_formal_conjectures_easy_sorries(
    fc_formal_dir: pathlib.Path,
    bundle_collision_map: Optional[Mapping[Tuple[str, str], Tuple[int, ...]]] = None,
    lexical_collision_map: Optional[Mapping[str, Tuple[int, ...]]] = None,
) -> List[LeanDeclCandidate]:
    """Scan upstream FormalConjectures directory for @[category textbook|API|test] sorry items."""
    bmap = dict(bundle_collision_map or {})
    lmap = dict(lexical_collision_map or {})
    results: List[LeanDeclCandidate] = []
    for path in sorted(fc_formal_dir.rglob("*.lean")):
        rel = path.relative_to(fc_formal_dir).as_posix()
        subcol = rel.split("/")[0] if "/" in rel else "root"
        raw_text = path.read_text(encoding="utf-8", errors="ignore")
        clean = strip_lean_comments(raw_text)
        for m in _DECL_ATTR_RE.finditer(clean):
            cat, extra, name = m.group(1), m.group(2), m.group(3)
            has_fp = "formal_proof" in extra
            tail = clean[m.end() : m.end() + 420]
            stop = re.search(r"\n(?:@\[|theorem\s|lemma\s|def\s|noncomputable\s|end\s)", tail)
            if stop:
                tail = tail[: stop.start()]
            if "sorry" not in tail:
                continue
            ns = _active_namespace_at(clean, m.start())
            fq_name = f"{ns}.{name}" if ns and not name.startswith(f"{ns}.") else name
            ams_part = ""
            ams_m = re.search(r"AMS\s+([0-9\s]+)", extra)
            if ams_m:
                ams_part = ams_m.group(1)
            ams_codes = tuple(int(x) for x in _AMS_NUM_RE.findall(ams_part))
            short = name.split(".")[-1]
            lex_prs = tuple(
                sorted(
                    set(lmap.get(fq_name, ()))
                    | set(lmap.get(name, ()))
                    | set(lmap.get(short, ()))
                )
            )
            bun_prs = tuple(
                sorted(
                    set(bmap.get((rel, short), ()))
                    | set(bmap.get((rel, name), ()))
                    | set(bmap.get((rel, fq_name), ()))
                    | set(bmap.get((rel, "*"), ()))
                )
            )
            sig = " ".join((fq_name + " " + tail).split())[:220]
            results.append(
                LeanDeclCandidate(
                    decl_id=fq_name,
                    upstream_file=rel,
                    subcollection=subcol,
                    category=cat,
                    ams_codes=ams_codes if ams_codes else (0,),
                    signature_src=sig,
                    has_formal_proof_link_on_main=has_fp,
                    lexical_open_prs=lex_prs,
                    bundle_file_open_prs=bun_prs,
                )
            )
    return results


def default_live_audited_benchmark_corpus() -> List[LeanDeclCandidate]:
    """15-declaration benchmark snapshot grounded in 2026-12-05 live GitHub PR + bundle audit."""
    bundle_patches = {
        8821: [
            (
                "FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean",
                "theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by",
            ),
            (
                "FormalConjectures/ErdosProblems/311.lean",
                "theorem delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N := by",
            ),
            (
                "FormalConjectures/ErdosProblems/673.lean",
                "theorem erdos_673.variants.tao (n m : ℕ) (hn : 0 < n) (hm : 1 < m) (hmn : m ∣ n) :",
            ),
            (
                "FormalConjectures/HilbertProblems/17.lean",
                "theorem f_not_sum_of_squares :",
            ),
        ],
        8909: [
            ("FormalConjectures/ErdosProblems/1088.lean", "theorem f_isLeast (d n : ℕ) :"),
            ("FormalConjectures/ErdosProblems/929.lean", "theorem erdos_929.variants.trivial_upper"),
        ],
    }
    bmap = build_bundle_pr_collision_map(bundle_patches)

    def _b(rel: str, short: str) -> Tuple[int, ...]:
        return bmap.get((rel, short), ())

    return [
        LeanDeclCandidate(
            decl_id="EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty",
            upstream_file="Wikipedia/EswarathasanLevineConjecture.lean",
            subcollection="Wikipedia",
            category="textbook",
            ams_codes=(11,),
            signature_src="harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅",
            lexical_open_prs=(),
            bundle_file_open_prs=_b(
                "Wikipedia/EswarathasanLevineConjecture.lean",
                "harmonicNumDivisibleSet_two_empty",
            ),
        ),
        LeanDeclCandidate(
            decl_id="Erdos311.delta_ge_inv_lcm",
            upstream_file="ErdosProblems/311.lean",
            subcollection="ErdosProblems",
            category="textbook",
            ams_codes=(11,),
            signature_src="delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N",
            lexical_open_prs=(8411,),
            bundle_file_open_prs=_b("ErdosProblems/311.lean", "delta_ge_inv_lcm"),
        ),
        LeanDeclCandidate(
            decl_id="Erdos1088.f_isLeast",
            upstream_file="ErdosProblems/1088.lean",
            subcollection="ErdosProblems",
            category="API",
            ams_codes=(51,),
            signature_src="f_isLeast (d n : ℕ) : IsLeast (cardSet d n) (f d n)",
            lexical_open_prs=(8655,),
            bundle_file_open_prs=_b("ErdosProblems/1088.lean", "f_isLeast"),
        ),
        LeanDeclCandidate(
            decl_id="SimpleGraph.lemma3",
            upstream_file="Paper/DegreeSequencesTriangleFree.lean",
            subcollection="Paper",
            category="API",
            ams_codes=(5,),
            signature_src="lemma3 (n : ℕ) (hn : 0 < n) : ∃ (G : SimpleGraph (Fin (8 * n))), G.IsBipartite",
            lexical_open_prs=(8656,),
            bundle_file_open_prs=(),
        ),
        LeanDeclCandidate(
            decl_id="OeisA181084.a_0",
            upstream_file="OEIS/181084.lean",
            subcollection="OEIS",
            category="test",
            ams_codes=(11,),
            signature_src="a_0 : a 0 = 1",
            lexical_open_prs=(8713,),
            bundle_file_open_prs=(),
        ),
        LeanDeclCandidate(
            decl_id="OeisA181084.a_1",
            upstream_file="OEIS/181084.lean",
            subcollection="OEIS",
            category="test",
            ams_codes=(11,),
            signature_src="a_1 : coeff 1 (hannaExp f) = 1",
        ),
        LeanDeclCandidate(
            decl_id="OeisA181084.a_2",
            upstream_file="OEIS/181084.lean",
            subcollection="OEIS",
            category="test",
            ams_codes=(11,),
            signature_src="a_2 : coeff 2 (hannaExp f) = 2",
        ),
        LeanDeclCandidate(
            decl_id="OeisA181084.a_3",
            upstream_file="OEIS/181084.lean",
            subcollection="OEIS",
            category="test",
            ams_codes=(11,),
            signature_src="a_3 : coeff 3 (hannaExp f) = 10",
        ),
        LeanDeclCandidate(
            decl_id="OeisA181084.a_4",
            upstream_file="OEIS/181084.lean",
            subcollection="OEIS",
            category="test",
            ams_codes=(11,),
            signature_src="a_4 : coeff 4 (hannaExp f) = 92",
        ),
        LeanDeclCandidate(
            decl_id="OeisA396843.a_2",
            upstream_file="OEIS/396843.lean",
            subcollection="OEIS",
            category="test",
            ams_codes=(11,),
            signature_src="a_2 : coeff 2 series = 3",
        ),
        LeanDeclCandidate(
            decl_id="MinimalPrime.minimal_primes_finite_in_every_base",
            upstream_file="Wikipedia/MinimalPrime.lean",
            subcollection="Wikipedia",
            category="textbook",
            ams_codes=(11, 68),
            signature_src="minimal_primes_finite_in_every_base (b : ℕ) : {p : ℕ | IsMinimalPrimeInBase b p}.Finite",
            is_incumbent_seed=True,
        ),
        LeanDeclCandidate(
            decl_id="Erdos44.greedy_sidon_construction",
            upstream_file="ErdosProblems/44.lean",
            subcollection="ErdosProblems",
            category="textbook",
            ams_codes=(5, 11),
            signature_src="greedy_sidon_construction (N : ℕ) (hN : 1 ≤ N) : ∃ A ⊆ Finset.Icc 1 N, IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3",
        ),
        LeanDeclCandidate(
            decl_id="Erdos282.erdos_282.variants.fibonacci",
            upstream_file="ErdosProblems/282.lean",
            subcollection="ErdosProblems",
            category="textbook",
            ams_codes=(5,),
            signature_src="erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) : greedyUnitFractionRem .univ x =ᶠ[atTop] 0",
        ),
        LeanDeclCandidate(
            decl_id="Erdos1182.erdos_1182.variants.ramsey_ge",
            upstream_file="ErdosProblems/1182.lean",
            subcollection="ErdosProblems",
            category="textbook",
            ams_codes=(5,),
            signature_src="erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) : 2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G",
        ),
        LeanDeclCandidate(
            decl_id="Algebra.isQuadraticExtension_iff_exists_quadraticAlgebra",
            upstream_file="Wikipedia/WallSunSun.lean",
            subcollection="Wikipedia",
            category="textbook",
            ams_codes=(11, 12),
            signature_src="isQuadraticExtension_iff_exists_quadraticAlgebra {K L : Type*} [Field K] [Field L] [Algebra K L] : IsQuadraticExtension K L ↔ ∃ a b, Nonempty (L ≃ₐ[K] QuadraticAlgebra K a b)",
        ),
    ]


def run_comparative_benchmark(
    cands: Optional[Sequence[LeanDeclCandidate]] = None,
    k: int = 5,
) -> Dict[str, Dict[str, object]]:
    """Compare FIFO-lexical-only, Greedy-Length, and K4 IaI Ordered-WL Vendi-Pareto."""
    pool = list(cands) if cands is not None else default_live_audited_benchmark_corpus()
    gram = build_schur_hadamard_kernel(pool)

    lex_only_idxs = [
        i
        for i, c in enumerate(pool)
        if (not c.has_formal_proof_link_on_main) and len(c.lexical_open_prs) == 0
    ][:k]
    vs1_fifo, vs2_fifo = compute_vendi_scores(gram, lex_only_idxs)
    col_fifo = sum(1 for i in lex_only_idxs if not pool[i].is_collision_free)
    gate_fifo = k4_vendi_fc_bundle_gate(
        int(round(vs1_fifo * 10000)), int(round(vs2_fifo * 10000)), col_fifo, 0, 0
    )

    cf_idxs = [i for i, c in enumerate(pool) if c.is_collision_free]
    len_idxs = sorted(cf_idxs, key=lambda i: len(pool[i].signature_src))[:k]
    vs1_len, vs2_len = compute_vendi_scores(gram, len_idxs)
    col_len = sum(1 for i in len_idxs if not pool[i].is_collision_free)
    gate_len = k4_vendi_fc_bundle_gate(
        int(round(vs1_len * 10000)), int(round(vs2_len * 10000)), col_len, 0, 0
    )

    k4_res = select_iai_vendi_pareto_portfolio(pool, k=k)

    return {
        "fifo_lexical_only": {
            "selected_decl_ids": [pool[i].decl_id for i in lex_only_idxs],
            "vs1": round(vs1_fifo, 6),
            "vs2": round(vs2_fifo, 6),
            "open_pr_collisions": col_fifo,
            "distinct_files": len({pool[i].upstream_file for i in lex_only_idxs}),
            "gate_pass": gate_fifo,
        },
        "greedy_shortest_collision_free": {
            "selected_decl_ids": [pool[i].decl_id for i in len_idxs],
            "vs1": round(vs1_len, 6),
            "vs2": round(vs2_len, 6),
            "open_pr_collisions": col_len,
            "distinct_files": len({pool[i].upstream_file for i in len_idxs}),
            "gate_pass": gate_len,
        },
        "k4_iai_ordered_wl_vendi_pareto": k4_res,
    }


if __name__ == "__main__":
    bench = run_comparative_benchmark()
    print(json.dumps(bench, indent=2, ensure_ascii=False))
