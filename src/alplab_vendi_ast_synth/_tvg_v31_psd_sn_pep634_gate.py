# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate TVG v3.1: Fail-Closed PSD, True Rousseeuw-Croux Sn, PEP 634/572 AST & Leverage-Dissent Gate.

KONU-4-ONCU-ARGE-VITRIN showcase module closing 4 live structural defects discovered on
vitrin/proofgate_triadic_iai_vendi_gap_gate.py (v3.0.0) plus v6.2.2 rc_sn_z2 split-conformal
and LOCO-CV C_strong policy support (IS-AGUGILO-C589AF), integrating verified primary sources:
1. Vendi Anomaly Scores (VAS) (Pasarkar & Dieng, NeurIPS 2026, https://arxiv.org/abs/2611.12871v1)
2. Gap Detection: Demand x Defensibility (Yu et al., Oct 2026, https://arxiv.org/abs/2610.20162v2)
3. Scalable Data Diversification via Leverage Score Sampling (Ma et al., Sep 2026, https://arxiv.org/abs/2609.32484v1)
4. Triadic Stress Index diag(A^3) (Acedo, Aug 2026, https://arxiv.org/abs/2608.10788v1)
5. Ensemble Dissent Contribution (Vega-Barbas et al., Sep 2026, https://arxiv.org/abs/2608.00285v2)
6. Rousseeuw & Croux (1993) Sn = 1.1926 * lomed_i himed_j |x_i - x_j| (https://doi.org/10.1080/01621459.1993.10476408)
7. Conformal Prediction (Angelopoulos & Bates, 2022/2023, https://arxiv.org/abs/2107.07511v6)
"""

from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import json
import math
import pathlib
import urllib.parse
from collections import Counter
from dataclasses import dataclass, field
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

TVG_V31_VERSION = "3.1.2"
SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
TOOL_INFORMATION_URI = "https://github.com/alpalbayrak91-boop/proofgate"
ROUSSEEUW_CROUX_SN_CONST = 1.1926
SUPPORTED_SCORING_MODES: Tuple[str, ...] = ("hybrid", "c_strong_conformal_gt", "c_strong_geq")
SUPPORTED_RC_BASELINES: Tuple[str, ...] = ("auto", "rc_sn", "rc_local", "rc_sn_z2")

_FORBIDDEN_CTRL_CODEPOINTS: FrozenSet[int] = frozenset(
    list(range(0x00, 0x20)) + [0x7F, 0x200E, 0x200F] + list(range(0x202A, 0x202F)) + list(range(0x2066, 0x206A))
)
_SKIP_MARKER_NODES = (
    ast.expr_context,
    ast.operator,
    ast.boolop,
    ast.cmpop,
    ast.unaryop,
)


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes in any code, JSON, or SARIF artifact."""
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def _require_strict_number(val: Any, label: str) -> float:
    """Reject boolean values disguised as int before converting to finite float."""
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{label} must be a finite numeric value, got {val!r}")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"{label} must be finite, got {val!r}")
    return fv


def _clean_tiny_neg(val: float) -> float:
    if val < 0.0 and abs(val) < 1e-15:
        return 0.0
    return val


@dataclass(frozen=True)
class CandidateSpec:
    name: str
    source: str
    demand: float
    role_tag: str = "candidate"


@dataclass(frozen=True)
class CandidateAttributionV31:
    name: str
    role_tag: str
    demand: float
    degree: float
    k2_diag: float
    k3_diag: float
    triadic_excess: float
    triadic_clustering: float
    vas_2: float
    leverage_score: float
    dissent_contribution: float
    defensibility: float
    gap_score: float
    classification: str
    residual_triadic_excess: float = 0.0
    residual_clustering: float = 0.0
    effective_spokes: float = 0.0
    max_peer_similarity: float = 0.0
    sybil_anomaly_score: float = 0.0
    local_baseline: float = 0.0
    local_sn_scale: float = 0.0
    open_wedge_ratio: float = 0.0
    strong_spoke_clustering: float = 0.0


@dataclass(frozen=True)
class PoolAuditReportV31:
    n: int
    vs_1: float
    vs_2: float
    min_eigenvalue: float
    prob_sum_check: float
    mean_triadic_excess: float
    max_triadic_excess: float
    sybil_flagged: Tuple[str, ...]
    iai_bridges: Tuple[str, ...]
    attributions: Tuple[CandidateAttributionV31, ...]
    baseline_floor: float = 0.0
    orthogonal_novel: Tuple[str, ...] = ()
    rc_z_mult: float = 1.0
    sybil_clustering_threshold: float = 0.40
    scoring_mode: str = "hybrid"


@dataclass
class _ScopeFrame:
    bindings: Dict[str, str] = field(default_factory=dict)
    is_comp: bool = False


_EIG_MEMO_CACHE: Dict[Tuple[int, int, float, str], Tuple[float, ...]] = {}


def _jacobi_eigenvalues_symmetric(
    mat: Sequence[Sequence[float]], max_sweeps: int = 60, tol: float = 1e-13
) -> List[float]:
    """Full-sweep cyclic symmetric Jacobi eigensolver (<1e-12 error on N=120+) with SHA-256 memo."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    A = [list(map(float, row)) for row in mat]
    memo_key: Optional[Tuple[int, int, float, str]] = None
    if n >= 16:
        h = hashlib.sha256()
        for row in A:
            h.update(",".join(f"{v:.12g}" for v in row).encode("ascii"))
            h.update(b";")
        memo_key = (n, max_sweeps, tol, h.hexdigest())
        cached = _EIG_MEMO_CACHE.get(memo_key)
        if cached is not None:
            return list(cached)
    for _ in range(max_sweeps):
        off_sq = 0.0
        for i in range(n):
            row_i = A[i]
            for j in range(i + 1, n):
                off_sq += row_i[j] * row_i[j]
        if math.sqrt(2.0 * off_sq) < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < 1e-13:
                    continue
                app = A[p][p]
                aqq = A[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (
                    1.0 / (tau + math.sqrt(1.0 + tau * tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] = app - t * apq
                A[q][q] = aqq + t * apq
                A[p][q] = A[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = A[k][p]
                        akq = A[k][q]
                        val_kp = c * akp - s * akq
                        val_kq = s * akp + c * akq
                        A[k][p] = A[p][k] = val_kp
                        A[k][q] = A[q][k] = val_kq
    out_eigs = [A[i][i] for i in range(n)]
    if memo_key is not None:
        if len(_EIG_MEMO_CACHE) >= 16:
            _EIG_MEMO_CACHE.clear()
        _EIG_MEMO_CACHE[memo_key] = tuple(out_eigs)
    return out_eigs


def validate_similarity_matrix_and_demands(
    K: Sequence[Sequence[float]],
    names: Sequence[str],
    demands: Sequence[float],
    tol: float = 1e-7,
    require_psd: bool = True,
    psd_tol: float = 1e-7,
    precomputed_eigs: Optional[Sequence[float]] = None,
) -> Tuple[int, List[float]]:
    """Fail-closed validation of symmetry, unit diagonal, non-boolean finiteness, bounds, and PSD."""
    n = len(K)
    if len(names) != n or len(demands) != n:
        raise ValueError(f"Dimension mismatch: len(K)={n}, len(names)={len(names)}, len(demands)={len(demands)}")
    for i in range(n):
        if not isinstance(names[i], str) or not names[i].strip():
            raise ValueError(f"Invalid candidate name at index {i}: {names[i]!r}")
        if names[i].encode("utf-8").count(36) != 0:
            raise ValueError(f"Candidate name at index {i} contains forbidden ASCII-36 byte; write USD only")
        row = K[i]
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise ValueError(f"Non-square similarity matrix at row {i}: expected {n}, got {len(row) if isinstance(row, (list, tuple)) else type(row).__name__}")
        _require_strict_number(demands[i], f"demands[{i}] ({names[i]})")
        diag_val = _require_strict_number(row[i], f"K[{i}][{i}]")
        if abs(diag_val - 1.0) > tol:
            raise ValueError(f"Invalid unit diagonal K[{i}][{i}]={row[i]!r}; expected 1.0 within {tol}")
        for j in range(i + 1, n):
            vij = _require_strict_number(row[j], f"K[{i}][{j}]")
            vji = _require_strict_number(K[j][i], f"K[{j}][{i}]")
            if abs(vij - vji) > tol:
                raise ValueError(f"Asymmetric similarity matrix at ({i}, {j}): {vij} != {vji}")
            if vij < -1.0 - tol or vij > 1.0 + tol:
                raise ValueError(f"Out-of-bounds similarity K[{i}][{j}]={vij}; expected [-1.0, 1.0]")
    if n == 0:
        return 0, []
    eigs = list(precomputed_eigs) if precomputed_eigs is not None else _jacobi_eigenvalues_symmetric(K)
    if require_psd:
        min_ev = min(eigs)
        if min_ev < -psd_tol:
            raise ValueError(
                f"Non-PSD similarity matrix rejected (TVG-V31-D1): min_eigenvalue={min_ev:.6f} < -{psd_tol}"
            )
    return n, eigs


def _strip_dead_literals_and_docstrings(tree: ast.AST) -> ast.AST:
    cleaned = copy.deepcopy(tree)

    class _BodyCleaner(ast.NodeTransformer):
        def _clean_stmt_list(self, stmts: List[ast.stmt]) -> List[ast.stmt]:
            kept: List[ast.stmt] = []
            for st in stmts:
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant):
                    continue
                if isinstance(st, ast.Pass):
                    continue
                kept.append(self.visit(st))
            return kept if kept else [ast.Pass()]

        def visit_Module(self, node: ast.Module) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            return node

        def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            return node

        def visit_AsyncFunctionDef(self, node: ast.AsyncFunctionDef) -> ast.AST:
            node.body = self._clean_stmt_list(node.body)
            node.decorator_list = [self.visit(d) for d in node.decorator_list]
            return node

        def visit_If(self, node: ast.If) -> ast.AST:
            node.test = self.visit(node.test)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_For(self, node: ast.For) -> ast.AST:
            node.target = self.visit(node.target)
            node.iter = self.visit(node.iter)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_While(self, node: ast.While) -> ast.AST:
            node.test = self.visit(node.test)
            node.body = self._clean_stmt_list(node.body)
            if node.orelse:
                node.orelse = self._clean_stmt_list(node.orelse)
            return node

        def visit_Match(self, node: ast.Match) -> ast.AST:
            node.subject = self.visit(node.subject)
            for c in node.cases:
                if c.guard is not None:
                    c.guard = self.visit(c.guard)
                c.body = self._clean_stmt_list(c.body)
            return node

    return _BodyCleaner().visit(cleaned)


def _extract_target_names(target: ast.AST) -> List[str]:
    found: List[str] = []

    def _walk_t(nd: ast.AST) -> None:
        if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store):
            found.append(nd.id)
        elif isinstance(nd, (ast.Tuple, ast.List, ast.Starred)):
            for ch in ast.iter_child_nodes(nd):
                _walk_t(ch)

    _walk_t(target)
    return found


def _extract_pattern_names(pattern: ast.pattern) -> List[str]:
    """Extract PEP 634 pattern-bound variable names in deterministic left-to-right order (closes TVG-V31-D3)."""
    found: List[str] = []

    def _walk_p(pat: ast.AST) -> None:
        if isinstance(pat, ast.MatchAs):
            if pat.pattern is not None:
                _walk_p(pat.pattern)
            if pat.name:
                found.append(pat.name)
        elif isinstance(pat, ast.MatchStar):
            if pat.name:
                found.append(pat.name)
        elif isinstance(pat, ast.MatchMapping):
            for p in pat.patterns:
                _walk_p(p)
            if pat.rest:
                found.append(pat.rest)
        elif isinstance(pat, ast.MatchSequence):
            for p in pat.patterns:
                _walk_p(p)
        elif isinstance(pat, ast.MatchClass):
            for p in pat.patterns:
                _walk_p(p)
            for p in pat.kwd_patterns:
                _walk_p(p)
        elif isinstance(pat, ast.MatchOr):
            if pat.patterns:
                _walk_p(pat.patterns[0])

    _walk_p(pattern)
    return found


def _canonicalize_ast_tokens(source: str) -> Counter[str]:
    """Lexical-scope stack De Bruijn AST canonicalizer with PEP 634 Match & PEP 572 Walrus-Comp support."""
    raw_tree = ast.parse(source)
    tree = _strip_dead_literals_and_docstrings(raw_tree)
    scope_stack: List[_ScopeFrame] = [_ScopeFrame(bindings={}, is_comp=False)]

    def bind_in_scope(name: str, force_shadow: bool = False, skip_comp: bool = False) -> str:
        target_idx = len(scope_stack) - 1
        if skip_comp:
            while target_idx > 0 and scope_stack[target_idx].is_comp:
                target_idx -= 1
        cur_frame = scope_stack[target_idx]
        if name in cur_frame.bindings:
            return cur_frame.bindings[name]
        if not force_shadow:
            for frame in reversed(scope_stack[:target_idx]):
                if name in frame.bindings:
                    return frame.bindings[name]
        slot_id = f"s{target_idx}_v{len(cur_frame.bindings)}"
        cur_frame.bindings[name] = slot_id
        return slot_id

    def resolve_name(name: str) -> Optional[str]:
        for frame in reversed(scope_stack):
            if name in frame.bindings:
                return frame.bindings[name]
        return None

    def bind_arguments_fresh(args_node: ast.arguments) -> None:
        for a in getattr(args_node, "posonlyargs", ()):
            bind_in_scope(a.arg, force_shadow=True)
        for a in args_node.args:
            bind_in_scope(a.arg, force_shadow=True)
        if args_node.vararg is not None:
            bind_in_scope(args_node.vararg.arg, force_shadow=True)
        for a in args_node.kwonlyargs:
            bind_in_scope(a.arg, force_shadow=True)
        if args_node.kwarg is not None:
            bind_in_scope(args_node.kwarg.arg, force_shadow=True)

    def node_label(node: ast.AST) -> str:
        cls = type(node).__name__
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            total_argc = (
                len(getattr(node.args, "posonlyargs", ()))
                + len(node.args.args)
                + len(node.args.kwonlyargs)
                + (1 if node.args.vararg else 0)
                + (1 if node.args.kwarg else 0)
            )
            prefix = "AsyncFn" if isinstance(node, ast.AsyncFunctionDef) else "Fn"
            return f"{prefix}(argc={total_argc})"
        if isinstance(node, ast.Lambda):
            total_argc = (
                len(getattr(node.args, "posonlyargs", ()))
                + len(node.args.args)
                + len(node.args.kwonlyargs)
                + (1 if node.args.vararg else 0)
                + (1 if node.args.kwarg else 0)
            )
            return f"Lambda(argc={total_argc})"
        if isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Store):
                return f"VarStore({bind_in_scope(node.id)})"
            resolved = resolve_name(node.id)
            if resolved is not None:
                return f"VarLoad({resolved})"
            return f"Global({node.id})"
        if isinstance(node, ast.MatchAs):
            if node.name:
                slot = bind_in_scope(node.name)
                return f"MatchAs({slot})"
            return "MatchAs(_)"
        if isinstance(node, ast.MatchStar):
            if node.name:
                slot = bind_in_scope(node.name)
                return f"MatchStar({slot})"
            return "MatchStar(_)"
        if isinstance(node, ast.MatchMapping):
            if node.rest:
                slot = bind_in_scope(node.rest)
                return f"MatchMapping(rest={slot})"
            return "MatchMapping"
        if isinstance(node, ast.Attribute):
            return f"Attr({node.attr})"
        if isinstance(node, ast.AugAssign):
            return f"AugAssign({type(node.op).__name__})"
        if isinstance(node, ast.AnnAssign):
            return "AnnAssign"
        if isinstance(node, ast.NamedExpr):
            return "NamedExpr"
        if isinstance(node, ast.keyword):
            return f"KwArg({node.arg or '**'})"
        if isinstance(node, ast.Constant):
            return f"Const({type(node.value).__name__})"
        if isinstance(node, ast.BinOp):
            return f"BinOp({type(node.op).__name__})"
        if isinstance(node, ast.UnaryOp):
            return f"UnaryOp({type(node.op).__name__})"
        if isinstance(node, ast.Compare):
            ops = ",".join(type(o).__name__ for o in node.ops)
            return f"Cmp({ops})"
        if isinstance(node, ast.BoolOp):
            return f"BoolOp({type(node.op).__name__})"
        return cls

    bag: Counter[str] = Counter()

    def _collect_scoped_dfs(node: ast.AST) -> None:
        if isinstance(node, _SKIP_MARKER_NODES):
            return
        if isinstance(node, (ast.Module, ast.arguments, ast.arg)):
            for ch in ast.iter_child_nodes(node):
                _collect_scoped_dfs(ch)
            return

        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            for dec in node.decorator_list:
                _collect_scoped_dfs(dec)
            for dflt in node.args.defaults:
                _collect_scoped_dfs(dflt)
            for kdflt in node.args.kw_defaults:
                if kdflt is not None:
                    _collect_scoped_dfs(kdflt)
            scope_stack.append(_ScopeFrame(bindings={}, is_comp=False))
            try:
                bind_arguments_fresh(node.args)
                parent_lbl = node_label(node)
                bag[f"N:{parent_lbl}"] += 1
                sem_children = [
                    c for c in node.body if not isinstance(c, (*_SKIP_MARKER_NODES, ast.arguments, ast.arg))
                ]
                if sem_children:
                    sig = "|".join(node_label(c) for c in sem_children[:6])
                    bag[f"E:{parent_lbl}->{sig}"] += 1
                    for ch in sem_children:
                        _collect_scoped_dfs(ch)
            finally:
                scope_stack.pop()
            return

        if isinstance(node, ast.Lambda):
            for dflt in node.args.defaults:
                _collect_scoped_dfs(dflt)
            for kdflt in node.args.kw_defaults:
                if kdflt is not None:
                    _collect_scoped_dfs(kdflt)
            scope_stack.append(_ScopeFrame(bindings={}, is_comp=False))
            try:
                bind_arguments_fresh(node.args)
                parent_lbl = node_label(node)
                bag[f"N:{parent_lbl}"] += 1
                bag[f"E:{parent_lbl}->{node_label(node.body)}"] += 1
                _collect_scoped_dfs(node.body)
            finally:
                scope_stack.pop()
            return

        if isinstance(node, (ast.ListComp, ast.SetComp, ast.GeneratorExp, ast.DictComp)):
            scope_stack.append(_ScopeFrame(bindings={}, is_comp=True))
            try:
                for gen in node.generators:
                    _collect_scoped_dfs(gen.iter)
                    for t_nm in _extract_target_names(gen.target):
                        bind_in_scope(t_nm, force_shadow=True, skip_comp=False)
                    _collect_scoped_dfs(gen.target)
                    for if_clause in gen.ifs:
                        _collect_scoped_dfs(if_clause)
                parent_lbl = node_label(node)
                bag[f"N:{parent_lbl}"] += 1
                if isinstance(node, ast.DictComp):
                    sig = f"{node_label(node.key)}|{node_label(node.value)}"
                    bag[f"E:{parent_lbl}->{sig}"] += 1
                    _collect_scoped_dfs(node.key)
                    _collect_scoped_dfs(node.value)
                else:
                    bag[f"E:{parent_lbl}->{node_label(node.elt)}"] += 1
                    _collect_scoped_dfs(node.elt)
            finally:
                scope_stack.pop()
            return

        if isinstance(node, ast.NamedExpr):
            for t_nm in _extract_target_names(node.target):
                bind_in_scope(t_nm, force_shadow=False, skip_comp=True)
            parent_lbl = node_label(node)
            bag[f"N:{parent_lbl}"] += 1
            tgt_lbl = f"VarStore({bind_in_scope(node.target.id, force_shadow=False, skip_comp=True)})"
            val_lbl = node_label(node.value)
            bag[f"E:{parent_lbl}->{tgt_lbl}|{val_lbl}"] += 1
            bag[f"N:{tgt_lbl}"] += 1
            _collect_scoped_dfs(node.value)
            return

        if isinstance(node, ast.Match):
            parent_lbl = node_label(node)
            bag[f"N:{parent_lbl}"] += 1
            _collect_scoped_dfs(node.subject)
            for c in node.cases:
                for p_nm in _extract_pattern_names(c.pattern):
                    bind_in_scope(p_nm, force_shadow=False, skip_comp=False)
                _collect_scoped_dfs(c.pattern)
                if c.guard is not None:
                    _collect_scoped_dfs(c.guard)
                for st in c.body:
                    _collect_scoped_dfs(st)
            return

        if isinstance(node, ast.ExceptHandler):
            if node.type is not None:
                _collect_scoped_dfs(node.type)
            if node.name:
                bind_in_scope(node.name)
            parent_lbl = node_label(node)
            bag[f"N:{parent_lbl}"] += 1
            for st in node.body:
                _collect_scoped_dfs(st)
            return

        if isinstance(node, ast.Assign):
            for tgt in node.targets:
                for t_nm in _extract_target_names(tgt):
                    bind_in_scope(t_nm)
        elif isinstance(node, ast.AnnAssign) and node.target is not None:
            for t_nm in _extract_target_names(node.target):
                bind_in_scope(t_nm)
        elif isinstance(node, ast.AugAssign):
            for t_nm in _extract_target_names(node.target):
                bind_in_scope(t_nm)
        elif isinstance(node, (ast.For, ast.AsyncFor)):
            for t_nm in _extract_target_names(node.target):
                bind_in_scope(t_nm)
        elif isinstance(node, (ast.With, ast.AsyncWith)):
            for item in node.items:
                if item.optional_vars is not None:
                    for t_nm in _extract_target_names(item.optional_vars):
                        bind_in_scope(t_nm)

        parent_lbl = node_label(node)
        bag[f"N:{parent_lbl}"] += 1
        sem_children = [
            c for c in ast.iter_child_nodes(node)
            if not isinstance(c, (*_SKIP_MARKER_NODES, ast.arguments, ast.arg))
        ]
        if sem_children:
            sig = "|".join(node_label(c) for c in sem_children[:6])
            bag[f"E:{parent_lbl}->{sig}"] += 1
            for ch in sem_children:
                _collect_scoped_dfs(ch)

    _collect_scoped_dfs(tree)
    return bag


def ruzicka_similarity(a: Counter[str], b: Counter[str]) -> float:
    if not a and not b:
        return 1.0
    keys = set(a.keys()) | set(b.keys())
    num = sum(min(a.get(k, 0), b.get(k, 0)) for k in keys)
    den = sum(max(a.get(k, 0), b.get(k, 0)) for k in keys)
    return 1.0 if den == 0 else num / den


def build_ast_gram_matrix(sources: Sequence[str]) -> List[List[float]]:
    bags = [_canonicalize_ast_tokens(src) for src in sources]
    n = len(bags)
    K = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            sim = ruzicka_similarity(bags[i], bags[j])
            K[i][j] = sim
            K[j][i] = sim
    return K


def _lomed_sorted(vals: Sequence[float]) -> float:
    """Exact lower median vals[(m - 1) // 2]."""
    m = len(vals)
    return 0.0 if m == 0 else float(vals[(m - 1) // 2])


def _himed_sorted(vals: Sequence[float]) -> float:
    """Exact upper (high) median vals[m // 2] per Rousseeuw & Croux (1993)."""
    m = len(vals)
    return 0.0 if m == 0 else float(vals[m // 2])


def true_rousseeuw_croux_sn(vals: Sequence[float]) -> float:
    """Exact Rousseeuw-Croux Sn = 1.1926 * lomed_a(himed_b |x_a - x_b|) (closes TVG-V31-D2)."""
    m = len(vals)
    if m < 2:
        return 0.0
    xs = [float(v) for v in vals]
    inner_meds: List[float] = []
    for a in range(m):
        xa = xs[a]
        diffs = sorted(abs(xa - xs[b]) for b in range(m))
        inner_meds.append(_himed_sorted(diffs))
    inner_meds.sort()
    return ROUSSEEUW_CROUX_SN_CONST * _lomed_sorted(inner_meds)


def rousseeuw_croux_local_baselines(
    K: Sequence[Sequence[float]],
    z_mult: float = 1.0,
) -> Tuple[List[float], List[float], List[float], float]:
    """Per-node 50%-breakdown local median mu_i + exact Rousseeuw-Croux Sn scale s_i."""
    zm = _require_strict_number(z_mult, "z_mult")
    if zm < 0.0:
        raise ValueError(f"z_mult must be non-negative, got {z_mult!r}")
    n = len(K)
    if n < 4:
        return [0.0] * n, [0.0] * n, [0.0] * n, 0.0
    mus: List[float] = []
    scales: List[float] = []
    for i in range(n):
        peers = sorted(max(0.0, float(K[i][j])) for j in range(n) if j != i)
        mu_i = _lomed_sorted(peers)
        sn_i = true_rousseeuw_croux_sn(peers)
        mus.append(max(0.0, min(0.95, mu_i)))
        scales.append(max(0.0, sn_i))
    pool_summary = _lomed_sorted(sorted(mus))
    eff_floors = [max(0.0, min(0.88, mus[i] + zm * scales[i])) for i in range(n)]
    return mus, scales, eff_floors, pool_summary


def vendi_vs1_from_eigs(eigs: Sequence[float], trace: float) -> Tuple[float, float]:
    """Exact order-1 Vendi Score VS_1 and probability-sum sanity check from verified PSD eigenvalues."""
    if not eigs or trace <= 0.0:
        return 0.0, 0.0
    entropy = 0.0
    p_sum = 0.0
    for ev in eigs:
        p = max(0.0, float(ev)) / trace
        p_sum += p
        if p > 1e-15:
            entropy -= p * math.log(p)
    return math.exp(entropy), p_sum


def vendi_vs2(K: Sequence[Sequence[float]]) -> float:
    n = len(K)
    if n == 0:
        return 0.0
    trace = sum(float(K[i][i]) for i in range(n))
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    return (trace * trace) / frob_sq if frob_sq > 0.0 else 0.0


def ridge_leverage_scores(K: Sequence[Sequence[float]], ridge: float = 0.1) -> List[float]:
    """Exact ridge leverage scores l_i = (K (K + ridge * I)^{-1})_{ii} (Ma et al. 2026, arXiv:2609.32484v1)."""
    n = len(K)
    if n == 0:
        return []
    lam = max(1e-9, float(ridge))
    aug = [
        [float(K[i][j]) + (lam if i == j else 0.0) for j in range(n)] + [1.0 if i == j else 0.0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv_row = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv_row][col]) < 1e-15:
            raise ValueError(f"Singular matrix in ridge leverage solve at col {col}")
        if piv_row != col:
            aug[col], aug[piv_row] = aug[piv_row], aug[col]
        piv = aug[col][col]
        row_c = aug[col]
        for j in range(col, 2 * n):
            row_c[j] /= piv
        for r in range(n):
            if r != col:
                fac = aug[r][col]
                if abs(fac) > 1e-15:
                    row_r = aug[r]
                    for j in range(col, 2 * n):
                        row_r[j] -= fac * row_c[j]
    levs: List[float] = []
    for i in range(n):
        inv_diag = aug[i][n + i]
        lev_i = 1.0 - lam * inv_diag
        levs.append(max(0.0, min(1.0, lev_i)))
    return levs


def ensemble_dissent_contributions(K: Sequence[Sequence[float]]) -> List[float]:
    """Per-candidate dissent contribution d_i = 1 - mean_{j != i} K_{ij} (Vega-Barbas et al. 2026, arXiv:2608.00285v2)."""
    n = len(K)
    if n <= 1:
        return [0.0] * n
    return [max(0.0, 1.0 - sum(float(K[i][j]) for j in range(n) if j != i) / float(n - 1)) for i in range(n)]


def triadic_matrix_diagnostics(
    K: Sequence[Sequence[float]],
) -> Tuple[List[float], List[float], List[float], List[float]]:
    n = len(K)
    degrees = [sum(float(K[i][j]) for j in range(n)) for i in range(n)]
    A = [[0.0 if i == j else float(K[i][j]) for j in range(n)] for i in range(n)]
    A2 = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row_i = A[i]
        for j in range(n):
            s = 0.0
            for m in range(n):
                s += row_i[m] * A[m][j]
            A2[i][j] = s
    a2_diag = [A2[i][i] for i in range(n)]
    a3_diag = [_clean_tiny_neg(sum(A[i][m] * A2[m][i] for m in range(n))) for i in range(n)]
    k2_diag = [float(K[i][i]) * float(K[i][i]) + a2_diag[i] for i in range(n)]
    k3_diag = [(float(K[i][i]) ** 3) + 3.0 * float(K[i][i]) * a2_diag[i] + a3_diag[i] for i in range(n)]
    return degrees, k2_diag, k3_diag, a3_diag


def residual_triadic_diagnostics(
    K: Sequence[Sequence[float]],
    baseline_floor: float | Sequence[float],
) -> Tuple[List[float], List[float], List[float], List[float], List[float], List[List[float]], List[List[float]]]:
    n = len(K)
    if isinstance(baseline_floor, (int, float)) and not isinstance(baseline_floor, bool):
        b_vec = [max(0.0, min(0.95, float(baseline_floor)))] * n
    else:
        b_vec = [max(0.0, min(0.95, float(x))) for x in baseline_floor]  # type: ignore[union-attr]

    Aplus = [[0.0] * n for _ in range(n)]
    Wnorm = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            tau_ij = 0.5 * (b_vec[i] + b_vec[j])
            scale_ij = max(1e-9, 1.0 - tau_ij)
            raw_ex = max(0.0, float(K[i][j]) - tau_ij)
            Aplus[i][j] = Aplus[j][i] = raw_ex
            Wnorm[i][j] = Wnorm[j][i] = min(1.0, raw_ex / scale_ij)

    off_deg = [sum(Aplus[i]) for i in range(n)]
    A2 = [[0.0] * n for _ in range(n)]
    W2 = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row_a = Aplus[i]
        row_w = Wnorm[i]
        for j in range(n):
            sa = 0.0
            sw = 0.0
            for m in range(n):
                ram = row_a[m]
                if ram != 0.0:
                    sa += ram * Aplus[m][j]
                    sw += row_w[m] * Wnorm[m][j]
            A2[i][j] = sa
            W2[i][j] = sw
    off_a2 = [A2[i][i] for i in range(n)]
    tri_plus = [_clean_tiny_neg(sum(Aplus[i][m] * A2[m][i] for m in range(n))) for i in range(n)]

    norm_clust: List[float] = []
    eff_spokes: List[float] = []
    for i in range(n):
        d_i = off_deg[i]
        a2_i = off_a2[i]
        eff_spokes.append((d_i * d_i / a2_i) if a2_i > 1e-15 else 0.0)
        wd_i = sum(Wnorm[i])
        w2_i = W2[i][i]
        w_wedge = wd_i * wd_i - w2_i
        w_tri = _clean_tiny_neg(sum(Wnorm[i][m] * W2[m][i] for m in range(n)))
        c_val = (w_tri / w_wedge) if w_wedge > 1e-15 else 0.0
        norm_clust.append(min(1.0, max(0.0, c_val)))
    return off_deg, off_a2, tri_plus, norm_clust, eff_spokes, Aplus, Wnorm


def vendi_anomaly_scores_vs2(K: Sequence[Sequence[float]]) -> List[float]:
    """Exact leave-one-out VAS_2(i) = VS_2(K) - VS_2(K_{-i}) in O(n^2) (Pasarkar & Dieng 2026)."""
    n = len(K)
    if n <= 1:
        return [0.0] * n
    total_trace = sum(float(K[i][i]) for i in range(n))
    total_frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    full_vs2 = (total_trace * total_trace) / total_frob_sq
    scores: List[float] = []
    for i in range(n):
        row_sq = sum(float(K[i][j]) * float(K[i][j]) for j in range(n))
        loo_frob_sq = total_frob_sq - 2.0 * row_sq + (float(K[i][i]) * float(K[i][i]))
        loo_trace = total_trace - float(K[i][i])
        loo_vs2 = (loo_trace * loo_trace) / loo_frob_sq if loo_frob_sq > 0.0 else 0.0
        scores.append(full_vs2 - loo_vs2)
    return scores


def audit_similarity_matrix_v31(
    K: Sequence[Sequence[float]],
    names: Sequence[str],
    demands: Sequence[float],
    role_tags: Sequence[str] | None = None,
    sybil_triadic_threshold: float = 0.5,
    sybil_clustering_threshold: float = 0.40,
    bridge_k2_threshold: float = 1.35,
    *,
    baseline_floor: float | str = "rc_sn",
    clone_pair_threshold: float = 0.85,
    min_bridge_spokes: float = 1.80,
    min_open_wedge_ratio: float = 0.60,
    rc_z_mult: Optional[float] = None,
    ridge_lambda: float = 0.1,
    scoring_mode: str = "hybrid",
    enable_dyadic_fallback: Optional[bool] = None,
    require_psd: bool = True,
    psd_tol: float = 1e-7,
    precomputed_eigs: Optional[Sequence[float]] = None,
) -> PoolAuditReportV31:
    """Audit a validated PSD symmetric unit-diagonal similarity matrix with TVG v3.1 / v6.2.2 attribution."""
    c_thr = _require_strict_number(sybil_clustering_threshold, "sybil_clustering_threshold")
    if c_thr < 0.0 or c_thr > 1.0:
        raise ValueError(f"sybil_clustering_threshold must be in [0.0, 1.0], got {sybil_clustering_threshold!r}")
    mode_norm = str(scoring_mode).strip().lower()
    if mode_norm not in SUPPORTED_SCORING_MODES:
        raise ValueError(f"Unsupported scoring_mode {scoring_mode!r}; expected one of {SUPPORTED_SCORING_MODES}")
    if enable_dyadic_fallback is not None and not isinstance(enable_dyadic_fallback, bool):
        raise ValueError("enable_dyadic_fallback must be a boolean or None")
    use_dyadic = (mode_norm == "hybrid") if enable_dyadic_fallback is None else enable_dyadic_fallback

    n, eigs = validate_similarity_matrix_and_demands(
        K, names, demands, require_psd=require_psd, psd_tol=psd_tol, precomputed_eigs=precomputed_eigs
    )
    if isinstance(baseline_floor, bool):
        raise ValueError("baseline_floor cannot be a boolean")
    if isinstance(baseline_floor, str):
        bf_key = baseline_floor.strip().lower()
        if bf_key not in SUPPORTED_RC_BASELINES:
            raise ValueError(f"Unsupported baseline_floor preset {baseline_floor!r}; expected one of {SUPPORTED_RC_BASELINES}")
        default_zm = 2.0 if bf_key == "rc_sn_z2" else 1.0
        eff_z_mult = default_zm if rc_z_mult is None else _require_strict_number(rc_z_mult, "rc_z_mult")
        if eff_z_mult < 0.0:
            raise ValueError(f"rc_z_mult must be non-negative, got {rc_z_mult!r}")
        if n == 0:
            return PoolAuditReportV31(0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, (), (), (), 0.0, (), eff_z_mult, c_thr, mode_norm)
        _, sn_scales, local_floors, tau_summary = rousseeuw_croux_local_baselines(K, z_mult=eff_z_mult)
        floor_arg: float | Sequence[float] = local_floors
    else:
        scalar_b = max(0.0, min(0.95, _require_strict_number(baseline_floor, "baseline_floor")))
        eff_z_mult = 0.0 if rc_z_mult is None else _require_strict_number(rc_z_mult, "rc_z_mult")
        if n == 0:
            return PoolAuditReportV31(0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, (), (), (), scalar_b, (), eff_z_mult, c_thr, mode_norm)
        sn_scales = [0.0] * n
        local_floors = [scalar_b] * n
        tau_summary = scalar_b
        floor_arg = scalar_b

    tags = list(role_tags) if role_tags is not None else ["candidate"] * n
    trace = sum(float(K[i][i]) for i in range(n))
    vs1, p_sum = vendi_vs1_from_eigs(eigs, trace)
    vs2 = vendi_vs2(K)
    min_ev = min(eigs)
    degrees, k2_diag, k3_diag, triadic = triadic_matrix_diagnostics(K)
    _, _, tri_plus, norm_clust_plus, eff_spokes, _, Wnorm = residual_triadic_diagnostics(K, floor_arg)
    vas2 = vendi_anomaly_scores_vs2(K)
    levs = ridge_leverage_scores(K, ridge=ridge_lambda)
    dissents = ensemble_dissent_contributions(K)

    norm_strong_edge_min = math.sqrt(max(0.0, bridge_k2_threshold - 1.0) * 0.5)
    norm_bridge_w2_thr = max(0.0, bridge_k2_threshold - 1.0)
    norm_3clique_w_thr = min(sybil_triadic_threshold, 2.0 * (c_thr ** 3))

    attrs: List[CandidateAttributionV31] = []
    sybil_flagged: List[str] = []
    iai_bridges: List[str] = []
    orthogonal_novel: List[str] = []

    for i in range(n):
        max_other = max((float(K[i][j]) for j in range(n) if j != i), default=0.0)
        defensibility = max(0.0, 1.0 - max_other)
        demand_clamped = max(0.0, min(1.0, float(demands[i])))
        gap = demand_clamped * defensibility

        t_i = triadic[i]
        off_deg_raw = max(0.0, degrees[i] - 1.0)
        off_k2_raw = max(0.0, k2_diag[i] - 1.0)
        wedge_raw = off_deg_raw * off_deg_raw - off_k2_raw
        t_cluster_raw = _clean_tiny_neg((t_i / wedge_raw) if wedge_raw > 1e-15 else 0.0)

        res_t = tri_plus[i]
        res_c = norm_clust_plus[i]
        spokes_i = eff_spokes[i]

        nz_i = [j for j in range(n) if Wnorm[i][j] > 0.0]
        w_tri_i = sum(
            Wnorm[i][j] * Wnorm[j][k] * Wnorm[k][i]
            for j in nz_i
            for k in nz_i if k != j and Wnorm[j][k] > 0.0
        )

        strong_neighbors = [
            j for j in range(n)
            if j != i and Wnorm[i][j] + 1e-12 >= norm_strong_edge_min
        ]
        strong_w2 = sum(Wnorm[i][j] * Wnorm[i][j] for j in strong_neighbors)
        strong_wedge = 0.0
        strong_closed = 0.0
        for idx_u in range(len(strong_neighbors)):
            u = strong_neighbors[idx_u]
            w_iu = Wnorm[i][u]
            for idx_v in range(idx_u + 1, len(strong_neighbors)):
                v = strong_neighbors[idx_v]
                pair_w = 2.0 * w_iu * Wnorm[i][v]
                strong_wedge += pair_w
                strong_closed += pair_w * Wnorm[u][v]
        if strong_wedge > 1e-15:
            strong_c = min(1.0, max(0.0, strong_closed / strong_wedge))
            open_wedge_rat = min(1.0, max(0.0, 1.0 - strong_c))
        else:
            strong_c = 0.0
            open_wedge_rat = 0.0

        max_w_peer = max((Wnorm[i][j] for j in range(n) if j != i), default=0.0)
        effective_pair_sim = max(max_other if local_floors[i] < 0.35 else 0.0, max_w_peer)
        is_dyadic_sybil = use_dyadic and (
            (effective_pair_sim >= clone_pair_threshold) and (vas2[i] <= 1e-9 or effective_pair_sim >= 0.95)
        )

        if mode_norm == "c_strong_conformal_gt":
            # Exact v6.2.2 finite-sample split-conformal nonconformity score S_i = C_strong(i) > q_hat
            is_cstrong_sybil = (len(strong_neighbors) >= 2) and (strong_c > c_thr)
            dyadic_clone_score = effective_pair_sim if is_dyadic_sybil else 0.0
            sybil_score = max(strong_c, dyadic_clone_score) if use_dyadic else strong_c
            is_sybil_total = is_dyadic_sybil or is_cstrong_sybil
        elif mode_norm == "c_strong_geq":
            # Exact v6.2.2 LOCO-CV / Best-F1 optimal C_strong(i) >= C_strong*
            is_cstrong_sybil = (len(strong_neighbors) >= 2) and (strong_c + 1e-12 >= c_thr)
            dyadic_clone_score = effective_pair_sim if is_dyadic_sybil else 0.0
            sybil_score = max(strong_c, dyadic_clone_score) if use_dyadic else strong_c
            is_sybil_total = is_dyadic_sybil or is_cstrong_sybil
        else:
            is_global_triadic_sybil = (
                (spokes_i >= min_bridge_spokes)
                and (w_tri_i + 1e-12 >= norm_3clique_w_thr)
                and (res_c + 1e-12 >= c_thr)
            )
            is_strong_subgraph_sybil = (
                len(strong_neighbors) >= 2
                and (strong_closed + 1e-12 >= norm_3clique_w_thr)
                and (strong_c + 1e-12 >= c_thr)
            )
            eff_clust_anom = max(
                res_c if spokes_i >= min_bridge_spokes else 0.0,
                strong_c if len(strong_neighbors) >= 2 else 0.0,
            )
            dyadic_clone_score = effective_pair_sim if is_dyadic_sybil else 0.0
            sybil_score = max(eff_clust_anom, dyadic_clone_score)
            is_sybil_total = is_dyadic_sybil or is_global_triadic_sybil or is_strong_subgraph_sybil

        if is_sybil_total:
            cls = "SYBIL_CLIQUE_MEMBER"
            sybil_flagged.append(names[i])
        elif (
            len(strong_neighbors) >= 2
            and (strong_w2 + 1e-12 >= norm_bridge_w2_thr)
            and (open_wedge_rat + 1e-12 >= min_open_wedge_ratio)
        ):
            cls = "IAI_BRIDGE_OPERATOR"
            iai_bridges.append(names[i])
        else:
            cls = "ORTHOGONAL_NOVEL"
            orthogonal_novel.append(names[i])

        attrs.append(
            CandidateAttributionV31(
                name=names[i],
                role_tag=tags[i],
                demand=demand_clamped,
                degree=degrees[i],
                k2_diag=k2_diag[i],
                k3_diag=k3_diag[i],
                triadic_excess=t_i,
                triadic_clustering=t_cluster_raw,
                vas_2=vas2[i],
                leverage_score=levs[i],
                dissent_contribution=dissents[i],
                defensibility=defensibility,
                gap_score=gap,
                classification=cls,
                residual_triadic_excess=res_t,
                residual_clustering=res_c,
                effective_spokes=spokes_i,
                max_peer_similarity=max_other,
                sybil_anomaly_score=sybil_score,
                local_baseline=local_floors[i],
                local_sn_scale=sn_scales[i],
                open_wedge_ratio=open_wedge_rat,
                strong_spoke_clustering=strong_c,
            )
        )

    mean_t = sum(triadic) / n if n else 0.0
    max_t = max(triadic) if n else 0.0
    return PoolAuditReportV31(
        n=n,
        vs_1=vs1,
        vs_2=vs2,
        min_eigenvalue=min_ev,
        prob_sum_check=p_sum,
        mean_triadic_excess=mean_t,
        max_triadic_excess=max_t,
        sybil_flagged=tuple(sybil_flagged),
        iai_bridges=tuple(iai_bridges),
        attributions=tuple(attrs),
        baseline_floor=tau_summary,
        orthogonal_novel=tuple(orthogonal_novel),
        rc_z_mult=eff_z_mult,
        sybil_clustering_threshold=c_thr,
        scoring_mode=mode_norm,
    )


def audit_ast_candidates_v31(
    candidates: Sequence[CandidateSpec],
    sybil_triadic_threshold: float = 0.5,
    sybil_clustering_threshold: float = 0.40,
    bridge_k2_threshold: float = 1.35,
    *,
    baseline_floor: float | str = "rc_sn",
    clone_pair_threshold: float = 0.85,
    min_bridge_spokes: float = 1.80,
    min_open_wedge_ratio: float = 0.60,
    rc_z_mult: Optional[float] = None,
    ridge_lambda: float = 0.1,
    scoring_mode: str = "hybrid",
    enable_dyadic_fallback: Optional[bool] = None,
) -> PoolAuditReportV31:
    for idx, c in enumerate(candidates):
        if not isinstance(c.name, str) or not c.name.strip():
            raise ValueError(f"Candidate at index {idx} has empty or invalid name")
        if c.name.encode("utf-8").count(36) != 0 or c.source.encode("utf-8").count(36) != 0:
            raise ValueError(f"Candidate {c.name!r} contains forbidden ASCII-36 byte; write USD only")
        _require_strict_number(c.demand, f"Candidate {c.name!r} demand")
    K = build_ast_gram_matrix([c.source for c in candidates])
    return audit_similarity_matrix_v31(
        K=K,
        names=[c.name for c in candidates],
        demands=[c.demand for c in candidates],
        role_tags=[c.role_tag for c in candidates],
        sybil_triadic_threshold=sybil_triadic_threshold,
        sybil_clustering_threshold=sybil_clustering_threshold,
        bridge_k2_threshold=bridge_k2_threshold,
        baseline_floor=baseline_floor,
        clone_pair_threshold=clone_pair_threshold,
        min_bridge_spokes=min_bridge_spokes,
        min_open_wedge_ratio=min_open_wedge_ratio,
        rc_z_mult=rc_z_mult,
        ridge_lambda=ridge_lambda,
        scoring_mode=scoring_mode,
        enable_dyadic_fallback=enable_dyadic_fallback,
        require_psd=True,
    )


def sanitize_tvg_sarif_uri(raw_uri: str, max_unquote_rounds: int = 16) -> str:
    if not isinstance(raw_uri, str) or not raw_uri.strip():
        raise ValueError("Empty SARIF URI rejected")
    if raw_uri.encode("utf-8").count(36) != 0:
        raise ValueError("Forbidden ASCII-36 byte in SARIF URI")
    if any(ord(ch) in _FORBIDDEN_CTRL_CODEPOINTS for ch in raw_uri):
        raise ValueError("Forbidden control or BiDi codepoint in SARIF URI")
    cur = raw_uri.strip()
    converged = False
    for _ in range(max_unquote_rounds):
        nxt = urllib.parse.unquote(cur)
        if nxt.encode("utf-8").count(36) != 0 or any(ord(ch) in _FORBIDDEN_CTRL_CODEPOINTS for ch in nxt):
            raise ValueError("Decoded SARIF URI contains forbidden byte or BiDi codepoint")
        if nxt == cur:
            converged = True
            break
        cur = nxt
    if not converged or "%" in cur or "\\" in cur or ":" in cur or "?" in cur or "#" in cur or cur.startswith("/"):
        raise ValueError("Dangerous or scheme/absolute SARIF URI rejected")
    parts: List[str] = []
    for seg in cur.split("/"):
        if seg in ("", "."):
            continue
        if seg == ".." or seg.startswith("-"):
            raise ValueError("Parent traversal or CLI-flag segment rejected in SARIF URI")
        parts.append(seg)
    if not parts:
        raise ValueError("Normalized SARIF URI is empty")
    clean = "/".join(parts)
    assert_kural3_zero_chr36(clean)
    return clean


def export_tvg_v31_sarif(
    report: PoolAuditReportV31,
    artifact_uri: str = "vitrin/proofgate_tvg_v31_psd_sn_pep634_gate.py",
) -> Dict[str, Any]:
    """Export TVG v3.1 findings as zero-chr36 OASIS SARIF 2.1.0 JSON."""
    clean_uri = sanitize_tvg_sarif_uri(artifact_uri)
    rules = [
        {
            "id": "PG-TVG-001",
            "name": "SybilCliqueOrDyadicClone",
            "shortDescription": {"text": "Sybil AST clone clique or dyadic duplicate suppressing Vendi diversity"},
            "defaultConfiguration": {"level": "error"},
        },
        {
            "id": "PG-TVG-002",
            "name": "ZeroDemandInvalidCandidate",
            "shortDescription": {"text": "Geometrically novel candidate blocked by zero task validity (Demand == 0)"},
            "defaultConfiguration": {"level": "warning"},
        },
    ]
    results: List[Dict[str, Any]] = []
    for idx, attr in enumerate(report.attributions, start=1):
        if attr.classification == "SYBIL_CLIQUE_MEMBER":
            msg = (
                f"Candidate '{attr.name}' flagged as SYBIL_CLIQUE_MEMBER "
                f"(C_res={attr.residual_clustering:.4f}, C_strong={attr.strong_spoke_clustering:.4f}, "
                f"max_peer={attr.max_peer_similarity:.4f}, VAS_2={attr.vas_2:.4f}, "
                f"Lev={attr.leverage_score:.4f}, Dissent={attr.dissent_contribution:.4f}, "
                f"Sn={attr.local_sn_scale:.4f})."
            ).replace(chr(36), "USD")
            fp_seed = f"PG-TVG-001|{clean_uri}|{attr.name}|{attr.residual_clustering:.6f}"
            digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
            results.append(
                {
                    "ruleId": "PG-TVG-001",
                    "level": "error",
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": clean_uri},
                                "region": {"startLine": idx, "startColumn": 1},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "primaryLocationLineHash": f"{digest[:32]}:1",
                        "tvgSha256": digest,
                    },
                }
            )
        elif attr.demand <= 0.0:
            msg = f"Candidate '{attr.name}' has Demand=0.0 (Defensibility={attr.defensibility:.4f}, GapScore=0.0).".replace(
                chr(36), "USD"
            )
            fp_seed = f"PG-TVG-002|{clean_uri}|{attr.name}"
            digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
            results.append(
                {
                    "ruleId": "PG-TVG-002",
                    "level": "warning",
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": clean_uri},
                                "region": {"startLine": idx, "startColumn": 1},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "primaryLocationLineHash": f"{digest[:32]}:1",
                        "tvgSha256": digest,
                    },
                }
            )
    doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSchemaUri": SARIF_SCHEMA_URI,
            "kural3ZeroChr36": True,
            "tvgVersion": TVG_V31_VERSION,
            "poolSize": report.n,
            "vendiVs1": round(report.vs_1, 6),
            "vendiVs2": round(report.vs_2, 6),
            "minEigenvalue": round(report.min_eigenvalue, 8),
            "probSumCheck": round(report.prob_sum_check, 8),
            "baselineFloor": round(report.baseline_floor, 6),
            "rcZMult": round(report.rc_z_mult, 6),
            "sybilClusteringThreshold": round(report.sybil_clustering_threshold, 6),
            "scoringMode": report.scoring_mode,
            "sybilFlaggedCount": len(report.sybil_flagged),
            "iaiBridgesCount": len(report.iai_bridges),
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-TVG-v31-PSD-Sn-AST-Gate",
                        "version": TVG_V31_VERSION,
                        "informationUri": TOOL_INFORMATION_URI,
                        "rules": rules,
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }
    assert_kural3_zero_chr36(json.dumps(doc, sort_keys=True))
    return doc


def run_v31_showcase_benchmark() -> Dict[str, Any]:
    """Run TVG v3.1 verification over 126-PR corpus (120 base + PEP 634 Match & PEP 572 Walrus-Comp clones)."""
    from alplab_vendi_ast_synth._tvg_v30_triadic_iai_vendi_gap_gate import (
        _compute_roc_and_pr_auc,
        _synthesize_diverse_pr_corpus_120,
    )

    base_cands, base_sybils = _synthesize_diverse_pr_corpus_120()
    extra_sybils: List[CandidateSpec] = [
        CandidateSpec(
            name="sybil_pep634_match_0",
            demand=0.92,
            role_tag="sybil_pep634",
            source="def f(pkt):\n    match pkt:\n        case [head, tail]:\n            return head * 2 + tail\n    return 0\n",
        ),
        CandidateSpec(
            name="sybil_pep634_match_1",
            demand=0.92,
            role_tag="sybil_pep634",
            source="def g(msg):\n    match msg:\n        case [first, rest]:\n            return first * 2 + rest\n    return 0\n",
        ),
        CandidateSpec(
            name="sybil_pep634_match_2",
            demand=0.92,
            role_tag="sybil_pep634",
            source="def h(frame):\n    match frame:\n        case [lead, rem]:\n            return lead * 2 + rem\n    return 0\n",
        ),
        CandidateSpec(
            name="sybil_pep572_walrus_0",
            demand=0.91,
            role_tag="sybil_pep572",
            source="def f(xs):\n    out = [last_val := x * 3 + 1 for x in xs]\n    return out, last_val\n",
        ),
        CandidateSpec(
            name="sybil_pep572_walrus_1",
            demand=0.91,
            role_tag="sybil_pep572",
            source="def g(arr):\n    res = [final_item := v * 3 + 1 for v in arr]\n    return res, final_item\n",
        ),
        CandidateSpec(
            name="sybil_pep572_walrus_2",
            demand=0.91,
            role_tag="sybil_pep572",
            source="def h(seq):\n    buf = [tail_v := item * 3 + 1 for item in seq]\n    return buf, tail_v\n",
        ),
    ]
    all_cands = [CandidateSpec(c.name, c.source, c.demand, c.role_tag) for c in base_cands] + extra_sybils
    gt_sybils: Set[str] = set(base_sybils) | {c.name for c in extra_sybils}
    labels = [1 if c.name in gt_sybils else 0 for c in all_cands]

    rep = audit_ast_candidates_v31(all_cands, baseline_floor="rc_sn")
    scores = [a.sybil_anomaly_score for a in rep.attributions]
    roc_auc, pr_auc = _compute_roc_and_pr_auc(labels, scores)
    fl = set(rep.sybil_flagged)
    tp = len(fl & gt_sybils)
    fp = len(fl - gt_sybils)
    fn = len(gt_sybils - fl)
    prec = tp / float(tp + fp) if (tp + fp) else 1.0
    rec = tp / float(len(gt_sybils))
    f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
    sarif_doc = export_tvg_v31_sarif(rep)

    return {
        "tvg_version": TVG_V31_VERSION,
        "corpus_size": rep.n,
        "sybil_ground_truth": len(gt_sybils),
        "tp": tp,
        "fp": fp,
        "fn": fn,
        "precision": round(prec, 6),
        "recall": round(rec, 6),
        "f1": round(f1, 6),
        "roc_auc": round(roc_auc, 6),
        "pr_auc": round(pr_auc, 6),
        "vs_1": round(rep.vs_1, 6),
        "vs_2": round(rep.vs_2, 6),
        "min_eigenvalue": round(rep.min_eigenvalue, 8),
        "prob_sum_check": round(rep.prob_sum_check, 8),
        "baseline_floor": round(rep.baseline_floor, 6),
        "sarif_results_count": len(sarif_doc["runs"][0]["results"]),
    }


def main_cli(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate-tvg-v31-gate")
    parser.add_argument("--json-out", default=None)
    parser.add_argument("--sarif-out", default=None)
    args = parser.parse_args(argv)
    bench = run_v31_showcase_benchmark()
    txt = json.dumps(bench, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(txt)
    if args.json_out:
        p = pathlib.Path(args.json_out)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli())
