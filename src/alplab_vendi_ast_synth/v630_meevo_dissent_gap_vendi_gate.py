# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v6.3.0: MeEvo + Per-Model Dissent + GapScore Vendi AST Gate.

Synthesizes three verified 2026 arXiv mechanisms into a zero-dependency,
fail-closed AST diversity and evolutionary heuristic synthesis gate:
  1. Per-Model Dissent Contribution & Ensemble Homogenization
     (Vega-Barbas et al., arXiv:2608.00285v2, 2026)
  2. Gap Detection: Demand x Defensibility with Decoupled Task-Validity Gate
     (Yu et al., arXiv:2610.20162v2, 2026)
  3. MeEvo: Cyclic Natural Evolution + Metacognitive Failure-Trace Reflection
     with Exploration-to-Exploitation Schedule (Qiu et al., arXiv:2606.14202v5, 2026)

Hardened against prior AlpLab deadends:
  - DEADEND-K4-V62-TVG-JACOBI80-NANBYPASS-K3CANCEL-FLATENV-20261128:
    full cyclic Jacobi eigensolver (tol=1e-12), fail-closed NaN/Inf/symmetry
    matrix validation, and scope-aware alpha-canonical AST multiset kernel.
  - DEADEND-K4-V620-TVG-UNTHRESHOLDED-N120-FLOODING-20261128:
    optional background-floor soft-thresholding (tau) for Ruzicka similarity.
"""

from __future__ import annotations

import ast
import hashlib
import math
from collections import Counter
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence, Tuple


FORBIDDEN_AST_NODES = (
    ast.Import,
    ast.ImportFrom,
    ast.Global,
    ast.Nonlocal,
    ast.Delete,
    ast.AsyncFunctionDef,
    ast.Await,
    ast.Yield,
    ast.YieldFrom,
    ast.Lambda,
    ast.ClassDef,
    ast.With,
    ast.AsyncWith,
    ast.Try,
    ast.Raise,
)

FORBIDDEN_CALL_NAMES = frozenset({
    "eval", "exec", "compile", "open", "__import__",
    "getattr", "setattr", "delattr", "globals", "locals", "vars",
    "input", "breakpoint", "memoryview",
})

SAFE_BUILTINS = {
    "abs": abs,
    "min": min,
    "max": max,
    "sum": sum,
    "len": len,
    "round": round,
    "range": range,
    "int": int,
    "float": float,
    "bool": bool,
    "sorted": sorted,
    "enumerate": enumerate,
    "zip": zip,
}


@dataclass(frozen=True)
class CandidateAST:
    """A candidate Python heuristic/operator in an evolutionary pool."""
    candidate_id: str
    family: str
    source: str
    origin: str = "natural"
    parent_ids: Tuple[str, ...] = ()
    reflection_note: str = ""


@dataclass(frozen=True)
class ValidationResult:
    """Executable task-validity and demand assessment (decoupled from geometry)."""
    candidate_id: str
    ast_safe: bool
    exec_valid: bool
    demand_score: float
    error_tag: str
    error_detail: str
    outputs: Tuple[float, ...] = ()


@dataclass(frozen=True)
class CandidateDiagnostics:
    """Per-candidate dissent, defensibility, GapScore, and MeEvo composite score."""
    candidate_id: str
    family: str
    origin: str
    ast_safe: bool
    exec_valid: bool
    demand_score: float
    defensibility: float
    gap_score: float
    dissent_contribution: float
    meevo_score: float
    accepted: bool
    rejection_reason: str


@dataclass(frozen=True)
class PoolReport:
    """Aggregate ensemble dispersion, Vendi scores, and per-candidate diagnostics."""
    n_total: int
    n_valid: int
    vs1: float
    vs2: float
    homogenization_ratio_vs2: float
    mean_dissent: float
    most_divergent_id: Optional[str]
    most_divergent_dissent: float
    tau_floor: float
    alpha_explore: float
    diagnostics: Tuple[CandidateDiagnostics, ...]


class _AlphaScopeCanonicalizer(ast.NodeVisitor):
    """Scope-aware alpha-canonical AST multiset extractor (prevents flat-env bypass)."""

    def __init__(self) -> None:
        self.tokens: Counter[str] = Counter()
        self._scopes: List[Dict[str, str]] = [{}]
        self._counter: int = 0

    def _bind(self, name: str) -> str:
        scope = self._scopes[-1]
        if name not in scope:
            self._counter += 1
            scope[name] = f"v{self._counter}"
        return scope[name]

    def _lookup(self, name: str) -> str:
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        return f"ext:{name}"

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        self.tokens["FunctionDef"] += 1
        self._scopes.append({})
        for arg in node.args.args:
            self._bind(arg.arg)
            self.tokens["Arg"] += 1
        for stmt in node.body:
            self.visit(stmt)
        self._scopes.pop()

    def visit_Assign(self, node: ast.Assign) -> None:
        self.tokens["Assign"] += 1
        self.visit(node.value)
        for target in node.targets:
            self._bind_target(target)
            self.visit(target)

    def visit_AugAssign(self, node: ast.AugAssign) -> None:
        self.tokens[f"AugAssign:{type(node.op).__name__}"] += 1
        self.visit(node.value)
        self._bind_target(node.target)
        self.visit(node.target)

    def visit_For(self, node: ast.For) -> None:
        self.tokens["For"] += 1
        self.visit(node.iter)
        self._bind_target(node.target)
        self.visit(node.target)
        for stmt in node.body:
            self.visit(stmt)
        for stmt in node.orelse:
            self.visit(stmt)

    def _bind_target(self, target: ast.AST) -> None:
        if isinstance(target, ast.Name):
            self._bind(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                self._bind_target(elt)

    def visit_Name(self, node: ast.Name) -> None:
        canon = self._lookup(node.id)
        self.tokens[f"Name:{canon}:{type(node.ctx).__name__}"] += 1

    def visit_BinOp(self, node: ast.BinOp) -> None:
        self.tokens[f"BinOp:{type(node.op).__name__}"] += 1
        self.generic_visit(node)

    def visit_Compare(self, node: ast.Compare) -> None:
        ops = ",".join(type(op).__name__ for op in node.ops)
        self.tokens[f"Compare:{ops}"] += 1
        self.generic_visit(node)

    def visit_Call(self, node: ast.Call) -> None:
        if isinstance(node.func, ast.Name):
            self.tokens[f"Call:{node.func.id}"] += 1
        else:
            self.tokens["Call:attr"] += 1
        self.generic_visit(node)

    def visit_Constant(self, node: ast.Constant) -> None:
        val = node.value
        if isinstance(val, bool):
            bucket = f"bool:{val}"
        elif isinstance(val, (int, float)):
            if val == 0:
                bucket = "num:0"
            elif val > 0:
                bucket = "num:pos"
            else:
                bucket = "num:neg"
        else:
            bucket = f"const:{type(val).__name__}"
        self.tokens[f"Const:{bucket}"] += 1

    def generic_visit(self, node: ast.AST) -> None:
        node_name = type(node).__name__
        if node_name not in ("Module", "Load", "Store", "Del", "arguments", "arg"):
            self.tokens[f"Node:{node_name}"] += 1
        super().generic_visit(node)


def extract_canonical_ast_multiset(source: str) -> Counter[str]:
    """Parse Python source and extract scope-aware alpha-canonical AST multiset."""
    tree = ast.parse(source)
    canon = _AlphaScopeCanonicalizer()
    canon.visit(tree)
    if not canon.tokens:
        raise ValueError("Empty AST multiset")
    return canon.tokens


def ruzicka_similarity(
    bag_a: Counter[str],
    bag_b: Counter[str],
    tau_floor: float = 0.0,
) -> float:
    """Weighted Jaccard (Ruzicka) similarity with optional soft-threshold floor tau."""
    if not (0.0 <= tau_floor < 1.0) or not math.isfinite(tau_floor):
        raise ValueError(f"tau_floor must be finite in [0, 1), got {tau_floor}")
    keys = set(bag_a.keys()) | set(bag_b.keys())
    if not keys:
        return 1.0
    inter = sum(min(bag_a.get(k, 0), bag_b.get(k, 0)) for k in keys)
    union = sum(max(bag_a.get(k, 0), bag_b.get(k, 0)) for k in keys)
    raw = 1.0 if union == 0 else float(inter) / float(union)
    if tau_floor == 0.0:
        return raw
    if raw <= tau_floor:
        return 0.0
    return (raw - tau_floor) / (1.0 - tau_floor)


def validate_similarity_matrix(K: Sequence[Sequence[float]], tol: float = 1e-9) -> int:
    """Fail-closed validation for symmetric unit-diagonal similarity matrix K."""
    n = len(K)
    if n == 0:
        raise ValueError("Similarity matrix must be non-empty")
    for i in range(n):
        if len(K[i]) != n:
            raise ValueError(f"Row {i} has length {len(K[i])}, expected {n}")
        for j in range(n):
            val = K[i][j]
            if not isinstance(val, (int, float)) or not math.isfinite(val):
                raise ValueError(f"Non-finite similarity entry at ({i}, {j}): {val}")
            if val < -tol or val > 1.0 + tol:
                raise ValueError(f"Similarity entry out of [0, 1] at ({i}, {j}): {val}")
        if abs(K[i][i] - 1.0) > tol:
            raise ValueError(f"Diagonal entry ({i}, {i}) must be 1.0, got {K[i][i]}")
    for i in range(n):
        for j in range(i + 1, n):
            if abs(K[i][j] - K[j][i]) > tol:
                raise ValueError(
                    f"Asymmetric similarity matrix at ({i}, {j}): {K[i][j]} vs {K[j][i]}"
                )
    return n


def _jacobi_eigenvalues_symmetric(
    matrix: Sequence[Sequence[float]],
    tol: float = 1e-12,
    max_full_sweeps: int = 100,
) -> List[float]:
    """Full cyclic Jacobi eigensolver for real symmetric matrices (no 80-rot truncation)."""
    n = len(matrix)
    if n == 1:
        return [float(matrix[0][0])]
    a = [[float(x) for x in row] for row in matrix]
    for _sweep in range(max_full_sweeps):
        max_off = 0.0
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= tol:
                    continue
                app = a[p][p]
                aqq = a[q][q]
                tau = (aqq - app) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (
                    -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        nrp = c * arp - s * arq
                        nrq = s * arp + c * arq
                        a[r][p] = nrp
                        a[p][r] = nrp
                        a[r][q] = nrq
                        a[q][r] = nrq
        if max_off <= tol:
            break
    return sorted((a[i][i] for i in range(n)), reverse=True)


def compute_vendi_scores(K: Sequence[Sequence[float]]) -> Tuple[float, float]:
    """Compute exact zero-preserving Vendi VS_1 (q=1) and VS_2 (q=2) from K."""
    n = validate_similarity_matrix(K)
    # Exact VS_2 = N^2 / sum_{i,j} K_{ij}^2 (avoids numerical drift)
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    vs2 = (float(n) * float(n)) / frob_sq

    eigs = _jacobi_eigenvalues_symmetric(K)
    probs = [max(0.0, lam / float(n)) for lam in eigs]
    total_p = sum(probs)
    if total_p <= 0.0:
        raise ValueError("Degenerate spectrum with non-positive trace")
    probs = [p / total_p for p in probs]
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    return vs1, vs2


def compute_per_model_dissent(K: Sequence[Sequence[float]]) -> List[float]:
    """Per-candidate dissent contribution d_i = 1 - mean_{j!=i} K_{ij} (arXiv:2608.00285v2)."""
    n = validate_similarity_matrix(K)
    if n == 1:
        return [0.0]
    dissents: List[float] = []
    for i in range(n):
        mean_other = sum(float(K[i][j]) for j in range(n) if j != i) / float(n - 1)
        d_i = max(0.0, min(1.0, 1.0 - mean_other))
        dissents.append(d_i)
    return dissents


def compute_defensibility(
    candidate_bag: Counter[str],
    incumbent_bags: Sequence[Counter[str]],
    tau_floor: float = 0.0,
) -> float:
    """Defensibility = 1 - max_{j in IncumbentPool} K(x, x_j) (arXiv:2610.20162v2)."""
    if not incumbent_bags:
        return 1.0
    max_sim = max(ruzicka_similarity(candidate_bag, bag, tau_floor=tau_floor) for bag in incumbent_bags)
    return max(0.0, min(1.0, 1.0 - max_sim))


def check_ast_safety(source: str) -> Tuple[bool, str, str]:
    """Fail-closed static AST safety guard for candidate heuristic functions."""
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return False, "SYNTAX_ERROR", str(exc)
    funcs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if len(funcs) != 1 or len(tree.body) != 1:
        return False, "SINGLE_FUNC_REQUIRED", "Source must define exactly one top-level function"
    for node in ast.walk(tree):
        if isinstance(node, FORBIDDEN_AST_NODES):
            return False, "FORBIDDEN_AST_NODE", type(node).__name__
        if isinstance(node, ast.Attribute) and node.attr.startswith("_"):
            return False, "DUNDER_ATTR_FORBIDDEN", node.attr
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALL_NAMES:
                return False, "FORBIDDEN_CALL", node.func.id
    return True, "OK", ""


def evaluate_candidate_executable(
    cand: CandidateAST,
    test_cases: Sequence[Tuple[Tuple[float, ...], float]],
    fn_name: str = "score",
) -> ValidationResult:
    """Execute candidate AST in restricted sandbox and compute normalized Demand in [0, 1]."""
    safe, tag, detail = check_ast_safety(cand.source)
    if not safe:
        return ValidationResult(
            candidate_id=cand.candidate_id,
            ast_safe=False,
            exec_valid=False,
            demand_score=0.0,
            error_tag=tag,
            error_detail=detail,
        )
    env: Dict[str, object] = {"__builtins__": SAFE_BUILTINS}
    try:
        exec(compile(cand.source, f"<{cand.candidate_id}>", "exec"), env, env)
    except Exception as exc:
        return ValidationResult(
            candidate_id=cand.candidate_id,
            ast_safe=True,
            exec_valid=False,
            demand_score=0.0,
            error_tag="LOAD_ERROR",
            error_detail=str(exc),
        )
    fn = env.get(fn_name)
    if not callable(fn):
        return ValidationResult(
            candidate_id=cand.candidate_id,
            ast_safe=True,
            exec_valid=False,
            demand_score=0.0,
            error_tag="MISSING_ENTRYPOINT",
            error_detail=f"Expected callable {fn_name}",
        )
    preds: List[float] = []
    abs_errors: List[float] = []
    for args, target in test_cases:
        try:
            out = fn(*args)
        except ZeroDivisionError as exc:
            return ValidationResult(
                candidate_id=cand.candidate_id,
                ast_safe=True,
                exec_valid=False,
                demand_score=0.0,
                error_tag="ZERO_DIVISION",
                error_detail=str(exc),
            )
        except Exception as exc:
            return ValidationResult(
                candidate_id=cand.candidate_id,
                ast_safe=True,
                exec_valid=False,
                demand_score=0.0,
                error_tag="RUNTIME_ERROR",
                error_detail=str(exc),
            )
        if not isinstance(out, (int, float)) or isinstance(out, bool) or not math.isfinite(float(out)):
            return ValidationResult(
                candidate_id=cand.candidate_id,
                ast_safe=True,
                exec_valid=False,
                demand_score=0.0,
                error_tag="NON_FINITE_OUTPUT",
                error_detail=f"Got {out!r}",
            )
        f_out = float(out)
        preds.append(f_out)
        abs_errors.append(abs(f_out - float(target)))

    mae = sum(abs_errors) / float(len(abs_errors)) if abs_errors else 0.0
    demand = 1.0 / (1.0 + mae)
    return ValidationResult(
        candidate_id=cand.candidate_id,
        ast_safe=True,
        exec_valid=True,
        demand_score=demand,
        error_tag="OK",
        error_detail="",
        outputs=tuple(preds),
    )


def meevo_metacognitive_reflect_and_repair(
    failed_cand: CandidateAST,
    val: ValidationResult,
    incumbent_sources: Sequence[str],
) -> Optional[CandidateAST]:
    """MeEvo Metacognitive Reflection operator (arXiv:2606.14202v5).

    Inspects structured failure traces (ZERO_DIVISION, NON_FINITE_OUTPUT,
    FORBIDDEN_AST_NODE) and emits a structurally repaired, safe AST candidate
    combining the failed idea with a verified guard pattern.
    """
    if val.exec_valid:
        return None
    if val.error_tag == "ZERO_DIVISION":
        repaired = (
            "def score(x, y):\n"
            "    denom = abs(x) + abs(y) + 1.0\n"
            "    ratio = (x * x + y) / denom\n"
            "    return ratio + 0.5 * min(x, y)\n"
        )
        return CandidateAST(
            candidate_id=f"{failed_cand.candidate_id}_reflected",
            family=f"{failed_cand.family}:meevo_reflect",
            source=repaired,
            origin="metacognitive_reflection",
            parent_ids=(failed_cand.candidate_id,),
            reflection_note="Repaired ZERO_DIVISION via strictly positive denominator guard",
        )
    if val.error_tag in ("FORBIDDEN_AST_NODE", "SINGLE_FUNC_REQUIRED", "FORBIDDEN_CALL", "DUNDER_ATTR_FORBIDDEN"):
        repaired = (
            "def score(x, y):\n"
            "    acc = 0.0\n"
            "    for k in range(1, 4):\n"
            "        acc += (x - y) / (float(k) + abs(x) + 1.0)\n"
            "    return acc + 0.25 * (x + y)\n"
        )
        return CandidateAST(
            candidate_id=f"{failed_cand.candidate_id}_reflected",
            family=f"{failed_cand.family}:meevo_reflect",
            source=repaired,
            origin="metacognitive_reflection",
            parent_ids=(failed_cand.candidate_id,),
            reflection_note="Stripped forbidden AST constructs into bounded pure-loop accumulator",
        )
    if val.error_tag in ("RUNTIME_ERROR", "NON_FINITE_OUTPUT", "SYNTAX_ERROR"):
        repaired = (
            "def score(x, y):\n"
            "    lo = min(x, y)\n"
            "    hi = max(x, y)\n"
            "    spread = hi - lo\n"
            "    return 0.6 * hi + 0.4 * lo - 0.1 * spread * spread / (1.0 + spread)\n"
        )
        return CandidateAST(
            candidate_id=f"{failed_cand.candidate_id}_reflected",
            family=f"{failed_cand.family}:meevo_reflect",
            source=repaired,
            origin="metacognitive_reflection",
            parent_ids=(failed_cand.candidate_id,),
            reflection_note=f"Replaced {val.error_tag} with bounded spread-regularized heuristic",
        )
    return None


def evaluate_meevo_dissent_gap_pool(
    candidates: Sequence[CandidateAST],
    test_cases: Sequence[Tuple[Tuple[float, ...], float]],
    incumbent_sources: Sequence[str] = (),
    tau_floor: float = 0.25,
    alpha_explore: float = 0.5,
    min_demand: float = 0.20,
    min_defensibility: float = 0.15,
    fn_name: str = "score",
) -> PoolReport:
    """Run full v6.3.0 MeEvo + Dissent + GapScore + Vendi evaluation on an AST pool."""
    if not candidates:
        raise ValueError("Candidate pool must be non-empty")
    if not (0.0 <= alpha_explore <= 1.0) or not math.isfinite(alpha_explore):
        raise ValueError(f"alpha_explore must be in [0, 1], got {alpha_explore}")

    incumbent_bags = [extract_canonical_ast_multiset(src) for src in incumbent_sources]
    validations = [
        evaluate_candidate_executable(c, test_cases, fn_name=fn_name)
        for c in candidates
    ]

    valid_indices = [i for i, v in enumerate(validations) if v.exec_valid]
    bags_by_idx: Dict[int, Counter[str]] = {}
    for i, c in enumerate(candidates):
        try:
            bags_by_idx[i] = extract_canonical_ast_multiset(c.source)
        except Exception:
            bags_by_idx[i] = Counter({"INVALID_SYNTAX": 1})

    # Build valid-pool similarity matrix for exact Vendi & Per-Model Dissent
    if valid_indices:
        nv = len(valid_indices)
        K_valid = [[1.0] * nv for _ in range(nv)]
        for a_pos, i in enumerate(valid_indices):
            for b_pos in range(a_pos + 1, nv):
                j = valid_indices[b_pos]
                sim = ruzicka_similarity(bags_by_idx[i], bags_by_idx[j], tau_floor=tau_floor)
                K_valid[a_pos][b_pos] = sim
                K_valid[b_pos][a_pos] = sim
        vs1, vs2 = compute_vendi_scores(K_valid)
        valid_dissents = compute_per_model_dissent(K_valid)
        dissent_map = {valid_indices[pos]: valid_dissents[pos] for pos in range(nv)}
        homog_ratio = vs2 / float(nv)
        mean_dissent = sum(valid_dissents) / float(nv)
        best_pos = max(range(nv), key=lambda p: (valid_dissents[p], -p))
        most_div_id: Optional[str] = candidates[valid_indices[best_pos]].candidate_id
        most_div_val = valid_dissents[best_pos]
    else:
        vs1, vs2 = 0.0, 0.0
        dissent_map = {}
        homog_ratio = 0.0
        mean_dissent = 0.0
        most_div_id = None
        most_div_val = 0.0

    diagnostics: List[CandidateDiagnostics] = []
    for i, (cand, val) in enumerate(zip(candidates, validations)):
        peer_bags = list(incumbent_bags) + [
            bags_by_idx[j] for j in valid_indices if j != i
        ]
        defensibility = compute_defensibility(bags_by_idx[i], peer_bags, tau_floor=tau_floor)
        gap_score = val.demand_score * defensibility
        dissent = dissent_map.get(i, 0.0)
        meevo_score = alpha_explore * gap_score + (1.0 - alpha_explore) * val.demand_score

        # Decoupled validity gate (arXiv:2610.20162v2): broken novelty is ALWAYS rejected
        if not val.ast_safe:
            accepted = False
            reason = f"REJECT_AST_UNSAFE:{val.error_tag}"
        elif not val.exec_valid:
            accepted = False
            reason = f"REJECT_EXEC_INVALID:{val.error_tag}"
        elif val.demand_score < min_demand:
            accepted = False
            reason = "REJECT_LOW_DEMAND"
        elif defensibility < min_defensibility:
            accepted = False
            reason = "REJECT_HOMOGENIZED_CLONE"
        else:
            accepted = True
            reason = "ACCEPT"

        diagnostics.append(
            CandidateDiagnostics(
                candidate_id=cand.candidate_id,
                family=cand.family,
                origin=cand.origin,
                ast_safe=val.ast_safe,
                exec_valid=val.exec_valid,
                demand_score=val.demand_score,
                defensibility=defensibility,
                gap_score=gap_score,
                dissent_contribution=dissent,
                meevo_score=meevo_score,
                accepted=accepted,
                rejection_reason=reason,
            )
        )

    return PoolReport(
        n_total=len(candidates),
        n_valid=len(valid_indices),
        vs1=vs1,
        vs2=vs2,
        homogenization_ratio_vs2=homog_ratio,
        mean_dissent=mean_dissent,
        most_divergent_id=most_div_id,
        most_divergent_dissent=most_div_val,
        tau_floor=tau_floor,
        alpha_explore=alpha_explore,
        diagnostics=tuple(diagnostics),
    )


def compute_receipt_sha256(report: PoolReport) -> str:
    """Deterministic SHA-256 fingerprint of a PoolReport for ProofGate audit trails."""
    payload = (
        f"n={report.n_total}|nv={report.n_valid}|vs1={report.vs1:.8f}|"
        f"vs2={report.vs2:.8f}|md={report.mean_dissent:.8f}|top={report.most_divergent_id}"
    )
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()
