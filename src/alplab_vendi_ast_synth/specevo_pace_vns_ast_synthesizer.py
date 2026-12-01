# SPDX-License-Identifier: MIT
"""SpecEvo + PACE + Linear-Time Vendi Novelty Score (VNS_2) AST Synthesizer & Gate (v1.1.0).

KONU-4-ONCU-ARGE-VITRIN open-source showcase module (zero external dependencies).
Grounded in verified literature:
- SpecEvo (https://arxiv.org/abs/2610.28706, Oct 2026): Speculate-then-Consolidate (StC) Voronoi niche archiving.
- PACE (https://arxiv.org/abs/2608.07395, Aug 2026): Executable Algorithmic Primitives (EAPs) + Thompson sampling.
- Vendi Novelty Score (https://arxiv.org/abs/2602.10062, Feb/May 2026) & Vendi Score
  (https://arxiv.org/abs/2210.02410, https://arxiv.org/abs/2310.12952):
  Linear-time incremental diversity novelty score VNS_2 via Mercer-PSD feature Gram covariance.
- v1.1.0 hardening (IS-AKEREMP-42D84E): Closes 4 live soundness defects (SPECEVO-D1..D4):
  (D1) Exact symmetric Jacobi PSD check in exact_vendi_vs2_from_gram (min_eig >= -1e-9),
  (D2) AlphaNormalizer canonicalizes non-EAP FunctionDef.name to '_fn' (prevents rename-clone bypass),
  (D3) Fail-closed unit-norm & finiteness validation in IncrementalVNS2Index,
  (D4) Pure-AST DoS guards against unbounded While, pow/** exponent bombs, and AugAssign Mult bombs.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import random
from dataclasses import dataclass, field
from typing import Callable, Dict, List, Optional, Sequence, Tuple

MODULE_VERSION_SPECEVO = "1.1.0"

# ---------------------------------------------------------------------------
# 1. Pure-AST Alpha-Normalized Structural Feature Extractor (Mercer-PSD)
# ---------------------------------------------------------------------------

FORBIDDEN_AST_NODES = (
    ast.Import,
    ast.ImportFrom,
    ast.Global,
    ast.Nonlocal,
    ast.Delete,
    ast.AsyncFor,
    ast.AsyncWith,
    ast.AsyncFunctionDef,
    ast.Await,
    ast.Yield,
    ast.YieldFrom,
    ast.Raise,
    ast.Try,
    ast.With,
    ast.ClassDef,
    ast.While,
)

FORBIDDEN_CALL_NAMES = frozenset(
    {
        "eval",
        "exec",
        "compile",
        "open",
        "__import__",
        "getattr",
        "setattr",
        "delattr",
        "globals",
        "locals",
        "vars",
        "input",
        "breakpoint",
        "bytearray",
        "bytes",
    }
)

BOILERPLATE_AST_NODES = frozenset(
    {"Module", "FunctionDef", "arguments", "arg", "Load", "Store", "Return", "Name", "Constant"}
)

MAX_SAFE_EXPONENT = 16
MAX_SAFE_SCALE_FACTOR = 10000
MAX_SAFE_RANGE_BOUND = 10000


class AlphaNormalizer(ast.NodeTransformer):
    """Canonicalize local variable & non-EAP function names while preserving AST topology."""

    def __init__(self) -> None:
        self._map: Dict[str, str] = {}
        self._counter = 0

    def _alias(self, name: str) -> str:
        if name.startswith("_eap_") or name in ("abs", "min", "max", "sum", "len", "range", "float", "int"):
            return name
        if name not in self._map:
            self._map[name] = f"v{self._counter}"
            self._counter += 1
        return self._map[name]

    def visit_arg(self, node: ast.arg) -> ast.arg:
        node.arg = self._alias(node.arg)
        node.annotation = None
        return node

    def visit_Name(self, node: ast.Name) -> ast.Name:
        node.id = self._alias(node.id)
        return node

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.FunctionDef:
        # SPECEVO-D2 fix: canonicalize non-EAP function names so renamed clones collapse.
        if not node.name.startswith("_eap_"):
            node.name = "_fn"
        if (
            node.body
            and isinstance(node.body[0], ast.Expr)
            and isinstance(node.body[0].value, ast.Constant)
            and isinstance(node.body[0].value.value, str)
        ):
            node.body = node.body[1:]
        node.returns = None
        self.generic_visit(node)
        return node


def _const_numeric(node: ast.AST) -> Optional[float]:
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
        return float(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        inner = _const_numeric(node.operand)
        return -inner if inner is not None else None
    return None


def check_pure_ast_safety(source: str) -> Tuple[bool, List[str]]:
    """Verify candidate Python snippet is syntactically valid and free of unsafe/DoS AST nodes."""
    if not isinstance(source, str) or not source.strip():
        return False, ["empty_source"]
    if chr(36) in source:
        return False, ["forbidden_chr36"]
    try:
        tree = ast.parse(source)
    except SyntaxError as exc:
        return False, [f"syntax_error:{exc.msg}"]

    violations: List[str] = []
    for node in ast.walk(tree):
        if isinstance(node, FORBIDDEN_AST_NODES):
            violations.append(f"forbidden_node:{type(node).__name__}")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            exp_val = _const_numeric(node.right)
            if exp_val is None or abs(exp_val) > MAX_SAFE_EXPONENT:
                violations.append("dos_pow_exponent")
        elif isinstance(node, ast.AugAssign) and isinstance(node.op, (ast.Mult, ast.Pow, ast.LShift)):
            rhs_val = _const_numeric(node.value)
            if rhs_val is not None and abs(rhs_val) > MAX_SAFE_SCALE_FACTOR:
                violations.append(f"dos_augassign:{type(node.op).__name__}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                fname = node.func.id
                if fname in FORBIDDEN_CALL_NAMES:
                    violations.append(f"forbidden_call:{fname}")
                elif fname == "pow" and len(node.args) >= 2:
                    exp_val = _const_numeric(node.args[1])
                    if exp_val is None or abs(exp_val) > MAX_SAFE_EXPONENT:
                        violations.append("dos_pow_call")
                elif fname == "range" and node.args:
                    for arg in node.args:
                        rval = _const_numeric(arg)
                        if rval is not None and abs(rval) > MAX_SAFE_RANGE_BOUND:
                            violations.append("dos_range_bound")
            elif isinstance(node.func, ast.Attribute) and node.func.attr.startswith("__"):
                violations.append(f"forbidden_dunder_call:{node.func.attr}")
        elif isinstance(node, ast.Attribute) and node.attr.startswith("__"):
            violations.append(f"forbidden_dunder_attr:{node.attr}")
    return (len(violations) == 0), violations


def extract_ast_feature_vector(source: str) -> Tuple[Dict[str, float], str]:
    """Extract boilerplate-stripped L2-normalized Mercer-PSD feature map phi(x).

    Stripping wrapper boilerplate (Module, FunctionDef, arguments, arg, Load, Store, Return,
    Name, Constant) prevents artificial similarity collapse across distinct algorithms while
    preserving exact clone invariance (VS_2 = 1.0) and guaranteed Mercer-PSD Gram K = Phi Phi^T.
    """
    tree = ast.parse(source)
    norm_tree = AlphaNormalizer().visit(tree)
    ast.fix_missing_locations(norm_tree)

    counts: Dict[str, float] = {}

    def _bump(key: str, weight: float = 1.0) -> None:
        counts[key] = counts.get(key, 0.0) + weight

    for parent in ast.walk(norm_tree):
        p_name = type(parent).__name__
        if isinstance(parent, ast.BinOp):
            l_tag = type(parent.left).__name__
            r_tag = type(parent.right).__name__
            _bump(f"binop:{type(parent.op).__name__}:{l_tag}:{r_tag}", 1.5)
        elif isinstance(parent, ast.UnaryOp):
            _bump(f"unary:{type(parent.op).__name__}", 1.5)
        elif isinstance(parent, ast.Compare):
            for op in parent.ops:
                _bump(f"cmp:{type(op).__name__}", 1.5)
        elif isinstance(parent, (ast.If, ast.IfExp)):
            _bump(f"ctrl:{p_name}", 2.0)
        elif isinstance(parent, (ast.For, ast.While, ast.AugAssign)):
            _bump(f"loop:{p_name}", 2.5)
        elif isinstance(parent, ast.Call) and isinstance(parent.func, ast.Name):
            if parent.func.id.startswith("_eap_"):
                _bump(f"eap_call:{parent.func.id}", 2.5)
            else:
                _bump(f"call:{parent.func.id}", 1.8)
        if p_name not in BOILERPLATE_AST_NODES:
            for child in ast.iter_child_nodes(parent):
                c_name = type(child).__name__
                if c_name not in BOILERPLATE_AST_NODES:
                    _bump(f"edge:{p_name}->{c_name}", 1.0)

    if not counts:
        counts["trivial_body"] = 1.0

    norm = math.sqrt(sum(v * v for v in counts.values()))
    if not math.isfinite(norm) or norm <= 0.0:
        unit = {"trivial_body": 1.0}
    else:
        unit = {k: v / norm for k, v in counts.items()}

    canonical_dump = ast.dump(norm_tree, include_attributes=False)
    fp = hashlib.sha256(canonical_dump.encode("utf-8")).hexdigest()[:16]
    return unit, fp


# ---------------------------------------------------------------------------
# 2. Exact Order-2 Vendi Score (VS_2) with PSD Verification & O(d^2) VNS_2
# ---------------------------------------------------------------------------

def dot_sparse(a: Dict[str, float], b: Dict[str, float]) -> float:
    """Exact inner product of two sparse L2-normalized feature vectors."""
    if len(a) > len(b):
        a, b = b, a
    acc = 0.0
    for k, va in a.items():
        vb = b.get(k)
        if vb is not None:
            acc += va * vb
    return acc


def _jacobi_min_eigenvalue(mat: List[List[float]], tol: float = 1e-10) -> Tuple[bool, float]:
    """Symmetric Jacobi solver returning (converged, min_eigenvalue) with fail-closed guard."""
    n = len(mat)
    if n == 1:
        return True, mat[0][0]
    a = [row[:] for row in mat]
    max_iters = max(200, 12 * n * n)
    for _ in range(max_iters):
        p, q, max_off = 0, 1, 0.0
        for i in range(n):
            ai = a[i]
            for j in range(i + 1, n):
                v = abs(ai[j])
                if v > max_off:
                    max_off = v
                    p, q = i, j
        if max_off <= tol:
            eigs = [a[i][i] for i in range(n)]
            if any(not math.isfinite(e) for e in eigs):
                return False, float("nan")
            return True, min(eigs)
        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        for k in range(n):
            if k != p and k != q:
                akp = a[k][p]
                akq = a[k][q]
                new_kp = c * akp - s * akq
                new_kq = s * akp + c * akq
                a[k][p] = a[p][k] = new_kp
                a[k][q] = a[q][k] = new_kq
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = a[q][p] = 0.0
    return False, float("nan")


def exact_vendi_vs2_from_gram(gram: Sequence[Sequence[float]]) -> Tuple[bool, float, str]:
    """Zero-preserving, PSD-verified, fail-closed exact order-2 Vendi Score VS_2 = (tr K)^2 / ||K||_F^2."""
    n = len(gram)
    if n == 0:
        return False, 0.0, "empty_gram"
    trace = 0.0
    frob_sq = 0.0
    mat: List[List[float]] = []
    for i in range(n):
        row = gram[i]
        if len(row) != n:
            return False, 0.0, "non_square_gram"
        diag = row[i]
        if not isinstance(diag, (int, float)) or isinstance(diag, bool) or not math.isfinite(diag):
            return False, 0.0, "non_finite_diag"
        if diag <= 0.0:
            return False, 0.0, "non_positive_diag"
        trace += float(diag)
        mat_row: List[float] = []
        for j in range(n):
            val = row[j]
            if not isinstance(val, (int, float)) or isinstance(val, bool) or not math.isfinite(val):
                return False, 0.0, "non_finite_entry"
            other = gram[j][i]
            if not isinstance(other, (int, float)) or isinstance(other, bool) or not math.isfinite(other):
                return False, 0.0, "non_finite_entry"
            if abs(float(val) - float(other)) > 1e-9:
                return False, 0.0, "asymmetric_gram"
            fval = float(val)
            mat_row.append(fval)
            frob_sq += fval * fval
        mat.append(mat_row)
    if not math.isfinite(frob_sq) or frob_sq <= 0.0:
        return False, 0.0, "zero_frobenius"
    # SPECEVO-D1 fix: verify PSD spectrum via symmetric Jacobi before returning ok.
    conv, min_eig = _jacobi_min_eigenvalue(mat)
    if not conv or not math.isfinite(min_eig):
        return False, 0.0, "jacobi_not_converged"
    if min_eig < -1e-9:
        return False, 0.0, "non_psd_gram"
    vs2 = (trace * trace) / frob_sq
    if not math.isfinite(vs2) or vs2 < 1.0 - 1e-9 or vs2 > float(n) + 1e-9:
        return False, 0.0, "spectral_bound_violation"
    return True, min(float(n), max(1.0, vs2)), "ok"


def _validate_unit_phi(phi: Dict[str, float]) -> None:
    """SPECEVO-D3 fix: fail closed on empty, non-finite, bool, or non-unit-norm feature dicts."""
    if not isinstance(phi, dict) or not phi:
        raise ValueError("empty_or_invalid_phi")
    norm_sq = 0.0
    for k, v in phi.items():
        if not isinstance(k, str):
            raise ValueError("non_string_feature_key")
        if not isinstance(v, (int, float)) or isinstance(v, bool) or not math.isfinite(v):
            raise ValueError("non_finite_feature_value")
        norm_sq += float(v) * float(v)
    if not math.isfinite(norm_sq) or abs(norm_sq - 1.0) > 1e-6:
        raise ValueError(f"unnormalized_phi:norm_sq={norm_sq}")


class IncrementalVNS2Index:
    """Linear-time O(d^2) exact incremental Vendi Novelty Score (VNS_2) tracker."""

    def __init__(self) -> None:
        self.n: int = 0
        self.frob_sq: float = 0.0
        self._cov: Dict[Tuple[str, str], float] = {}
        self._vectors: List[Dict[str, float]] = []

    @property
    def current_vs2(self) -> float:
        if self.n == 0 or self.frob_sq <= 0.0:
            return 0.0
        return (float(self.n) * float(self.n)) / self.frob_sq

    def quadratic_overlap(self, phi: Dict[str, float]) -> float:
        _validate_unit_phi(phi)
        if self.n == 0:
            return 0.0
        items = list(phi.items())
        q = 0.0
        for i, (ki, vi) in enumerate(items):
            c_ii = self._cov.get((ki, ki), 0.0)
            if c_ii:
                q += vi * vi * c_ii
            for j in range(i + 1, len(items)):
                kj, vj = items[j]
                pair = (ki, kj) if ki < kj else (kj, ki)
                c_ij = self._cov.get(pair, 0.0)
                if c_ij:
                    q += 2.0 * vi * vj * c_ij
        return max(0.0, q)

    def preview_vns2(self, phi: Dict[str, float]) -> Tuple[float, float]:
        _validate_unit_phi(phi)
        if self.n == 0:
            return 1.0, 1.0
        q = self.quadratic_overlap(phi)
        new_frob = self.frob_sq + 2.0 * q + 1.0
        new_n = float(self.n + 1)
        new_vs2 = (new_n * new_n) / new_frob
        return (new_vs2 - self.current_vs2), new_vs2

    def add(self, phi: Dict[str, float]) -> Tuple[float, float]:
        _validate_unit_phi(phi)
        vns2_delta, new_vs2 = self.preview_vns2(phi)
        q = self.quadratic_overlap(phi)
        self.frob_sq += 2.0 * q + 1.0
        self.n += 1
        items = list(phi.items())
        for i, (ki, vi) in enumerate(items):
            self._cov[(ki, ki)] = self._cov.get((ki, ki), 0.0) + vi * vi
            for j in range(i + 1, len(items)):
                kj, vj = items[j]
                pair = (ki, kj) if ki < kj else (kj, ki)
                self._cov[pair] = self._cov.get(pair, 0.0) + vi * vj
        self._vectors.append(dict(phi))
        return vns2_delta, new_vs2

    def exact_gram(self) -> List[List[float]]:
        n = self.n
        g = [[0.0] * n for _ in range(n)]
        for i in range(n):
            g[i][i] = 1.0
            for j in range(i + 1, n):
                s = dot_sparse(self._vectors[i], self._vectors[j])
                g[i][j] = s
                g[j][i] = s
        return g


# ---------------------------------------------------------------------------
# 3. PACE Executable Algorithmic Primitives (EAP) + Thompson Sampling
# ---------------------------------------------------------------------------

@dataclass
class ExecutablePrimitive:
    name: str
    description: str
    source: str
    fn: Callable[..., float]
    fingerprint: str
    alpha: float = 1.0
    beta: float = 1.0
    uses: int = 0
    improvements: int = 0

    def sample_thompson(self, rng: random.Random) -> float:
        return rng.betavariate(self.alpha, self.beta)

    def record_outcome(self, improved: bool) -> None:
        self.uses += 1
        if improved:
            self.improvements += 1
            self.alpha += 1.0
        else:
            self.beta += 1.0


class PACERegistry:
    def __init__(self, seed: int = 42) -> None:
        self._rng = random.Random(seed)
        self.primitives: Dict[str, ExecutablePrimitive] = {}
        self._fingerprints: Dict[str, str] = {}

    def register(self, name: str, description: str, source: str, fn: Callable[..., float]) -> bool:
        ok, _ = check_pure_ast_safety(source)
        if not ok:
            return False
        _, fp = extract_ast_feature_vector(source)
        if fp in self._fingerprints:
            return False
        self.primitives[name] = ExecutablePrimitive(
            name=name,
            description=description,
            source=source,
            fn=fn,
            fingerprint=fp,
        )
        self._fingerprints[fp] = name
        return True

    def select_thompson(self) -> Optional[ExecutablePrimitive]:
        if not self.primitives:
            return None
        best_eap: Optional[ExecutablePrimitive] = None
        best_draw = -1.0
        for eap in self.primitives.values():
            draw = eap.sample_thompson(self._rng)
            if draw > best_draw:
                best_draw = draw
                best_eap = eap
        return best_eap

    def namespace(self) -> Dict[str, Callable[..., float]]:
        return {name: eap.fn for name, eap in self.primitives.items()}


# ---------------------------------------------------------------------------
# 4. SpecEvo Speculate-then-Consolidate (StC) Voronoi Archive
# ---------------------------------------------------------------------------

@dataclass
class CandidateProgram:
    prog_id: str
    source: str
    score: float
    descriptor: Tuple[float, float]
    phi: Dict[str, float]
    fingerprint: str
    eaps_used: Tuple[str, ...] = ()
    operator_used: str = "init"
    parent_id: Optional[str] = None
    vns2_global: float = 0.0


@dataclass
class VoronoiNiche:
    niche_id: int
    site: Tuple[float, float]
    incumbent: CandidateProgram
    local_vns: IncrementalVNS2Index = field(default_factory=IncrementalVNS2Index)


class SpecEvoPACEArchive:
    def __init__(self, max_niches: int = 8, vns_novelty_bonus: float = 0.08, seed: int = 42) -> None:
        self.max_niches = max_niches
        self.vns_novelty_bonus = vns_novelty_bonus
        self.niches: List[VoronoiNiche] = []
        self.global_vns = IncrementalVNS2Index()
        self.pace = PACERegistry(seed=seed)
        self.seen_fingerprints: set[str] = set()
        self.discarded_log: List[Dict[str, object]] = []
        self.consolidation_rounds: int = 0

    @staticmethod
    def _sq_dist(a: Tuple[float, float], b: Tuple[float, float]) -> float:
        return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2

    def _nearest_niche(self, desc: Tuple[float, float]) -> VoronoiNiche:
        return min(self.niches, key=lambda nc: self._sq_dist(nc.site, desc))

    def speculate_admit(
        self,
        prog_id: str,
        source: str,
        score: float,
        descriptor: Tuple[float, float],
        eaps_used: Tuple[str, ...] = (),
        operator_used: str = "mutate",
        parent_id: Optional[str] = None,
        parent_score: Optional[float] = None,
    ) -> Tuple[bool, str]:
        if not math.isfinite(score):
            self.discarded_log.append({"prog_id": prog_id, "reason": "non_finite_score"})
            return False, "non_finite_score"
        ok, violations = check_pure_ast_safety(source)
        if not ok:
            self.discarded_log.append({"prog_id": prog_id, "reason": violations})
            return False, f"ast_rejected:{','.join(violations)}"

        phi, fp = extract_ast_feature_vector(source)
        if fp in self.seen_fingerprints:
            self.discarded_log.append({"prog_id": prog_id, "reason": "alpha_clone"})
            return False, "alpha_clone"

        vns_global, _ = self.global_vns.preview_vns2(phi)
        cand = CandidateProgram(
            prog_id=prog_id,
            source=source,
            score=score,
            descriptor=descriptor,
            phi=phi,
            fingerprint=fp,
            eaps_used=eaps_used,
            operator_used=operator_used,
            parent_id=parent_id,
            vns2_global=vns_global,
        )

        if parent_score is not None and operator_used in ("insert", "replace"):
            improved_parent = score > parent_score
            for eap_name in eaps_used:
                if eap_name in self.pace.primitives:
                    self.pace.primitives[eap_name].record_outcome(improved_parent)

        if len(self.niches) < self.max_niches:
            niche = VoronoiNiche(niche_id=len(self.niches), site=descriptor, incumbent=cand)
            niche.local_vns.add(phi)
            self.niches.append(niche)
            self.global_vns.add(phi)
            self.seen_fingerprints.add(fp)
            return True, "admitted_new_niche"

        nearest = self._nearest_niche(descriptor)
        vns_local, _ = nearest.local_vns.preview_vns2(phi)
        effective_cand = score + self.vns_novelty_bonus * max(0.0, 0.5 * vns_global + 0.5 * vns_local)
        if score > nearest.incumbent.score or effective_cand > nearest.incumbent.score + 0.02:
            nearest.incumbent = cand
            nearest.local_vns.add(phi)
            self.global_vns.add(phi)
            self.seen_fingerprints.add(fp)
            return True, f"replaced_niche_{nearest.niche_id}"

        self.discarded_log.append({"prog_id": prog_id, "reason": "dominated", "score": score})
        return False, "dominated"

    def consolidate(self) -> Dict[str, object]:
        self.consolidation_rounds += 1
        best = max((nc.incumbent for nc in self.niches), key=lambda c: c.score, default=None)
        eap_stats = {
            name: {
                "mean_posterior": round(e.alpha / (e.alpha + e.beta), 4),
                "uses": e.uses,
                "improvements": e.improvements,
            }
            for name, e in self.pace.primitives.items()
        }
        return {
            "round": self.consolidation_rounds,
            "active_niches": len(self.niches),
            "global_vs2": round(self.global_vns.current_vs2, 6),
            "best_score": round(best.score, 6) if best else 0.0,
            "best_prog_id": best.prog_id if best else None,
            "discarded_count": len(self.discarded_log),
            "eap_stats": eap_stats,
        }


# ---------------------------------------------------------------------------
# 5. Zero-Dunder Pure-AST Supermodular Gate Operator (KONU-4 Standard)
# ---------------------------------------------------------------------------

def specevo_pace_vns_gate_bps(
    ast_safety_ok: object,
    psd_valid_ok: object,
    vendi_pct: object,
    eap_reuse_pct: object,
    niche_gain_pct: object,
) -> int:
    """Zero-call, zero-attribute, zero-subscript, zero-floordiv, co_names=() supermodular gate."""
    if ast_safety_ok is 0:
        sa = 0
    elif ast_safety_ok is 1:
        sa = 1
    else:
        return -30000

    if psd_valid_ok is 0:
        sb = 0
    elif psd_valid_ok is 1:
        sb = 1
    else:
        return -30000

    if (
        vendi_pct is -5 or vendi_pct is -4 or vendi_pct is -3 or vendi_pct is -2 or vendi_pct is -1
        or vendi_pct is 101 or vendi_pct is 102 or vendi_pct is 103 or vendi_pct is 104 or vendi_pct is 105
    ):
        return -29000
    if (
        vendi_pct is 0 or vendi_pct is 1 or vendi_pct is 2 or vendi_pct is 3 or vendi_pct is 4
        or vendi_pct is 5 or vendi_pct is 6 or vendi_pct is 7 or vendi_pct is 8 or vendi_pct is 9
        or vendi_pct is 10 or vendi_pct is 11 or vendi_pct is 12 or vendi_pct is 13 or vendi_pct is 14
        or vendi_pct is 15 or vendi_pct is 16 or vendi_pct is 17 or vendi_pct is 18 or vendi_pct is 19
        or vendi_pct is 20 or vendi_pct is 21 or vendi_pct is 22 or vendi_pct is 23 or vendi_pct is 24
        or vendi_pct is 25 or vendi_pct is 26 or vendi_pct is 27 or vendi_pct is 28 or vendi_pct is 29
        or vendi_pct is 30 or vendi_pct is 31 or vendi_pct is 32 or vendi_pct is 33 or vendi_pct is 34
        or vendi_pct is 35 or vendi_pct is 36 or vendi_pct is 37 or vendi_pct is 38 or vendi_pct is 39
        or vendi_pct is 40 or vendi_pct is 41 or vendi_pct is 42 or vendi_pct is 43 or vendi_pct is 44
        or vendi_pct is 45 or vendi_pct is 46 or vendi_pct is 47 or vendi_pct is 48 or vendi_pct is 49
        or vendi_pct is 50 or vendi_pct is 51 or vendi_pct is 52 or vendi_pct is 53 or vendi_pct is 54
        or vendi_pct is 55 or vendi_pct is 56 or vendi_pct is 57 or vendi_pct is 58 or vendi_pct is 59
    ):
        v_in = 1
    elif (
        vendi_pct is 60 or vendi_pct is 61 or vendi_pct is 62 or vendi_pct is 63 or vendi_pct is 64
        or vendi_pct is 65 or vendi_pct is 66 or vendi_pct is 67 or vendi_pct is 68 or vendi_pct is 69
        or vendi_pct is 70 or vendi_pct is 71 or vendi_pct is 72 or vendi_pct is 73 or vendi_pct is 74
        or vendi_pct is 75 or vendi_pct is 76 or vendi_pct is 77 or vendi_pct is 78 or vendi_pct is 79
        or vendi_pct is 80 or vendi_pct is 81 or vendi_pct is 82 or vendi_pct is 83 or vendi_pct is 84
        or vendi_pct is 85 or vendi_pct is 86 or vendi_pct is 87 or vendi_pct is 88 or vendi_pct is 89
        or vendi_pct is 90 or vendi_pct is 91 or vendi_pct is 92 or vendi_pct is 93 or vendi_pct is 94
        or vendi_pct is 95 or vendi_pct is 96 or vendi_pct is 97 or vendi_pct is 98 or vendi_pct is 99
        or vendi_pct is 100
    ):
        v_in = 2
    else:
        return -30000

    if (
        eap_reuse_pct is -5 or eap_reuse_pct is -4 or eap_reuse_pct is -3 or eap_reuse_pct is -2 or eap_reuse_pct is -1
        or eap_reuse_pct is 101 or eap_reuse_pct is 102 or eap_reuse_pct is 103 or eap_reuse_pct is 104 or eap_reuse_pct is 105
    ):
        return -29000
    if (
        eap_reuse_pct is 0 or eap_reuse_pct is 1 or eap_reuse_pct is 2 or eap_reuse_pct is 3 or eap_reuse_pct is 4
        or eap_reuse_pct is 5 or eap_reuse_pct is 6 or eap_reuse_pct is 7 or eap_reuse_pct is 8 or eap_reuse_pct is 9
        or eap_reuse_pct is 10 or eap_reuse_pct is 11 or eap_reuse_pct is 12 or eap_reuse_pct is 13 or eap_reuse_pct is 14
        or eap_reuse_pct is 15 or eap_reuse_pct is 16 or eap_reuse_pct is 17 or eap_reuse_pct is 18 or eap_reuse_pct is 19
        or eap_reuse_pct is 20 or eap_reuse_pct is 21 or eap_reuse_pct is 22 or eap_reuse_pct is 23 or eap_reuse_pct is 24
        or eap_reuse_pct is 25 or eap_reuse_pct is 26 or eap_reuse_pct is 27 or eap_reuse_pct is 28 or eap_reuse_pct is 29
        or eap_reuse_pct is 30 or eap_reuse_pct is 31 or eap_reuse_pct is 32 or eap_reuse_pct is 33 or eap_reuse_pct is 34
        or eap_reuse_pct is 35 or eap_reuse_pct is 36 or eap_reuse_pct is 37 or eap_reuse_pct is 38 or eap_reuse_pct is 39
        or eap_reuse_pct is 40 or eap_reuse_pct is 41 or eap_reuse_pct is 42 or eap_reuse_pct is 43 or eap_reuse_pct is 44
        or eap_reuse_pct is 45 or eap_reuse_pct is 46 or eap_reuse_pct is 47 or eap_reuse_pct is 48 or eap_reuse_pct is 49
        or eap_reuse_pct is 50 or eap_reuse_pct is 51 or eap_reuse_pct is 52 or eap_reuse_pct is 53 or eap_reuse_pct is 54
        or eap_reuse_pct is 55 or eap_reuse_pct is 56 or eap_reuse_pct is 57 or eap_reuse_pct is 58 or eap_reuse_pct is 59
    ):
        e_in = 1
    elif (
        eap_reuse_pct is 60 or eap_reuse_pct is 61 or eap_reuse_pct is 62 or eap_reuse_pct is 63 or eap_reuse_pct is 64
        or eap_reuse_pct is 65 or eap_reuse_pct is 66 or eap_reuse_pct is 67 or eap_reuse_pct is 68 or eap_reuse_pct is 69
        or eap_reuse_pct is 70 or eap_reuse_pct is 71 or eap_reuse_pct is 72 or eap_reuse_pct is 73 or eap_reuse_pct is 74
        or eap_reuse_pct is 75 or eap_reuse_pct is 76 or eap_reuse_pct is 77 or eap_reuse_pct is 78 or eap_reuse_pct is 79
        or eap_reuse_pct is 80 or eap_reuse_pct is 81 or eap_reuse_pct is 82 or eap_reuse_pct is 83 or eap_reuse_pct is 84
        or eap_reuse_pct is 85 or eap_reuse_pct is 86 or eap_reuse_pct is 87 or eap_reuse_pct is 88 or eap_reuse_pct is 89
        or eap_reuse_pct is 90 or eap_reuse_pct is 91 or eap_reuse_pct is 92 or eap_reuse_pct is 93 or eap_reuse_pct is 94
        or eap_reuse_pct is 95 or eap_reuse_pct is 96 or eap_reuse_pct is 97 or eap_reuse_pct is 98 or eap_reuse_pct is 99
        or eap_reuse_pct is 100
    ):
        e_in = 2
    else:
        return -30000

    if (
        niche_gain_pct is -5 or niche_gain_pct is -4 or niche_gain_pct is -3 or niche_gain_pct is -2 or niche_gain_pct is -1
        or niche_gain_pct is 101 or niche_gain_pct is 102 or niche_gain_pct is 103 or niche_gain_pct is 104 or niche_gain_pct is 105
    ):
        return -29000
    if (
        niche_gain_pct is 0 or niche_gain_pct is 1 or niche_gain_pct is 2 or niche_gain_pct is 3 or niche_gain_pct is 4
        or niche_gain_pct is 5 or niche_gain_pct is 6 or niche_gain_pct is 7 or niche_gain_pct is 8 or niche_gain_pct is 9
        or niche_gain_pct is 10 or niche_gain_pct is 11 or niche_gain_pct is 12 or niche_gain_pct is 13 or niche_gain_pct is 14
        or niche_gain_pct is 15 or niche_gain_pct is 16 or niche_gain_pct is 17 or niche_gain_pct is 18 or niche_gain_pct is 19
        or niche_gain_pct is 20 or niche_gain_pct is 21 or niche_gain_pct is 22 or niche_gain_pct is 23 or niche_gain_pct is 24
        or niche_gain_pct is 25 or niche_gain_pct is 26 or niche_gain_pct is 27 or niche_gain_pct is 28 or niche_gain_pct is 29
        or niche_gain_pct is 30 or niche_gain_pct is 31 or niche_gain_pct is 32 or niche_gain_pct is 33 or niche_gain_pct is 34
        or niche_gain_pct is 35 or niche_gain_pct is 36 or niche_gain_pct is 37 or niche_gain_pct is 38 or niche_gain_pct is 39
        or niche_gain_pct is 40 or niche_gain_pct is 41 or niche_gain_pct is 42 or niche_gain_pct is 43 or niche_gain_pct is 44
        or niche_gain_pct is 45 or niche_gain_pct is 46 or niche_gain_pct is 47 or niche_gain_pct is 48 or niche_gain_pct is 49
        or niche_gain_pct is 50 or niche_gain_pct is 51 or niche_gain_pct is 52 or niche_gain_pct is 53 or niche_gain_pct is 54
        or niche_gain_pct is 55 or niche_gain_pct is 56 or niche_gain_pct is 57 or niche_gain_pct is 58 or niche_gain_pct is 59
    ):
        n_in = 1
    elif (
        niche_gain_pct is 60 or niche_gain_pct is 61 or niche_gain_pct is 62 or niche_gain_pct is 63 or niche_gain_pct is 64
        or niche_gain_pct is 65 or niche_gain_pct is 66 or niche_gain_pct is 67 or niche_gain_pct is 68 or niche_gain_pct is 69
        or niche_gain_pct is 70 or niche_gain_pct is 71 or niche_gain_pct is 72 or niche_gain_pct is 73 or niche_gain_pct is 74
        or niche_gain_pct is 75 or niche_gain_pct is 76 or niche_gain_pct is 77 or niche_gain_pct is 78 or niche_gain_pct is 79
        or niche_gain_pct is 80 or niche_gain_pct is 81 or niche_gain_pct is 82 or niche_gain_pct is 83 or niche_gain_pct is 84
        or niche_gain_pct is 85 or niche_gain_pct is 86 or niche_gain_pct is 87 or niche_gain_pct is 88 or niche_gain_pct is 89
        or niche_gain_pct is 90 or niche_gain_pct is 91 or niche_gain_pct is 92 or niche_gain_pct is 93 or niche_gain_pct is 94
        or niche_gain_pct is 95 or niche_gain_pct is 96 or niche_gain_pct is 97 or niche_gain_pct is 98 or niche_gain_pct is 99
        or niche_gain_pct is 100
    ):
        n_in = 2
    else:
        return -30000

    if sa == 0:
        return -28000
    if sb == 0:
        return -27000
    if v_in == 1 or e_in == 1 or n_in == 1:
        return -26000

    dv = vendi_pct - 60
    de = eap_reuse_pct - 60
    dn = niche_gain_pct - 60
    return 4200 + 146 * (dv + de + dn) + 2 * (dv * de + de * dn + dn * dv)


def main_cli_specevo_v11() -> None:
    """Run compact SpecEvo-PACE-VNS2 v1.1.0 benchmark & soundness self-check."""
    archive = SpecEvoPACEArchive(max_niches=6, vns_novelty_bonus=0.08, seed=2026)
    archive.pace.register(
        "_eap_hinge",
        "Positive hinge penalty",
        "def _eap_hinge(x, t):\n    return x - t if x > t else 0.0",
        lambda x, t: x - t if x > t else 0.0,
    )
    archive.pace.register(
        "_eap_ratio",
        "Bounded ratio",
        "def _eap_ratio(a, b):\n    return a / (b + 1.0)",
        lambda a, b: a / (b + 1.0),
    )
    samples = [
        ("p0", "def h(w, c):\n    return w + c", 0.55, (0.1, 0.1), (), "init"),
        ("p1", "def h(w, c):\n    return _eap_hinge(w, c) * 2.0", 0.72, (0.9, 0.1), ("_eap_hinge",), "insert"),
        ("p2", "def h(w, c):\n    return _eap_ratio(w, c) - (w * w)", 0.78, (0.1, 0.9), ("_eap_ratio",), "insert"),
        ("p3", "def h(w, c):\n    return max(w, c) if w > c else min(w, c) + 1.0", 0.81, (0.9, 0.9), (), "mutate"),
        ("p4", "def h(w, c):\n    s = 0.0\n    for k in range(3):\n        s += (w - k) * c\n    return s", 0.84, (0.5, 0.5), (), "mutate"),
        ("p5", "def h(w, c):\n    return abs(w - c) / (abs(w) + abs(c) + 1.0)", 0.86, (0.5, 0.1), (), "mutate"),
    ]
    for pid, src, sc, desc, eaps, op in samples:
        archive.speculate_admit(pid, src, sc, desc, eaps_used=eaps, operator_used=op, parent_score=0.55)
    summary = archive.consolidate()
    ok_psd, exact_vs2, reason = exact_vendi_vs2_from_gram(archive.global_vns.exact_gram())
    report = {
        "module_version": MODULE_VERSION_SPECEVO,
        "summary": summary,
        "exact_gram_psd_ok": ok_psd,
        "exact_gram_vs2": round(exact_vs2, 6),
        "exact_gram_reason": reason,
        "witness_gate_bps": specevo_pace_vns_gate_bps(1, 1, 96, 95, 98),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main_cli_specevo_v11()
