# SPDX-License-Identifier: MIT
"""Semantic-Axis Constrained CreativeDC + Incumbent-as-Ingredient AST Synthesizer & Vendi Gate (v8.1).

Unifies:
- Krell, Ma, Zuba & Yearwood (2026-12-03), "Diversity Is Measured, Not Assumed"
  (arXiv:2612.04967v1): pairwise semantic-axis coverage (C_2) and explicit diversity auditing.
- Friedman & Dieng (2023), "The Vendi Score: A Diversity Evaluation Metric for Machine Learning"
  (arXiv:2210.02410) & Pasarkar & Dieng (2023), Cousins of the Vendi Score (VS_1, VS_2).
- Nguyen, Singla et al. (2026), CreativeDC (arXiv:2512.23601) + Incumbent-as-Ingredient (IAI)
  AST operator synthesis.

Zero external dependencies (Python standard library only).
All currency references use USD only (zero ASCII-36 characters).
"""

from __future__ import annotations

import ast
import dataclasses
import hashlib
import itertools
import math
import random
from typing import Callable, Dict, List, Optional, Sequence, Set, Tuple

MODULE_VERSION_V81 = "8.1.0"
PACKAGE_CODE_V81 = "KOMUTAN-DALGA-20261205-16-fsporkulubu9"
TOPIC_CODE_V81 = "KONU-4-ONCU-ARGE-VITRIN"

SEMANTIC_AXES_V81: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("algebraic_family", ("affine_ring", "bitwise_galois", "polynomial_chebyshev")),
    ("arity_shape", ("unary_chain", "binary_balanced", "ternary_fused")),
    ("control_mode", ("branchless_straight", "guarded_ifexp", "clamped_saturating")),
    ("invariant_class", ("parity_preserving", "mod_pow2_bounded", "monotone_nonneg")),
    ("rewrite_polarity", ("incumbent_preserved", "dual_complement", "residual_delta")),
)

AXIS_NAMES_V81: Tuple[str, ...] = tuple(name for name, _ in SEMANTIC_AXES_V81)
AXIS_DOMAINS_V81: Dict[str, Tuple[str, ...]] = {name: vals for name, vals in SEMANTIC_AXES_V81}


# ---------------------------------------------------------------------------
# Pure-AST Zero-Global Integer Basis-Point Acceptance Gate (co_names == ())
# ---------------------------------------------------------------------------

def semantic_axis_vendi_gate_bps(
    vendi_bps: int,
    coverage_bps: int,
    soundness_bps: int,
    open_pr: int,
) -> int:
    """Pure-AST fail-closed integer gate in [0, 10000] bps with co_names == ().

    Returns:
    - -35000 if any argument is bool.
    - -31000 if any argument is float, NaN, inf, non-int, or outside [0, 10000].
    - 0 if open_pr > 0 or soundness_bps < 10000 or coverage_bps < 7500.
    - Monotone integer in [5000, 10000] bps otherwise.
    """
    if (
        vendi_bps is True
        or vendi_bps is False
        or coverage_bps is True
        or coverage_bps is False
        or soundness_bps is True
        or soundness_bps is False
        or open_pr is True
        or open_pr is False
    ):
        return -35000
    zero = 0
    if (
        vendi_bps != vendi_bps
        or not ((vendi_bps - vendi_bps) is zero)
        or vendi_bps < 0
        or vendi_bps > 10000
        or coverage_bps != coverage_bps
        or not ((coverage_bps - coverage_bps) is zero)
        or coverage_bps < 0
        or coverage_bps > 10000
        or soundness_bps != soundness_bps
        or not ((soundness_bps - soundness_bps) is zero)
        or soundness_bps < 0
        or soundness_bps > 10000
        or open_pr != open_pr
        or not ((open_pr - open_pr) is zero)
        or open_pr < 0
        or open_pr > 10000
    ):
        return -31000
    if open_pr > 0 or soundness_bps < 10000 or coverage_bps < 7500:
        return 0
    return (20 * soundness_bps + 40 * coverage_bps + 40 * vendi_bps) // 100


GATE_SOURCE_V81 = (
    "def semantic_axis_vendi_gate_bps(\n"
    "    vendi_bps: int,\n"
    "    coverage_bps: int,\n"
    "    soundness_bps: int,\n"
    "    open_pr: int,\n"
    ") -> int:\n"
    "    if (\n"
    "        vendi_bps is True\n"
    "        or vendi_bps is False\n"
    "        or coverage_bps is True\n"
    "        or coverage_bps is False\n"
    "        or soundness_bps is True\n"
    "        or soundness_bps is False\n"
    "        or open_pr is True\n"
    "        or open_pr is False\n"
    "    ):\n"
    "        return -35000\n"
    "    zero = 0\n"
    "    if (\n"
    "        vendi_bps != vendi_bps\n"
    "        or not ((vendi_bps - vendi_bps) is zero)\n"
    "        or vendi_bps < 0\n"
    "        or vendi_bps > 10000\n"
    "        or coverage_bps != coverage_bps\n"
    "        or not ((coverage_bps - coverage_bps) is zero)\n"
    "        or coverage_bps < 0\n"
    "        or coverage_bps > 10000\n"
    "        or soundness_bps != soundness_bps\n"
    "        or not ((soundness_bps - soundness_bps) is zero)\n"
    "        or soundness_bps < 0\n"
    "        or soundness_bps > 10000\n"
    "        or open_pr != open_pr\n"
    "        or not ((open_pr - open_pr) is zero)\n"
    "        or open_pr < 0\n"
    "        or open_pr > 10000\n"
    "    ):\n"
    "        return -31000\n"
    "    if open_pr > 0 or soundness_bps < 10000 or coverage_bps < 7500:\n"
    "        return 0\n"
    "    return (20 * soundness_bps + 40 * coverage_bps + 40 * vendi_bps) // 100\n"
)


def verify_pure_ast_gate_v81() -> Dict[str, object]:
    """Audits Pure-AST zero-global/zero-call/zero-dunder properties and chr(36) == 0."""
    co_names = semantic_axis_vendi_gate_bps.__code__.co_names
    tree = ast.parse(GATE_SOURCE_V81)
    forbidden_nodes = (
        ast.Import,
        ast.ImportFrom,
        ast.Global,
        ast.Nonlocal,
        ast.Attribute,
        ast.Call,
        ast.Subscript,
        ast.Try,
    )
    has_forbidden = any(isinstance(n, forbidden_nodes) for n in ast.walk(tree))
    has_dunder = "__" in GATE_SOURCE_V81
    chr36_count = GATE_SOURCE_V81.count(chr(36))
    return {
        "co_names_empty": co_names == (),
        "co_names": co_names,
        "has_forbidden_ast_nodes": has_forbidden,
        "has_dunder_names": has_dunder,
        "chr36_count": chr36_count,
        "pure_ast_valid": (
            co_names == ()
            and not has_forbidden
            and not has_dunder
            and chr36_count == 0
        ),
    }


def _reference_gate_oracle_v81(
    vendi_bps: object,
    coverage_bps: object,
    soundness_bps: object,
    open_pr: object,
) -> int:
    params = (vendi_bps, coverage_bps, soundness_bps, open_pr)
    if any(type(p) is bool for p in params):
        return -35000
    for p in params:
        if type(p) is not int or p < 0 or p > 10000:
            return -31000
    assert isinstance(vendi_bps, int) and isinstance(coverage_bps, int)
    assert isinstance(soundness_bps, int) and isinstance(open_pr, int)
    if open_pr > 0 or soundness_bps < 10000 or coverage_bps < 7500:
        return 0
    return (20 * soundness_bps + 40 * coverage_bps + 40 * vendi_bps) // 100


def run_gate_fuzz_v81(seed: int = 20261205) -> Dict[str, object]:
    """Runs 25,000 deterministic adversarial, boundary, and monotonicity gate checks."""
    rng = random.Random(seed)
    boundary_atoms: Tuple[object, ...] = (
        True,
        False,
        float("nan"),
        float("inf"),
        float("-inf"),
        -0.0,
        0.0,
        0.5,
        7499.9,
        7500.0,
        10000.0,
        1 + 0j,
        -(10**30),
        -35000,
        -31000,
        -1,
        0,
        1,
        5000,
        7499,
        7500,
        9999,
        10000,
        10001,
        10**30,
    )
    mismatches = 0
    mono_violations = 0
    total_cases = 0
    regime_counts: Dict[str, int] = {
        "bool_reject": 0,
        "type_or_range_reject": 0,
        "fail_closed_zero": 0,
        "active": 0,
    }

    for _ in range(10000):
        vec = [rng.choice(boundary_atoms) for _ in range(4)]
        got = semantic_axis_vendi_gate_bps(*vec)  # type: ignore[arg-type]
        exp = _reference_gate_oracle_v81(*vec)
        if type(got) is not int or got != exp:
            mismatches += 1
        if got == -35000:
            regime_counts["bool_reject"] += 1
        elif got == -31000:
            regime_counts["type_or_range_reject"] += 1
        elif got == 0:
            regime_counts["fail_closed_zero"] += 1
        else:
            regime_counts["active"] += 1
        total_cases += 1

    for _ in range(5000):
        v1 = rng.randint(0, 10000)
        v2 = rng.randint(v1, 10000)
        c1 = rng.randint(7500, 10000)
        c2 = rng.randint(c1, 10000)
        low = semantic_axis_vendi_gate_bps(v1, c1, 10000, 0)
        high = semantic_axis_vendi_gate_bps(v2, c2, 10000, 0)
        if not (5000 <= low <= high <= 10000):
            mono_violations += 1
        if low != _reference_gate_oracle_v81(v1, c1, 10000, 0):
            mismatches += 1
        if high != _reference_gate_oracle_v81(v2, c2, 10000, 0):
            mismatches += 1
        regime_counts["active"] += 2
        total_cases += 2

    for _ in range(5000):
        v = rng.randint(0, 10000)
        c = rng.choice((0, 1, 7499, 7500, 8500, 10000, rng.randint(0, 10000)))
        s = rng.choice((0, 9999, 10000, rng.randint(0, 10000)))
        pr = rng.choice((0, 0, 1, 2, rng.randint(0, 10000)))
        got = semantic_axis_vendi_gate_bps(v, c, s, pr)
        exp = _reference_gate_oracle_v81(v, c, s, pr)
        if type(got) is not int or got != exp or not (0 <= got <= 10000):
            mismatches += 1
        if got == 0:
            regime_counts["fail_closed_zero"] += 1
        else:
            regime_counts["active"] += 1
        total_cases += 1

    return {
        "total_cases": total_cases,
        "mismatches": mismatches,
        "monotonicity_violations": mono_violations,
        "regime_counts": regime_counts,
    }


# ---------------------------------------------------------------------------
# 5-Axis Semantic AST Operator Synthesis (CreativeDC + Incumbent-as-Ingredient)
# ---------------------------------------------------------------------------

@dataclasses.dataclass(frozen=True)
class SemanticAxisSpec:
    algebraic_family: str
    arity_shape: str
    control_mode: str
    invariant_class: str
    rewrite_polarity: str

    def __post_init__(self) -> None:
        for name, val in zip(AXIS_NAMES_V81, self.as_tuple()):
            if val not in AXIS_DOMAINS_V81[name]:
                raise ValueError(f"Invalid value {val!r} for axis {name!r}")

    def as_tuple(self) -> Tuple[str, str, str, str, str]:
        return (
            self.algebraic_family,
            self.arity_shape,
            self.control_mode,
            self.invariant_class,
            self.rewrite_polarity,
        )


@dataclasses.dataclass(frozen=True)
class AstOperatorCandidateV81:
    cid: str
    strategy: str
    axes: SemanticAxisSpec
    expr_src: str
    ast_node_count: int


def enumerate_all_semantic_axis_specs_v81() -> Tuple[SemanticAxisSpec, ...]:
    """Enumerates all 3^5 = 243 valid 5-axis semantic specifications."""
    domains = [vals for _, vals in SEMANTIC_AXES_V81]
    return tuple(SemanticAxisSpec(*combo) for combo in itertools.product(*domains))


def _build_family_arity_core(algebraic_family: str, arity_shape: str) -> str:
    if algebraic_family == "affine_ring":
        if arity_shape == "unary_chain":
            return "((7 * x + 13) % 59)"
        if arity_shape == "binary_balanced":
            return "((5 * x + 3 * y + 11) % 61)"
        return "((3 * x + 5 * y + 7 * z + 1) % 53)"

    if algebraic_family == "bitwise_galois":
        if arity_shape == "unary_chain":
            return "((x ^ (x >> 2)) | ((x << 3) & 48))"
        if arity_shape == "binary_balanced":
            return "(((x ^ y) << 1) | ((x & y) >> 1))"
        return "((x & y) ^ (y & z) ^ (z | x))"

    # polynomial_chebyshev
    if arity_shape == "unary_chain":
        return "(((4 * ((x % 9) ** 3)) - (3 * (x % 9))) // 3)"
    if arity_shape == "binary_balanced":
        return "((((x % 11) ** 2) + ((y % 11) ** 2)) // 5)"
    return "((((x % 7) * (y % 7)) + ((z % 7) ** 2)) // 2)"


def _apply_incumbent_polarity(core_expr: str, rewrite_polarity: str) -> str:
    """Applies Incumbent-as-Ingredient (IAI) rewrite polarity around the base core."""
    if rewrite_polarity == "incumbent_preserved":
        # Preserves incumbent Gray-step ingredient additively
        return f"(({core_expr}) + ((x ^ (x >> 1)) & 15))"
    if rewrite_polarity == "dual_complement":
        # Unary bitwise complement dualization with incumbent y-ingredient
        return f"((~({core_expr})) ^ (y & 7))"
    # residual_delta: modular difference against incumbent linear witness
    return f"((({core_expr}) - (x % 17)) % 43)"


def _apply_control_mode(expr: str, control_mode: str) -> str:
    if control_mode == "branchless_straight":
        return expr
    if control_mode == "guarded_ifexp":
        return f"(({expr}) if ((x < y) and (z >= 0)) else ((z ^ 29) + (y & 7)))"
    # clamped_saturating
    return f"((47 - (y % 13)) if ((x == y) or (z < -128)) else ({expr}))"


def _apply_invariant_projection(expr: str, invariant_class: str) -> str:
    if invariant_class == "parity_preserving":
        return f"((({expr}) & 62) | (x & 1))"
    if invariant_class == "mod_pow2_bounded":
        return f"(({expr}) % 64)"
    # monotone_nonneg
    return f"((({expr}) & 31) + (x & 31) + 1)"


def synthesize_ast_operator_v81(axes: SemanticAxisSpec) -> str:
    """Synthesizes a canonical, valid Python AST expression for a 5-axis specification."""
    core = _build_family_arity_core(axes.algebraic_family, axes.arity_shape)
    pol = _apply_incumbent_polarity(core, axes.rewrite_polarity)
    ctrl = _apply_control_mode(pol, axes.control_mode)
    final_src = _apply_invariant_projection(ctrl, axes.invariant_class)
    tree = ast.parse(final_src, mode="eval")
    ast.fix_missing_locations(tree)
    return ast.unparse(tree)


def _count_ast_nodes(expr_src: str) -> int:
    return sum(1 for _ in ast.walk(ast.parse(expr_src, mode="eval").body))


def _compile_3arg_expr(expr_src: str) -> Callable[[int, int, int], int]:
    mod = ast.parse(f"def _op(x, y, z):\n    return {expr_src}\n")
    ns: Dict[str, object] = {}
    exec(compile(mod, "<semantic_axis_ast_v81>", "exec"), {}, ns)
    return ns["_op"]  # type: ignore[return-value]


def _check_invariant(invariant_class: str, x: int, out: int) -> bool:
    if invariant_class == "parity_preserving":
        return (out & 1) == (x & 1)
    if invariant_class == "mod_pow2_bounded":
        return 0 <= out < 64
    if invariant_class == "monotone_nonneg":
        return out >= (x & 31) and out >= 0
    return False


def build_soundness_inputs_v81(seed: int = 20261205, count: int = 128) -> Tuple[Tuple[int, int, int], ...]:
    rng = random.Random(seed)
    triples: List[Tuple[int, int, int]] = [
        (0, 0, 0),
        (1, 0, 0),
        (0, 1, 0),
        (0, 0, 1),
        (-1, -1, -1),
        (63, 63, 63),
        (31, 15, 7),
        (-64, 128, -255),
    ]
    while len(triples) < count:
        triples.append((rng.randint(-512, 512), rng.randint(-512, 512), rng.randint(-512, 512)))
    return tuple(triples)


def verify_cohort_soundness_v81(
    cohort: Sequence[AstOperatorCandidateV81],
    inputs: Optional[Sequence[Tuple[int, int, int]]] = None,
) -> Dict[str, int]:
    """Verifies every candidate AST against its declared invariant_class over test inputs."""
    pts = build_soundness_inputs_v81() if inputs is None else inputs
    total_checks = 0
    passed_checks = 0
    for cand in cohort:
        fn = _compile_3arg_expr(cand.expr_src)
        inv = cand.axes.invariant_class
        for x, y, z in pts:
            total_checks += 1
            out = fn(x, y, z)
            if type(out) is int and _check_invariant(inv, x, out):
                passed_checks += 1
    soundness_bps = (10000 * passed_checks) // total_checks if total_checks > 0 else 0
    return {
        "total_checks": total_checks,
        "passed_checks": passed_checks,
        "failed_checks": total_checks - passed_checks,
        "soundness_bps": soundness_bps,
    }


# ---------------------------------------------------------------------------
# Pairwise Semantic-Axis Coverage C_2 (0..10000 bps)
# ---------------------------------------------------------------------------

def compute_pairwise_axis_coverage_v81(specs: Sequence[SemanticAxisSpec]) -> Dict[str, object]:
    """Computes pairwise semantic-axis coverage C_2 in [0, 10000] bps.

    With 5 axes of cardinality 3 each, there are C(5, 2) = 10 axis pairs
    and 10 * 9 = 90 distinct pairwise cells.
    """
    total_cells = 0
    covered_cells = 0
    per_pair: Dict[str, Tuple[int, int]] = {}
    tuples = [s.as_tuple() for s in specs]
    for i in range(len(SEMANTIC_AXES_V81)):
        name_i, dom_i = SEMANTIC_AXES_V81[i]
        for j in range(i + 1, len(SEMANTIC_AXES_V81)):
            name_j, dom_j = SEMANTIC_AXES_V81[j]
            pair_total = len(dom_i) * len(dom_j)
            observed = {(t[i], t[j]) for t in tuples}
            pair_cov = len(observed)
            total_cells += pair_total
            covered_cells += pair_cov
            per_pair[f"{name_i}_x_{name_j}"] = (pair_cov, pair_total)
    c2_bps = (10000 * covered_cells) // total_cells if total_cells > 0 else 0
    c2_ratio = float(covered_cells) / float(total_cells) if total_cells > 0 else 0.0
    return {
        "covered_pairs": covered_cells,
        "total_pairs": total_cells,
        "c2_bps": c2_bps,
        "c2_ratio": c2_ratio,
        "per_pair_coverage": per_pair,
    }


# ---------------------------------------------------------------------------
# Weisfeiler-Lehman AST Kernel + Pure-Python Jacobi Eigensolver + Vendi Score
# ---------------------------------------------------------------------------

def _ast_node_base_label(node: ast.AST) -> str:
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return f"Const:{node.value}"
    if isinstance(node, ast.Name):
        return f"Var:{node.id}"
    if isinstance(node, ast.BinOp):
        return f"BinOp:{type(node.op).__name__}"
    if isinstance(node, ast.UnaryOp):
        return f"UnaryOp:{type(node.op).__name__}"
    if isinstance(node, ast.BoolOp):
        return f"BoolOp:{type(node.op).__name__}"
    if isinstance(node, ast.Compare):
        ops = ",".join(type(o).__name__ for o in node.ops)
        return f"Cmp:{ops}"
    return type(node).__name__


def wl_ast_feature_multiset_v81(expr_src: str, iterations: int = 3) -> Dict[str, int]:
    """Extracts Weisfeiler-Lehman (WL) subtree color histogram from a Python AST expression."""
    root = ast.parse(expr_src, mode="eval").body
    nodes: List[ast.AST] = []
    children: List[List[int]] = []
    parent: List[int] = []

    def _walk(node: ast.AST, par_idx: int) -> int:
        idx = len(nodes)
        nodes.append(node)
        children.append([])
        parent.append(par_idx)
        for child in ast.iter_child_nodes(node):
            if isinstance(child, (ast.operator, ast.unaryop, ast.boolop, ast.cmpop, ast.expr_context)):
                continue
            c_idx = _walk(child, idx)
            children[idx].append(c_idx)
        return idx

    _walk(root, -1)
    labels = [_ast_node_base_label(n) for n in nodes]
    hist: Dict[str, int] = {}
    for lbl in labels:
        key = f"0:{lbl}"
        hist[key] = hist.get(key, 0) + 1

    for step in range(1, iterations + 1):
        next_labels: List[str] = []
        for idx, cur_lbl in enumerate(labels):
            child_lbls = sorted(labels[c] for c in children[idx])
            par_lbl = labels[parent[idx]] if parent[idx] >= 0 else "ROOT"
            raw = f"{cur_lbl}|({','.join(child_lbls)})|^{par_lbl}"
            digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()[:16]
            next_labels.append(digest)
            key = f"{step}:{digest}"
            hist[key] = hist.get(key, 0) + 1
        labels = next_labels
    return hist


def build_wl_ast_kernel_v81(exprs: Sequence[str], iterations: int = 3) -> List[List[float]]:
    """Builds normalized cosine PSD Gram matrix over Weisfeiler-Lehman AST feature histograms."""
    feats = [wl_ast_feature_multiset_v81(e, iterations=iterations) for e in exprs]
    norms = [math.sqrt(sum(v * v for v in f.values())) for f in feats]
    n = len(exprs)
    kernel = [[0.0] * n for _ in range(n)]
    for i in range(n):
        kernel[i][i] = 1.0
        for j in range(i + 1, n):
            if norms[i] == 0.0 or norms[j] == 0.0:
                kij = 0.0
            else:
                dot = sum(vi * feats[j].get(k, 0) for k, vi in feats[i].items())
                kij = max(0.0, min(1.0, dot / (norms[i] * norms[j])))
            kernel[i][j] = kij
            kernel[j][i] = kij
    return kernel


def cyclic_jacobi_eigenvalues_v81(
    sym_matrix: Sequence[Sequence[float]],
    max_sweeps: int = 80,
    tol: float = 1e-13,
) -> List[float]:
    """Pure-Python cyclic Jacobi eigensolver for real symmetric matrices."""
    n = len(sym_matrix)
    if n == 0:
        return []
    a = [[float(sym_matrix[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        off_sq = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off_sq += a[p][q] * a[p][q]
        if math.sqrt(off_sq) <= tol:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) <= tol:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                if tau >= 0.0:
                    t = 1.0 / (tau + math.sqrt(1.0 + tau * tau))
                else:
                    t = -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp = a[k][p]
                        akq = a[k][q]
                        a[k][p] = c * akp - s * akq
                        a[p][k] = a[k][p]
                        a[k][q] = s * akp + c * akq
                        a[q][k] = a[k][q]
    return sorted((a[i][i] for i in range(n)), reverse=True)


def compute_vendi_scores_v81(kernel: Sequence[Sequence[float]]) -> Dict[str, float]:
    """Computes exact VS_1 (Shannon-entropy Vendi) and VS_2 (order-2 Vendi) via Jacobi eigenvalues."""
    n = len(kernel)
    if n == 0:
        raise ValueError("Kernel matrix must be non-empty.")
    eigs = cyclic_jacobi_eigenvalues_v81(kernel)
    min_eig = min(eigs)
    trace_val = sum(eigs)
    probs = [max(0.0, lam) / float(n) for lam in eigs]
    entropy = 0.0
    sum_p_sq = 0.0
    for p in probs:
        if p > 1e-15:
            entropy -= p * math.log(p)
            sum_p_sq += p * p
    vs1 = math.exp(entropy)
    vs2_eig = (1.0 / sum_p_sq) if sum_p_sq > 0.0 else 1.0
    frob_sq = sum(kernel[i][j] * kernel[i][j] for i in range(n) for j in range(n))
    vs2_frob = float(n * n) / frob_sq if frob_sq > 0.0 else 1.0
    return {
        "n": float(n),
        "vs1": vs1,
        "vs2": vs2_eig,
        "vs2_frobenius": vs2_frob,
        "min_eigenvalue": min_eig,
        "trace": trace_val,
    }


# ---------------------------------------------------------------------------
# Diversity Collapse Benchmark: Unconstrained Mutation vs Semantic-Axis Constrained
# ---------------------------------------------------------------------------

def generate_unconstrained_ast_cohort_v81(
    cohort_size: int = 16,
    seed: int = 20261205,
) -> Tuple[AstOperatorCandidateV81, ...]:
    """Generates an unconstrained local-mutation AST cohort prone to diversity collapse.

    Starts from a single incumbent seed in (affine_ring, binary_balanced, branchless_straight,
    mod_pow2_bounded, incumbent_preserved) and applies local constant/neutral-redex mutations.
    """
    rng = random.Random(seed)
    base_axes = SemanticAxisSpec(
        algebraic_family="affine_ring",
        arity_shape="binary_balanced",
        control_mode="branchless_straight",
        invariant_class="mod_pow2_bounded",
        rewrite_polarity="incumbent_preserved",
    )
    alt_axes = SemanticAxisSpec(
        algebraic_family="affine_ring",
        arity_shape="binary_balanced",
        control_mode="branchless_straight",
        invariant_class="monotone_nonneg",
        rewrite_polarity="incumbent_preserved",
    )
    cands: List[AstOperatorCandidateV81] = []
    for idx in range(cohort_size):
        use_alt = (idx % 5 == 4)
        axes = alt_axes if use_alt else base_axes
        c1 = rng.choice((5, 5, 5, 7))
        c2 = rng.choice((3, 3, 5))
        bias = rng.choice((11, 11, 13, 15))
        redex_pad = " + 0" * (idx % 3)
        core = f"(({c1} * x + {c2} * y + {bias}{redex_pad}) % 61)"
        inc = "((x ^ (x >> 1)) & 15)"
        if use_alt:
            expr = f"(((({core}) + ({inc})) & 31) + (x & 31) + 1)"
        else:
            expr = f"((({core}) + ({inc})) % 64)"
        tree = ast.parse(expr, mode="eval")
        ast.fix_missing_locations(tree)
        src = ast.unparse(tree)
        cands.append(
            AstOperatorCandidateV81(
                cid=f"U{idx:02d}",
                strategy="unconstrained_mutation",
                axes=axes,
                expr_src=src,
                ast_node_count=_count_ast_nodes(src),
            )
        )
    return tuple(cands)


def generate_constrained_ast_cohort_v81(
    cohort_size: int = 16,
    seed: int = 20261205,
    wl_iterations: int = 3,
) -> Tuple[AstOperatorCandidateV81, ...]:
    """Generates a semantic-axis constrained CreativeDC + IAI cohort maximizing C_2 and WL-Vendi.

    Greedily selects operators from the 243-cell 5-axis space to maximize newly covered
    pairwise axis cells (C_2) with tie-breaking by minimum maximum WL-AST similarity.
    """
    if cohort_size < 1 or cohort_size > 243:
        raise ValueError("cohort_size must be in [1, 243]")
    all_specs = list(enumerate_all_semantic_axis_specs_v81())
    rng = random.Random(seed)
    rng.shuffle(all_specs)

    all_exprs = [synthesize_ast_operator_v81(s) for s in all_specs]
    all_feats = [wl_ast_feature_multiset_v81(e, iterations=wl_iterations) for e in all_exprs]
    all_norms = [math.sqrt(sum(v * v for v in f.values())) for f in all_feats]

    def _wl_sim(idx_a: int, idx_b: int) -> float:
        na, nb = all_norms[idx_a], all_norms[idx_b]
        if na == 0.0 or nb == 0.0:
            return 0.0
        dot = sum(v * all_feats[idx_b].get(k, 0) for k, v in all_feats[idx_a].items())
        return max(0.0, min(1.0, dot / (na * nb)))

    def _pair_keys(spec: SemanticAxisSpec) -> Set[Tuple[int, int, str, str]]:
        t = spec.as_tuple()
        out: Set[Tuple[int, int, str, str]] = set()
        for i in range(5):
            for j in range(i + 1, 5):
                out.add((i, j, t[i], t[j]))
        return out

    pair_sets = [_pair_keys(s) for s in all_specs]
    covered: Set[Tuple[int, int, str, str]] = set()
    chosen_indices: List[int] = []
    used = [False] * len(all_specs)

    for step in range(cohort_size):
        best_idx = -1
        best_score = (-1, -1.0)
        for idx in range(len(all_specs)):
            if used[idx]:
                continue
            new_pairs = len(pair_sets[idx] - covered)
            if not chosen_indices:
                novelty = 1.0
            else:
                max_sim = max(_wl_sim(idx, prev) for prev in chosen_indices)
                novelty = 1.0 - max_sim
            score = (new_pairs, novelty)
            if score > best_score:
                best_score = score
                best_idx = idx
        used[best_idx] = True
        chosen_indices.append(best_idx)
        covered.update(pair_sets[best_idx])

    return tuple(
        AstOperatorCandidateV81(
            cid=f"C{step:02d}",
            strategy="semantic_axis_constrained",
            axes=all_specs[idx],
            expr_src=all_exprs[idx],
            ast_node_count=_count_ast_nodes(all_exprs[idx]),
        )
        for step, idx in enumerate(chosen_indices)
    )


def _evaluate_cohort_v81(
    cohort: Sequence[AstOperatorCandidateV81],
    inputs: Sequence[Tuple[int, int, int]],
    wl_iterations: int = 3,
    open_pr: int = 0,
) -> Dict[str, object]:
    exprs = [c.expr_src for c in cohort]
    specs = [c.axes for c in cohort]
    cov = compute_pairwise_axis_coverage_v81(specs)
    kernel = build_wl_ast_kernel_v81(exprs, iterations=wl_iterations)
    vendi = compute_vendi_scores_v81(kernel)
    sound = verify_cohort_soundness_v81(cohort, inputs)
    n = len(cohort)
    vendi_bps = min(10000, max(0, int(round(10000.0 * vendi["vs1"] / float(n)))))
    c2_bps = int(cov["c2_bps"])  # type: ignore[arg-type]
    soundness_bps = sound["soundness_bps"]
    gate_bps = semantic_axis_vendi_gate_bps(vendi_bps, c2_bps, soundness_bps, open_pr)
    return {
        "cohort_size": n,
        "distinct_exprs": len(set(exprs)),
        "vs1": vendi["vs1"],
        "vs2": vendi["vs2"],
        "vs2_frobenius": vendi["vs2_frobenius"],
        "min_eigenvalue": vendi["min_eigenvalue"],
        "vendi_bps": vendi_bps,
        "c2_bps": c2_bps,
        "c2_ratio": cov["c2_ratio"],
        "covered_pairs": cov["covered_pairs"],
        "total_pairs": cov["total_pairs"],
        "soundness_bps": soundness_bps,
        "failed_checks": sound["failed_checks"],
        "gate_bps": gate_bps,
    }


def run_diversity_collapse_benchmark_v81(
    cohort_size: int = 16,
    seed: int = 20261205,
    wl_iterations: int = 3,
) -> Dict[str, object]:
    """Compares unconstrained AST mutation vs semantic-axis constrained synthesis."""
    inputs = build_soundness_inputs_v81(seed=seed, count=128)
    unconstrained = generate_unconstrained_ast_cohort_v81(cohort_size=cohort_size, seed=seed)
    constrained = generate_constrained_ast_cohort_v81(
        cohort_size=cohort_size,
        seed=seed,
        wl_iterations=wl_iterations,
    )
    u_eval = _evaluate_cohort_v81(unconstrained, inputs, wl_iterations=wl_iterations, open_pr=0)
    c_eval = _evaluate_cohort_v81(constrained, inputs, wl_iterations=wl_iterations, open_pr=0)
    return {
        "version": MODULE_VERSION_V81,
        "package_code": PACKAGE_CODE_V81,
        "topic_code": TOPIC_CODE_V81,
        "cohort_size": cohort_size,
        "wl_iterations": wl_iterations,
        "unconstrained": u_eval,
        "constrained": c_eval,
        "gains": {
            "vs1_delta": float(c_eval["vs1"]) - float(u_eval["vs1"]),  # type: ignore[arg-type]
            "vs2_delta": float(c_eval["vs2"]) - float(u_eval["vs2"]),  # type: ignore[arg-type]
            "c2_bps_delta": int(c_eval["c2_bps"]) - int(u_eval["c2_bps"]),  # type: ignore[arg-type]
            "gate_bps_delta": int(c_eval["gate_bps"]) - int(u_eval["gate_bps"]),  # type: ignore[arg-type]
        },
    }
