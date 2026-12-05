# SPDX-License-Identifier: MIT
"""Schur-Complement Conditional k-DPP + DAG-Sharing AST Pruning Operator (KONU-4).

Grounded in:
- Friedman & Dieng (2023), Vendi Score, TMLR / arXiv:2210.02410.
- Pasarkar & Dieng (2023), Cousins of the Vendi Score (q-Vendi), arXiv:2310.12952.
- Kulesza & Taskar (2012), Determinantal Point Processes for ML, arXiv:1207.6083.
- Willsey et al. (2021), egg: Fast and Extensible Equality Saturation, doi:10.1145/3434304.
- Flajolet, Sipala & Steyaert (1990), Common Subexpression Problem, ICALP 1990.
"""

from __future__ import annotations

import ast
import json
import math
from dataclasses import dataclass
from typing import Dict, List, Sequence, Set, Tuple


@dataclass(frozen=True)
class CanonicalAstStats:
    source: str
    canonical_sexpr: str
    cost_tree: int
    cost_dag: int
    dag_subexprs: Tuple[str, ...]
    wl2_features: Dict[str, float]


@dataclass(frozen=True)
class PruningBenchmarkResult:
    method: str
    selected_indices: Tuple[int, ...]
    vs1: float
    vs2: float
    mean_cost_tree: float
    mean_cost_dag: float
    union_dag_nodes: int


def schur_kdpp_dag_gate_bps(
    di_bps: int,
    dj_bps: int,
    sij_bps: int,
    cost_tree: int,
    cost_dag: int,
    vs1_bps: int,
) -> int:
    """Zero-global pure-AST gate (__code__.co_names == ()) certifying Schur k-DPP + DAG invariants."""
    if (
        di_bps <= 0
        or dj_bps <= 0
        or cost_tree <= 0
        or cost_dag <= 0
        or cost_dag > cost_tree
        or vs1_bps < 30000
    ):
        return -35000
    det2 = di_bps * dj_bps - sij_bps * sij_bps
    if det2 < 0:
        return -31000
    saving_bps = ((cost_tree - cost_dag) * 10000) // cost_tree
    diversity_bonus = (vs1_bps - 30000) // 10
    schur_resid_bps = det2 // dj_bps
    return (schur_resid_bps + saving_bps + diversity_bonus) // 3


def _is_const_val(node: ast.AST, target: int) -> bool:
    return (
        isinstance(node, ast.Constant)
        and not isinstance(node.value, bool)
        and isinstance(node.value, (int, float))
        and node.value == target
    )


def _strip_neutral_redex(node: ast.AST) -> ast.AST:
    """Recursively strips neutral Sybil dead-code redexes (x+0, x-0, x*1, x/1, x**1)."""
    if isinstance(node, ast.Expression):
        return ast.Expression(body=_strip_neutral_redex(node.body))
    if isinstance(node, ast.UnaryOp):
        operand = _strip_neutral_redex(node.operand)
        if isinstance(node.op, ast.UAdd):
            return operand
        if isinstance(node.op, ast.USub) and isinstance(operand, ast.UnaryOp) and isinstance(operand.op, ast.USub):
            return operand.operand
        return ast.UnaryOp(op=node.op, operand=operand)
    if isinstance(node, ast.BinOp):
        left = _strip_neutral_redex(node.left)
        right = _strip_neutral_redex(node.right)
        if isinstance(node.op, ast.Add):
            if _is_const_val(right, 0):
                return left
            if _is_const_val(left, 0):
                return right
        elif isinstance(node.op, ast.Sub):
            if _is_const_val(right, 0):
                return left
        elif isinstance(node.op, ast.Mult):
            if _is_const_val(right, 1):
                return left
            if _is_const_val(left, 1):
                return right
            if _is_const_val(right, 0) or _is_const_val(left, 0):
                return ast.Constant(value=0)
        elif isinstance(node.op, ast.Div):
            if _is_const_val(right, 1):
                return left
        elif isinstance(node.op, ast.Pow):
            if _is_const_val(right, 1):
                return left
            if _is_const_val(right, 0):
                return ast.Constant(value=1)
        return ast.BinOp(left=left, op=node.op, right=right)
    if isinstance(node, ast.Call):
        func = _strip_neutral_redex(node.func)
        args = [_strip_neutral_redex(a) for a in node.args]
        return ast.Call(func=func, args=args, keywords=[])
    return node


def analyze_ast_candidate(expr_src: str) -> CanonicalAstStats:
    """Canonicalizes an expression AST, computing exact tree cost, hash-consed DAG cost, and WL-2 features."""
    if not isinstance(expr_src, str) or not expr_src.strip():
        raise ValueError("Expression source must be a non-empty string.")
    parsed = ast.parse(expr_src.strip(), mode="eval")
    cleaned = _strip_neutral_redex(parsed).body

    var_map: Dict[str, str] = {}
    internal_subexprs: List[str] = []
    seen_internal: Set[str] = set()
    wl_counts: Dict[str, float] = {}
    cost_tree = 0

    def visit(n: ast.AST) -> Tuple[str, str]:
        nonlocal cost_tree
        if isinstance(n, ast.Name):
            if n.id not in var_map:
                var_map[n.id] = f"v{len(var_map)}"
            cname = var_map[n.id]
            wl_counts[f"leaf:{cname}"] = wl_counts.get(f"leaf:{cname}", 0.0) + 0.2
            return cname, "VAR"
        if isinstance(n, ast.Constant):
            if isinstance(n.value, bool) or not isinstance(n.value, (int, float)):
                raise ValueError("Only finite numeric constants are supported.")
            if not math.isfinite(float(n.value)):
                raise ValueError("Non-finite constant in AST.")
            val_tok = f"c:{n.value}"
            wl_counts[f"const:{val_tok}"] = wl_counts.get(f"const:{val_tok}", 0.0) + 0.3
            return val_tok, "CONST"
        if isinstance(n, ast.UnaryOp):
            cost_tree += 1
            c_sexpr, c_tag = visit(n.operand)
            op_name = type(n.op).__name__
            sexpr = f"({op_name} {c_sexpr})"
            tag = f"U:{op_name}[{c_tag}]"
            wl_counts[tag] = wl_counts.get(tag, 0.0) + 1.0
            if sexpr not in seen_internal:
                seen_internal.add(sexpr)
                internal_subexprs.append(sexpr)
            return sexpr, f"U:{op_name}"
        if isinstance(n, ast.BinOp):
            cost_tree += 1
            l_sexpr, l_tag = visit(n.left)
            r_sexpr, r_tag = visit(n.right)
            op_name = type(n.op).__name__
            if isinstance(n.op, (ast.Add, ast.Mult)) and r_sexpr < l_sexpr:
                l_sexpr, r_sexpr = r_sexpr, l_sexpr
                l_tag, r_tag = r_tag, l_tag
            sexpr = f"({op_name} {l_sexpr} {r_sexpr})"
            tag = f"B:{op_name}[{l_tag},{r_tag}]"
            wl_counts[tag] = wl_counts.get(tag, 0.0) + 1.0
            if l_sexpr == r_sexpr:
                wl_counts[f"SHARED_TWIN:{op_name}"] = wl_counts.get(f"SHARED_TWIN:{op_name}", 0.0) + 1.25
            if sexpr not in seen_internal:
                seen_internal.add(sexpr)
                internal_subexprs.append(sexpr)
            return sexpr, f"B:{op_name}"
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
            cost_tree += 1
            fn = f"fn:{n.func.id}"
            arg_pairs = [visit(a) for a in n.args]
            sexpr = f"({fn} " + " ".join(s for s, _ in arg_pairs) + ")"
            tag = f"C:{fn}[" + ",".join(t for _, t in arg_pairs) + "]"
            wl_counts[tag] = wl_counts.get(tag, 0.0) + 1.15
            if sexpr not in seen_internal:
                seen_internal.add(sexpr)
                internal_subexprs.append(sexpr)
            return sexpr, f"C:{fn}"
        raise ValueError(f"Unsupported AST node: {type(n).__name__}")

    root_sexpr, _ = visit(cleaned)
    cost_dag = len(internal_subexprs)
    return CanonicalAstStats(
        source=expr_src,
        canonical_sexpr=root_sexpr,
        cost_tree=cost_tree,
        cost_dag=cost_dag,
        dag_subexprs=tuple(internal_subexprs),
        wl2_features=wl_counts,
    )


def build_psd_cosine_kernel(stats: Sequence[CanonicalAstStats]) -> List[List[float]]:
    """Builds an exact PSD normalized WL-2 cosine similarity matrix K with K_ii = 1."""
    n = len(stats)
    if n == 0:
        raise ValueError("Candidate list must be non-empty.")
    norms: List[float] = []
    for st in stats:
        sq = sum(v * v for v in st.wl2_features.values())
        if not (math.isfinite(sq) and sq > 0.0):
            raise ValueError("Degenerate or non-finite feature norm.")
        norms.append(math.sqrt(sq))
    kernel = [[0.0] * n for _ in range(n)]
    for i in range(n):
        kernel[i][i] = 1.0
        fi = stats[i].wl2_features
        ni = norms[i]
        for j in range(i + 1, n):
            fj = stats[j].wl2_features
            dot = sum(val * fj.get(k, 0.0) for k, val in fi.items())
            sim = max(-1.0, min(1.0, dot / (ni * norms[j])))
            if not math.isfinite(sim):
                raise ValueError("Non-finite kernel similarity.")
            kernel[i][j] = sim
            kernel[j][i] = sim
    return kernel


def _jacobi_eigenvalues_sym(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Pure-stdlib cyclic Jacobi eigensolver for real symmetric matrices."""
    n = len(mat)
    a = [[float(mat[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off_norm += a[p][q] * a[p][q]
        if off_norm < 1e-26:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp, arq = a[r][p], a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    return [a[i][i] for i in range(n)]


def compute_vendi_scores(sub_kernel: Sequence[Sequence[float]]) -> Tuple[float, float]:
    """Computes trace-normalized Vendi Score VS_1 and order-2 q-Vendi VS_2 with fail-closed guards."""
    m = len(sub_kernel)
    if m == 0:
        raise ValueError("Empty kernel passed to compute_vendi_scores.")
    tr = 0.0
    for i in range(m):
        if len(sub_kernel[i]) != m:
            raise ValueError("Kernel must be square.")
        for j in range(m):
            val = sub_kernel[i][j]
            if isinstance(val, bool) or not isinstance(val, (int, float)) or not math.isfinite(float(val)):
                raise ValueError("Non-finite or boolean kernel entry.")
        if sub_kernel[i][i] <= 0.0:
            raise ValueError("Diagonal entries must be strictly positive.")
        tr += float(sub_kernel[i][i])
    if not (math.isfinite(tr) and tr > 0.0):
        raise ValueError("Invalid kernel trace.")

    eigs = _jacobi_eigenvalues_sym(sub_kernel)
    probs = [max(0.0, ev) / tr for ev in eigs]
    psum = sum(probs)
    if not (math.isfinite(psum) and abs(psum - 1.0) < 1e-6):
        raise ValueError("Normalized spectrum failed unit-sum invariant.")

    ent = 0.0
    sq_sum = 0.0
    for p in probs:
        if p > 1e-15:
            ent -= p * math.log(p)
            sq_sum += p * p
    vs1 = math.exp(ent)
    vs2 = 1.0 / max(1e-15, sq_sum)
    return vs1, vs2


def select_schur_kdpp_dag_pruning(
    stats: Sequence[CanonicalAstStats],
    kernel: Sequence[Sequence[float]],
    beam_size: int,
    quality_alpha: float = 0.35,
    jitter: float = 1e-9,
) -> List[int]:
    """Incremental Cholesky / Schur-complement conditional k-DPP coupled to pool DAG sharing cost."""
    if isinstance(beam_size, bool) or not isinstance(beam_size, int) or beam_size <= 0:
        raise ValueError("beam_size must be a positive integer (not bool).")
    n = len(stats)
    if beam_size > n:
        raise ValueError("beam_size cannot exceed candidate count.")
    if not math.isfinite(quality_alpha) or quality_alpha < 0.0:
        raise ValueError("quality_alpha must be finite and non-negative.")

    c_vecs: List[List[float]] = [[] for _ in range(n)]
    diag = [float(kernel[i][i]) + jitter for i in range(n)]
    chosen: List[int] = []
    chosen_set: Set[int] = set()
    pool_dag: Set[str] = set()

    for _ in range(beam_size):
        best_idx = -1
        best_score = -1e300
        for i in range(n):
            if i in chosen_set:
                continue
            di = max(0.0, diag[i])
            if di <= 1e-14:
                continue
            new_dag_nodes = sum(1 for s in stats[i].dag_subexprs if s not in pool_dag)
            eff_dag_cost = max(1, new_dag_nodes) if stats[i].cost_dag > 0 else 1
            sharing_ratio = (1.0 + stats[i].cost_tree) / (1.0 + eff_dag_cost)
            score = math.log(di) + quality_alpha * math.log(sharing_ratio)
            if score > best_score:
                best_score = score
                best_idx = i
        if best_idx < 0:
            for i in range(n):
                if i not in chosen_set:
                    best_idx = i
                    break
        chosen.append(best_idx)
        chosen_set.add(best_idx)
        pool_dag.update(stats[best_idx].dag_subexprs)

        pivot_d = max(1e-15, diag[best_idx])
        pivot_sqrt = math.sqrt(pivot_d)
        c_best = c_vecs[best_idx]
        for i in range(n):
            if i in chosen_set:
                continue
            dot_prev = sum(c_best[t] * c_vecs[i][t] for t in range(len(c_best)))
            ei = (float(kernel[best_idx][i]) - dot_prev) / pivot_sqrt
            c_vecs[i].append(ei)
            diag[i] = max(0.0, diag[i] - ei * ei)
    return chosen


def _submatrix(kernel: Sequence[Sequence[float]], idxs: Sequence[int]) -> List[List[float]]:
    return [[kernel[i][j] for j in idxs] for i in idxs]


def evaluate_selection(
    method: str,
    stats: Sequence[CanonicalAstStats],
    kernel: Sequence[Sequence[float]],
    idxs: Sequence[int],
) -> PruningBenchmarkResult:
    vs1, vs2 = compute_vendi_scores(_submatrix(kernel, idxs))
    mean_tree = sum(stats[i].cost_tree for i in idxs) / len(idxs)
    mean_dag = sum(stats[i].cost_dag for i in idxs) / len(idxs)
    union_nodes: Set[str] = set()
    for i in idxs:
        union_nodes.update(stats[i].dag_subexprs)
    return PruningBenchmarkResult(
        method=method,
        selected_indices=tuple(idxs),
        vs1=vs1,
        vs2=vs2,
        mean_cost_tree=mean_tree,
        mean_cost_dag=mean_dag,
        union_dag_nodes=len(union_nodes),
    )


def enumerate_bt_dag_cost_sum_brute(max_n: int = 8) -> List[int]:
    """Exhaustively builds all Catalan C_n binary trees and sums internal hash-consed DAG node counts."""
    if max_n < 1:
        return []
    trees_by_n: Dict[int, List[str]] = {0: ["L"]}
    totals: List[int] = []
    for n in range(1, max_n + 1):
        cur_trees: List[str] = []
        total_dag = 0
        for left_n in range(n):
            right_n = n - 1 - left_n
            for lt in trees_by_n[left_n]:
                for rt in trees_by_n[right_n]:
                    t_str = f"({lt},{rt})"
                    cur_trees.append(t_str)
        trees_by_n[n] = cur_trees
        for t_str in cur_trees:
            seen: Set[str] = set()
            stack: List[int] = []
            for idx, ch in enumerate(t_str):
                if ch == "(":
                    stack.append(idx)
                elif ch == ")":
                    start = stack.pop()
                    seen.add(t_str[start : idx + 1])
            total_dag += len(seen)
        totals.append(total_dag)
    return totals


def compute_bt_dag_cost_sum_gf(max_n: int = 12) -> List[int]:
    """Computes a(n) = sum_{T in BT_n} cost_dag(T) via Flajolet-Sipala-Steyaert quadratic GF G_k(z)."""
    if max_n < 1:
        return []
    cat = [0] * (max_n + 1)
    cat[0] = 1
    for m in range(1, max_n + 1):
        cat[m] = sum(cat[j] * cat[m - 1 - j] for j in range(m))

    seq: List[int] = []
    g_table: Dict[int, List[int]] = {}
    for k in range(1, max_n + 1):
        g = [0] * (max_n + 1)
        g[0] = 1
        for m in range(1, max_n + 1):
            conv = sum(g[j] * g[m - 1 - j] for j in range(m))
            g[m] = conv - (1 if m == k else 0)
        g_table[k] = g

    for n in range(1, max_n + 1):
        val = sum(cat[k] * (cat[n] - g_table[k][n]) for k in range(1, n + 1))
        seq.append(val)
    return seq


def default_eqsat_benchmark_corpus() -> List[str]:
    return [
        "(x + y) + 0",
        "1 * (x + y)",
        "((x + y) + 0) * 1",
        "(a + b) + 0",
        "((x + 1) * (x + 1)) + ((x + 1) * (x + 1))",
        "(x * x - y * y) / (x - y)",
        "exp(-x) * sin(x) + exp(-x) * cos(x)",
        "log(1 + x * x) + 1 / (1 + x * x)",
        "-(x ** 3) + 3 * x",
        "sqrt(x * x + 1) - x",
        "fma(x, y, z) + fma(x, y, w)",
        "((x - y) ** 2) + 4 * (x * y)",
        "tanh(2 * x) / (1 + tanh(x) ** 2)",
        "abs(x - y) + abs(y - z)",
    ]


def run_konu4_ast_benchmark(beam_size: int = 8) -> Dict[str, object]:
    corpus = default_eqsat_benchmark_corpus()
    stats = [analyze_ast_candidate(s) for s in corpus]
    kernel = build_psd_cosine_kernel(stats)

    greedy_tree_idxs = sorted(range(len(stats)), key=lambda i: (stats[i].cost_tree, i))[:beam_size]
    seen_sexpr: Set[str] = set()
    dedup_idxs: List[int] = []
    for i in sorted(range(len(stats)), key=lambda j: (stats[j].cost_dag, j)):
        if stats[i].canonical_sexpr not in seen_sexpr:
            seen_sexpr.add(stats[i].canonical_sexpr)
            dedup_idxs.append(i)
        if len(dedup_idxs) == beam_size:
            break

    schur_idxs = select_schur_kdpp_dag_pruning(stats, kernel, beam_size=beam_size, quality_alpha=0.35)
    res_greedy = evaluate_selection("greedy_ast_size", stats, kernel, greedy_tree_idxs)
    res_dedup = evaluate_selection("canonical_dag_dedup", stats, kernel, dedup_idxs)
    res_schur = evaluate_selection("schur_kdpp_dag", stats, kernel, schur_idxs)

    seq_gf = compute_bt_dag_cost_sum_gf(10)
    seq_brute = enumerate_bt_dag_cost_sum_brute(7)
    assert seq_gf[:7] == seq_brute
    return {
        "beam_size": beam_size,
        "corpus_size": len(corpus),
        "greedy_ast_size": res_greedy.__dict__,
        "canonical_dag_dedup": res_dedup.__dict__,
        "schur_kdpp_dag": res_schur.__dict__,
        "oeis_candidate_n1_to_10": seq_gf,
        "oeis_brute_verified_n1_to_7": seq_brute,
    }


if __name__ == "__main__":
    print(json.dumps(run_konu4_ast_benchmark(), indent=2))
