# SPDX-License-Identifier: MIT
"""Residual-Edit-Footprint Lazy-Kernel MAP k-DPP AST Operator for Bounded EqSat.

KONU-4-ONCU-ARGE-VITRIN / IS-KESIF-01 reproducible experiment.
Compares four beam-pruning selectors on multi-step algebraic Equality Saturation (EqSat)
with deep shared outer context (avoiding DEADEND-K4-UNCENTERED-WL2-AST-CONTEXT-CONE-COLLAPSE-20261201):
  1. top_k_cost (cost-only baseline)
  2. uncentered_wl2_vendi (raw WL-2 histogram Vendi baseline; reproduces cone collapse)
  3. residual_wl2_vendi (residual edit-footprint Greedy Marginal Vendi VS_1)
  4. residual_wl2_kdpp (residual edit-footprint lazy-kernel incremental Cholesky MAP k-DPP:
     O(N * k) kernel evaluations + O(N * k^2) orthogonal projection updates, zero eigendecompositions)

Hardening (KOMUTAN-HAKEM-BLG-BAFC8BFC):
  - Input validation for beta (>=0, finite), eps (>=0, finite), k (>=0), and len(cands) == len(vecs).
  - Permutation-invariant canonical tie-breaking by (ast_size, ast_to_str) within 1e-12 tolerance.
  - Optional zero-edit phantom orthogonality guard (zero_norm_as_zero / suppress_zero_norm_phantom).
  - Apples-to-apples multi-metric evaluator run_beam_eqsat_aligned_eval.
"""

from __future__ import annotations

import json
import math
import time
from collections import Counter
from typing import Dict, List, Sequence, Tuple

ASTNode = Tuple


def ast_size(node: ASTNode) -> int:
    if node[0] in ("var", "const"):
        return 1
    if len(node) == 2:
        return 1 + ast_size(node[1])
    return 1 + ast_size(node[1]) + ast_size(node[2])


def ast_to_str(node: ASTNode) -> str:
    op = node[0]
    if op in ("var", "const"):
        return str(node[1])
    if op == "neg":
        return f"(-{ast_to_str(node[1])})"
    if op == "wrap":
        return f"W({ast_to_str(node[1])},{ast_to_str(node[2])})"
    sym = {"add": "+", "sub": "-", "mul": "*", "div": "/", "pow": "^"}[op]
    return f"({ast_to_str(node[1])}{sym}{ast_to_str(node[2])})"


def wrap_context(core: ASTNode, depth: int = 6) -> ASTNode:
    node = core
    for i in range(depth):
        node = ("wrap", ("var", f"ctx_{i}"), node)
    return node


def local_rewrites(node: ASTNode) -> List[ASTNode]:
    out: List[ASTNode] = []
    op = node[0]
    if op in ("var", "const", "wrap"):
        return out
    if op == "add":
        a, b = node[1], node[2]
        out.append(("add", b, a))
        if b == ("const", 0):
            out.append(a)
        if a == ("const", 0):
            out.append(b)
        if a == b:
            out.append(("mul", ("const", 2), a))
        if a[0] == "add":
            out.append(("add", a[1], ("add", a[2], b)))
        if b[0] == "add":
            out.append(("add", ("add", a, b[1]), b[2]))
        if a[0] == "mul" and b[0] == "mul":
            if a[1] == b[1]:
                out.append(("mul", a[1], ("add", a[2], b[2])))
            if a[2] == b[2]:
                out.append(("mul", ("add", a[1], b[1]), a[2]))
        if a[0] == "sub" and a[2] == b:
            out.append(a[1])
        if b[0] == "sub" and b[2] == a:
            out.append(b[1])
        if a[0] == "sub" and b[0] == "sub":
            if a[1] == b[2] and a[2] == b[1]:
                out.append(("const", 0))
        if a[0] == "neg" and a[1] == b:
            out.append(("const", 0))
        if b[0] == "neg" and b[1] == a:
            out.append(("const", 0))
        if a[0] == "const" and b[0] == "const":
            out.append(("const", a[1] + b[1]))
    elif op == "sub":
        a, b = node[1], node[2]
        if a == b:
            out.append(("const", 0))
        if b == ("const", 0):
            out.append(a)
        if a[0] == "add" and a[2] == b:
            out.append(a[1])
        if a[0] == "add" and a[1] == b:
            out.append(a[2])
        if a[0] == "mul" and b[0] == "mul":
            if a[1] == b[1]:
                out.append(("mul", a[1], ("sub", a[2], b[2])))
            if a[2] == b[2]:
                out.append(("mul", ("sub", a[1], b[1]), a[2]))
            if a[1] == a[2] and b[1] == b[2]:
                out.append(("mul", ("sub", a[1], b[1]), ("add", a[1], b[1])))
        if a[0] == "const" and b[0] == "const":
            out.append(("const", a[1] - b[1]))
    elif op == "mul":
        a, b = node[1], node[2]
        out.append(("mul", b, a))
        if b == ("const", 1):
            out.append(a)
        if a == ("const", 1):
            out.append(b)
        if b == ("const", 0) or a == ("const", 0):
            out.append(("const", 0))
        if a[0] == "mul":
            out.append(("mul", a[1], ("mul", a[2], b)))
        if b[0] == "mul":
            out.append(("mul", ("mul", a, b[1]), b[2]))
        if b[0] == "add":
            out.append(("add", ("mul", a, b[1]), ("mul", a, b[2])))
        if b[0] == "sub":
            out.append(("sub", ("mul", a, b[1]), ("mul", a, b[2])))
        if a[0] == "add":
            out.append(("add", ("mul", a[1], b), ("mul", a[2], b)))
        if a[0] == "sub":
            out.append(("sub", ("mul", a[1], b), ("mul", a[2], b)))
        if a[0] == "div" and a[2] == b:
            out.append(a[1])
        if b[0] == "div" and b[2] == a:
            out.append(b[1])
        if a[0] == "const" and b[0] == "const":
            out.append(("const", a[1] * b[1]))
    elif op == "div":
        a, b = node[1], node[2]
        if a == b:
            out.append(("const", 1))
        if b == ("const", 1):
            out.append(a)
        if a[0] == "mul" and a[2] == b:
            out.append(a[1])
        if a[0] == "mul" and a[1] == b:
            out.append(a[2])
    elif op == "neg":
        a = node[1]
        if a[0] == "neg":
            out.append(a[1])
        if a == ("const", 0):
            out.append(("const", 0))
    return out


def all_one_step_rewrites(node: ASTNode, max_size: int = 45) -> set[ASTNode]:
    res: set[ASTNode] = set()
    if node[0] in ("var", "const"):
        return res
    for r in local_rewrites(node):
        if ast_size(r) <= max_size:
            res.add(r)
    if len(node) == 2:
        for c1 in all_one_step_rewrites(node[1], max_size):
            cand = (node[0], c1)
            if ast_size(cand) <= max_size:
                res.add(cand)
    elif len(node) == 3:
        if node[0] != "wrap":
            for c1 in all_one_step_rewrites(node[1], max_size):
                cand = (node[0], c1, node[2])
                if ast_size(cand) <= max_size:
                    res.add(cand)
        for c2 in all_one_step_rewrites(node[2], max_size):
            cand = (node[0], node[1], c2)
            if ast_size(cand) <= max_size:
                res.add(cand)
    return res


def wl2_histogram(node: ASTNode) -> Counter:
    counts: Counter = Counter()

    def traverse(n: ASTNode) -> Tuple[str, str]:
        if n[0] in ("var", "const"):
            lbl = f"{n[0]}:{n[1]}"
            counts[("L0", lbl)] += 1
            return lbl, lbl
        if len(n) == 2:
            c1_l0, c1_l1 = traverse(n[1])
            l0 = n[0]
            l1 = f"{l0}({c1_l0})"
            l2 = f"{l0}[{c1_l1}]"
            counts[("L0", l0)] += 1
            counts[("L1", l1)] += 1
            counts[("L2", l2)] += 1
            return l0, l1
        c1_l0, c1_l1 = traverse(n[1])
        c2_l0, c2_l1 = traverse(n[2])
        l0 = n[0]
        l1 = f"{l0}({c1_l0},{c2_l0})"
        l2 = f"{l0}[{c1_l1},{c2_l1}]"
        counts[("L0", l0)] += 1
        counts[("L1", l1)] += 1
        counts[("L2", l2)] += 1
        return l0, l1

    traverse(node)
    return counts


def sparse_diff(c1: Counter, c0: Counter) -> Counter:
    d = Counter(c1)
    for k, v in c0.items():
        nv = d.get(k, 0) - v
        if nv == 0:
            d.pop(k, None)
        else:
            d[k] = nv
    return d


def cosine_sim(v1: Counter, v2: Counter) -> float:
    if not v1 and not v2:
        return 1.0
    if not v1 or not v2:
        return 0.0
    dot = 0.0
    if len(v1) > len(v2):
        v1, v2 = v2, v1
    for k, a in v1.items():
        b = v2.get(k)
        if b:
            dot += a * b
    n1 = math.sqrt(sum(a * a for a in v1.values()))
    n2 = math.sqrt(sum(b * b for b in v2.values()))
    if n1 == 0.0 or n2 == 0.0:
        return 0.0
    return max(-1.0, min(1.0, dot / (n1 * n2)))


def build_gram(vecs: Sequence[Counter], zero_norm_as_zero: bool = False) -> List[List[float]]:
    n = len(vecs)
    K = [[0.0] * n for _ in range(n)]
    norms = [math.sqrt(sum(a * a for a in v.values())) for v in vecs]
    for i in range(n):
        if zero_norm_as_zero and norms[i] == 0.0:
            K[i][i] = 0.0
            continue
        K[i][i] = 1.0
        for j in range(i + 1, n):
            if zero_norm_as_zero and norms[j] == 0.0:
                s = 0.0
            else:
                s = cosine_sim(vecs[i], vecs[j])
            K[i][j] = s
            K[j][i] = s
    return K


def jacobi_eigenvalues(A: Sequence[Sequence[float]], max_iter: int = 100, tol: float = 1e-12) -> List[float]:
    n = len(A)
    if n == 0:
        return []
    if n == 1:
        return [float(A[0][0])]
    M = [list(row) for row in A]
    for _ in range(max_iter * n):
        p, q, max_val = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                av = abs(M[i][j])
                if av > max_val:
                    max_val = av
                    p, q = i, j
        if max_val < tol:
            break
        diff = M[q][q] - M[p][p]
        if abs(M[p][q]) < tol * abs(diff):
            t = M[p][q] / diff
        else:
            phi = diff / (2.0 * M[p][q])
            t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
            if phi < 0:
                t = -t
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        h = t * M[p][q]
        M[p][p] -= h
        M[q][q] += h
        M[p][q] = 0.0
        M[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                mrp = M[r][p]
                mrq = M[r][q]
                M[r][p] = M[p][r] = mrp - s * (mrq + tau * mrp)
                M[r][q] = M[q][r] = mrq + s * (mrp - tau * mrq)
    return [M[i][i] for i in range(n)]


def vendi_score_vs1(K: Sequence[Sequence[float]]) -> float:
    n = len(K)
    if n == 0:
        return 0.0
    if n == 1:
        return 1.0
    eigs = jacobi_eigenvalues(K)
    pos = [max(0.0, e) / n for e in eigs]
    tot = sum(pos)
    if tot <= 0.0:
        return 1.0
    H = 0.0
    for p in pos:
        pn = p / tot
        if pn > 1e-15:
            H -= pn * math.log(pn)
    return math.exp(H)


def select_top_k_cost(cands: Sequence[ASTNode], k: int) -> List[int]:
    ranked = sorted(range(len(cands)), key=lambda i: (ast_size(cands[i]), ast_to_str(cands[i])))
    return ranked[:k]


def select_greedy_vendi(cands: Sequence[ASTNode], vecs: Sequence[Counter], k: int) -> List[int]:
    n = len(cands)
    if n <= k:
        return list(range(n))
    K = build_gram(vecs)
    first = min(range(n), key=lambda i: (ast_size(cands[i]), ast_to_str(cands[i])))
    selected = [first]
    rem = set(range(n)) - {first}
    while len(selected) < k and rem:
        best_i, best_val = None, -1.0
        for i in sorted(rem):
            sub = selected + [i]
            m = len(sub)
            K_sub = [[K[sub[r]][sub[c]] for c in range(m)] for r in range(m)]
            vs = vendi_score_vs1(K_sub)
            if vs > best_val + 1e-12 or (
                abs(vs - best_val) <= 1e-12
                and best_i is not None
                and ast_size(cands[i]) < ast_size(cands[best_i])
            ):
                best_val = vs
                best_i = i
        assert best_i is not None
        selected.append(best_i)
        rem.remove(best_i)
    return selected


def select_greedy_map_kdpp(
    cands: Sequence[ASTNode],
    vecs: Sequence[Counter],
    k: int,
    beta: float = 0.35,
    eps: float = 1e-9,
    suppress_zero_norm_phantom: bool = False,
) -> List[int]:
    """Lazy-kernel incremental Cholesky Greedy MAP k-DPP selector.

    Computes only O(N * k) cosine similarities instead of the full O(N^2) Gram matrix,
    and updates Cholesky orthogonal projections in O(N * k^2) with zero eigendecompositions.
    """
    if len(cands) != len(vecs):
        raise ValueError("cands and vecs must have the same length")
    if k < 0:
        raise ValueError("k must be non-negative")
    if not math.isfinite(beta) or beta < 0.0:
        raise ValueError("beta must be finite and non-negative")
    if not math.isfinite(eps) or eps < 0.0:
        raise ValueError("eps must be finite and non-negative")
    n = len(cands)
    if k == 0 or n == 0:
        return []
    if n <= k:
        return list(range(n))
    costs = [ast_size(c) for c in cands]
    tie_keys = [(costs[i], ast_to_str(cands[i])) for i in range(n)]
    if not math.isfinite(beta):
        raise ValueError(f"beta must be finite, got {beta!r}")
    ref_c = min(costs) if beta >= 0.0 else max(costs)
    q = [math.exp(-beta * (c - ref_c)) for c in costs]
    norms = [math.sqrt(sum(a * a for a in v.values())) for v in vecs]
    d2 = [
        q[i] * q[i] * ((0.0 if (suppress_zero_norm_phantom and norms[i] == 0.0) else 1.0) + eps)
        for i in range(n)
    ]
    C: List[List[float]] = [[] for _ in range(n)]
    selected: List[int] = []
    chosen = [False] * n
    for _ in range(k):
        best_i = -1
        best_d2 = -1.0
        for i in range(n):
            if chosen[i]:
                continue
            val = d2[i]
            if (
                best_i < 0
                or val > best_d2 + 1e-12
                or (abs(val - best_d2) <= 1e-12 and tie_keys[i] < tie_keys[best_i])
            ):
                best_d2 = val
                best_i = i
        if best_i < 0 or best_d2 <= 1e-15:
            rem = [i for i in range(n) if not chosen[i]]
            if not rem:
                break
            best_i = min(rem, key=lambda i: tie_keys[i])
            selected.append(best_i)
            chosen[best_i] = True
            continue
        selected.append(best_i)
        chosen[best_i] = True
        denom = math.sqrt(best_d2)
        c_best = C[best_i]
        v_best = vecs[best_i]
        n_best = norms[best_i]
        q_best = q[best_i]
        for i in range(n):
            if not chosen[i]:
                vi = vecs[i]
                ni = norms[i]
                if suppress_zero_norm_phantom and (ni == 0.0 or n_best == 0.0):
                    k_ib = 0.0
                elif not vi and not v_best:
                    k_ib = 1.0
                elif ni == 0.0 or n_best == 0.0:
                    k_ib = 0.0
                else:
                    dot = 0.0
                    if len(vi) <= len(v_best):
                        for key, a in vi.items():
                            b = v_best.get(key)
                            if b:
                                dot += a * b
                    else:
                        for key, b in v_best.items():
                            a = vi.get(key)
                            if a:
                                dot += a * b
                    k_ib = max(-1.0, min(1.0, dot / (ni * n_best)))
                L_ib = q[i] * q_best * k_ib
                proj = sum(C[i][t] * c_best[t] for t in range(len(c_best)))
                ei = (L_ib - proj) / denom
                C[i].append(ei)
                d2[i] = max(0.0, d2[i] - ei * ei)
    return selected


X, Y, Z, A, B = ("var", "x"), ("var", "y"), ("var", "z"), ("var", "a"), ("var", "b")
C0, C1, C2 = ("const", 0), ("const", 1), ("const", 2)

BENCHMARK_TASKS: List[Tuple[str, ASTNode, int]] = [
    ("T01_diff_sq_cancel", ("add", ("mul", ("sub", A, B), ("add", A, B)), ("mul", B, B)), 15),
    ("T02_factor_cancel", ("sub", ("add", ("mul", X, A), ("mul", X, B)), ("mul", X, ("add", A, B))), 13),
    ("T03_distrib_sub", ("sub", ("mul", X, ("add", Y, C1)), ("mul", X, Y)), 13),
    ("T04_nested_cancel", ("sub", ("add", ("mul", A, X), ("add", ("mul", A, Y), Z)), ("mul", A, ("add", X, Y))), 13),
    ("T05_div_factor", ("div", ("add", ("mul", X, A), ("mul", X, B)), ("add", A, B)), 13),
    ("T06_sq_diff_div", ("div", ("sub", ("mul", A, A), ("mul", B, B)), ("add", A, B)), 15),
    ("T07_double_distrib", ("sub", ("mul", ("add", A, C1), ("add", B, C1)), ("add", ("mul", A, B), ("add", A, B))), 13),
    ("T08_assoc_cancel", ("sub", ("add", ("add", X, Y), Z), ("add", Y, X)), 13),
    ("T09_zero_mul_chain", ("add", ("mul", ("sub", ("add", X, Y), ("add", Y, X)), ("mul", A, B)), Z), 13),
    ("T10_neg_factor", ("add", ("mul", X, ("sub", A, B)), ("mul", X, ("sub", B, A))), 13),
]


def run_beam_eqsat(
    root_core: ASTNode,
    method: str,
    beam_width: int = 6,
    waves: int = 5,
    beta: float = 0.35,
) -> Tuple[int, float, float, str]:
    root = wrap_context(root_core, depth=6)
    root_wl = wl2_histogram(root)
    beam = [root]
    best_size = ast_size(root)
    best_node = root
    vs1_vals: List[float] = []
    t0 = time.perf_counter()
    for _ in range(waves):
        pool = set(beam)
        for b in beam:
            pool.update(all_one_step_rewrites(b, max_size=45))
        cands = sorted(pool, key=lambda n: (ast_size(n), ast_to_str(n)))
        for c in cands:
            sz = ast_size(c)
            if sz < best_size:
                best_size = sz
                best_node = c
        raw_vecs = [wl2_histogram(c) for c in cands]
        res_vecs = [sparse_diff(v, root_wl) for v in raw_vecs]
        if method == "top_k_cost":
            idx = select_top_k_cost(cands, beam_width)
            K_eval = build_gram([res_vecs[i] for i in idx])
        elif method == "uncentered_wl2_vendi":
            idx = select_greedy_vendi(cands, raw_vecs, beam_width)
            K_eval = build_gram([raw_vecs[i] for i in idx])
        elif method == "residual_wl2_vendi":
            idx = select_greedy_vendi(cands, res_vecs, beam_width)
            K_eval = build_gram([res_vecs[i] for i in idx])
        elif method == "residual_wl2_kdpp":
            idx = select_greedy_map_kdpp(cands, res_vecs, beam_width, beta=beta)
            K_eval = build_gram([res_vecs[i] for i in idx])
        else:
            raise ValueError(f"Unknown method: {method}")
        beam = [cands[i] for i in idx]
        vs1_vals.append(vendi_score_vs1(K_eval))
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return best_size, sum(vs1_vals) / len(vs1_vals), dt_ms, ast_to_str(best_node)


def run_beam_eqsat_aligned_eval(
    root_core: ASTNode,
    method: str,
    beam_width: int = 6,
    waves: int = 5,
    beta: float = 0.35,
    suppress_zero_norm_phantom: bool = False,
) -> Dict[str, object]:
    """Apples-to-apples multi-metric evaluator: scores every method on raw, residual,
    and zero-edit-guarded residual Gram matrices simultaneously."""
    root = wrap_context(root_core, depth=6)
    root_wl = wl2_histogram(root)
    beam = [root]
    best_size = ast_size(root)
    best_node = root
    raw_vs1s: List[float] = []
    res_vs1s: List[float] = []
    true_res_vs1s: List[float] = []
    t0 = time.perf_counter()
    for _ in range(waves):
        pool = set(beam)
        for b in beam:
            pool.update(all_one_step_rewrites(b, max_size=45))
        cands = sorted(pool, key=lambda n: (ast_size(n), ast_to_str(n)))
        for c in cands:
            sz = ast_size(c)
            if sz < best_size:
                best_size = sz
                best_node = c
        raw_vecs = [wl2_histogram(c) for c in cands]
        res_vecs = [sparse_diff(v, root_wl) for v in raw_vecs]
        if method == "top_k_cost":
            idx = select_top_k_cost(cands, beam_width)
        elif method == "uncentered_wl2_vendi":
            idx = select_greedy_vendi(cands, raw_vecs, beam_width)
        elif method == "residual_wl2_vendi":
            idx = select_greedy_vendi(cands, res_vecs, beam_width)
        elif method == "residual_wl2_kdpp":
            idx = select_greedy_map_kdpp(
                cands,
                res_vecs,
                beam_width,
                beta=beta,
                suppress_zero_norm_phantom=suppress_zero_norm_phantom,
            )
        else:
            raise ValueError(f"Unknown method: {method}")
        beam = [cands[i] for i in idx]
        raw_vs1s.append(vendi_score_vs1(build_gram([raw_vecs[i] for i in idx])))
        res_vs1s.append(vendi_score_vs1(build_gram([res_vecs[i] for i in idx], zero_norm_as_zero=False)))
        true_res_vs1s.append(vendi_score_vs1(build_gram([res_vecs[i] for i in idx], zero_norm_as_zero=True)))
    dt_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "best_size": best_size,
        "mean_raw_vs1": sum(raw_vs1s) / len(raw_vs1s),
        "mean_res_vs1": sum(res_vs1s) / len(res_vs1s),
        "mean_true_res_vs1": sum(true_res_vs1s) / len(true_res_vs1s),
        "dt_ms": dt_ms,
        "best_expr": ast_to_str(best_node),
    }


def run_scaling_benchmark(pool_sizes: Sequence[int] = (20, 40, 80, 120), k: int = 6) -> Dict[str, Dict[str, float]]:
    """Measures selector-only wall-clock time for Greedy Vendi vs Lazy Cholesky MAP k-DPP."""
    base_pool: List[ASTNode] = []
    ops = ["add", "sub", "mul", "div"]
    vars_list = [X, Y, Z, A, B]
    for i in range(max(pool_sizes)):
        op1 = ops[i % len(ops)]
        op2 = ops[(i // 4) % len(ops)]
        v1 = vars_list[i % len(vars_list)]
        v2 = vars_list[(i + 1) % len(vars_list)]
        v3 = vars_list[(i + 2) % len(vars_list)]
        core = (op1, (op2, v1, ("const", i % 7)), ("add", v2, v3))
        base_pool.append(wrap_context(core, depth=6))
    root_wl = wl2_histogram(base_pool[0])
    out: Dict[str, Dict[str, float]] = {}
    for n in pool_sizes:
        cands = base_pool[:n]
        res_vecs = [sparse_diff(wl2_histogram(c), root_wl) for c in cands]
        t0 = time.perf_counter()
        idx_v = select_greedy_vendi(cands, res_vecs, k)
        ms_v = (time.perf_counter() - t0) * 1000.0
        vs1_v = vendi_score_vs1(build_gram([res_vecs[i] for i in idx_v]))

        t1 = time.perf_counter()
        idx_d = select_greedy_map_kdpp(cands, res_vecs, k, beta=0.0)
        ms_d = (time.perf_counter() - t1) * 1000.0
        vs1_d = vendi_score_vs1(build_gram([res_vecs[i] for i in idx_d]))

        out[str(n)] = {
            "vendi_ms": round(ms_v, 3),
            "kdpp_ms": round(ms_d, 3),
            "speedup_x": round(ms_v / max(ms_d, 1e-6), 2),
            "vendi_vs1": round(vs1_v, 4),
            "kdpp_vs1": round(vs1_d, 4),
        }
    return out


def run_full_benchmark() -> Dict[str, object]:
    methods = ["top_k_cost", "uncentered_wl2_vendi", "residual_wl2_vendi", "residual_wl2_kdpp"]
    summary = {}
    for m in methods:
        solved = 0
        sizes, vs1s, times = [], [], []
        for _, core, target_sz in BENCHMARK_TASKS:
            bsz, vs1, ms, _ = run_beam_eqsat(core, m, beam_width=6, waves=5, beta=0.35)
            if bsz <= target_sz:
                solved += 1
            sizes.append(bsz)
            vs1s.append(vs1)
            times.append(ms)
        summary[m] = {
            "solved": solved,
            "total_tasks": len(BENCHMARK_TASKS),
            "mean_best_size": round(sum(sizes) / len(sizes), 3),
            "mean_vs1": round(sum(vs1s) / len(vs1s), 4),
            "total_ms": round(sum(times), 2),
        }
    beta_sweep = {}
    for b in [0.0, 0.15, 0.35, 0.75, 1.5, 3.0]:
        solved = 0
        vs1s, sizes = [], []
        for _, core, target_sz in BENCHMARK_TASKS:
            bsz, vs1, _, _ = run_beam_eqsat(core, "residual_wl2_kdpp", beam_width=6, waves=5, beta=b)
            if bsz <= target_sz:
                solved += 1
            sizes.append(bsz)
            vs1s.append(vs1)
        beta_sweep[str(b)] = {
            "solved": solved,
            "mean_best_size": round(sum(sizes) / len(sizes), 3),
            "mean_vs1": round(sum(vs1s) / len(vs1s), 4),
        }
    scaling = run_scaling_benchmark()
    return {"summary": summary, "beta_sweep": beta_sweep, "scaling": scaling}


if __name__ == "__main__":
    print(json.dumps(run_full_benchmark(), indent=2))
