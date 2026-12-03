# SPDX-License-Identifier: MIT
"""Shifted-Cosine Moving-Centroid Lazy-Kernel MAP k-DPP AST Operator.

KONU-4-ONCU-ARGE-VITRIN / KOMUTAN-DALGA-20261203-12-keremp309.
Zero-dependency Python module resolving two mathematical limits identified in
BLG-F42F0BD4 (tools/eqsat_residual_kdpp_ast_operator.py):
  1. Signed-cosine antipodal collapse: cos(u, -u) = -1 => k^2 = 1 => d2 -> 0.
     Resolved via the positive shifted-cosine kernel k_+(u, v) = (1 + cos(u, v)) / 2
     in [0, 1], with trace-1 PSD zero-norm convention (both zero => 1.0, one zero => 0.5).
  2. Fixed-root second-order drift cone collapse: r_i^(root) = v_i - v_root collapses
     into a narrow cone as the search beam drifts away from the root by a shared Delta.
     Resolved via moving-beam centroid residuals r_i = v_i - mean(beam_vecs),
     which is strictly invariant to outer context wrapping and common drift shifts.
"""

from __future__ import annotations

import hashlib
import json
import math
import time
from collections import Counter
from pathlib import Path
from typing import Optional, Dict, List, Mapping, Sequence, Tuple

ASTNode = Tuple
SparseVec = Mapping[object, float]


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


def sparse_diff(c1: SparseVec, c0: SparseVec, tol: float = 1e-15) -> Dict[object, float]:
    d: Dict[object, float] = {}
    for k, v in c1.items():
        fv = float(v)
        if abs(fv) > tol:
            d[k] = fv
    for k, v in c0.items():
        nv = d.get(k, 0.0) - float(v)
        if abs(nv) <= tol:
            d.pop(k, None)
        else:
            d[k] = nv
    return d


def _vec_norm(v: SparseVec) -> float:
    sq = 0.0
    for a in v.values():
        fa = float(a)
        sq += fa * fa
    return math.sqrt(sq)


def _sparse_dot(v1: SparseVec, v2: SparseVec) -> float:
    if len(v1) > len(v2):
        v1, v2 = v2, v1
    dot = 0.0
    for k, a in v1.items():
        b = v2.get(k)
        if b:
            dot += float(a) * float(b)
    return dot


def signed_cosine_sim(v1: SparseVec, v2: SparseVec) -> float:
    n1 = _vec_norm(v1)
    n2 = _vec_norm(v2)
    if n1 == 0.0 and n2 == 0.0:
        return 1.0
    if n1 == 0.0 or n2 == 0.0:
        return 0.0
    return max(-1.0, min(1.0, _sparse_dot(v1, v2) / (n1 * n2)))


def shifted_cosine_sim(v1: SparseVec, v2: SparseVec) -> float:
    """Positive shifted-cosine kernel k_+(u, v) = (1 + cos(u, v)) / 2 in [0, 1].

    Trace-1 PSD zero-norm convention:
      - both zero-norm => 1.0
      - exactly one zero-norm => 0.5
    Explicit PSD feature map:
      phi(v) = (1/sqrt(2), (1/sqrt(2)) * v / ||v||, 0) for ||v|| > 0,
      phi(0) = (1/sqrt(2), 0, 1/sqrt(2)).
    """
    n1 = _vec_norm(v1)
    n2 = _vec_norm(v2)
    if n1 == 0.0 and n2 == 0.0:
        return 1.0
    if n1 == 0.0 or n2 == 0.0:
        return 0.5
    cos_val = max(-1.0, min(1.0, _sparse_dot(v1, v2) / (n1 * n2)))
    return 0.5 * (1.0 + cos_val)


def build_signed_gram(vecs: Sequence[SparseVec]) -> List[List[float]]:
    n = len(vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            s = signed_cosine_sim(vecs[i], vecs[j])
            K[i][j] = s
            K[j][i] = s
    return K


def build_shifted_gram(vecs: Sequence[SparseVec]) -> List[List[float]]:
    """Guaranteed PSD Gram matrix with unit diagonal (trace = n) using k_+."""
    n = len(vecs)
    K = [[0.0] * n for _ in range(n)]
    norms = [_vec_norm(v) for v in vecs]
    for i in range(n):
        K[i][i] = 1.0
        ni = norms[i]
        vi = vecs[i]
        for j in range(i + 1, n):
            nj = norms[j]
            if ni == 0.0 and nj == 0.0:
                s = 1.0
            elif ni == 0.0 or nj == 0.0:
                s = 0.5
            else:
                cos_val = max(-1.0, min(1.0, _sparse_dot(vi, vecs[j]) / (ni * nj)))
                s = 0.5 * (1.0 + cos_val)
            K[i][j] = s
            K[j][i] = s
    return K


def beam_centroid_residuals(
    raw_vecs: Sequence[SparseVec],
    beam_vecs: Optional[Sequence[SparseVec]] = None,
    tol: float = 1e-15,
) -> List[Dict[object, float]]:
    """Moving-centroid residuals r_i = v_i - mean(beam_vecs).

    Strictly invariant to shared outer context and common drift shifts:
    (v_i + Delta) - mean(b_j + Delta) == v_i - mean(b_j).
    """
    if beam_vecs is None:
        beam_vecs = raw_vecs
    m = len(beam_vecs)
    centroid: Dict[object, float] = {}
    if m > 0:
        inv_m = 1.0 / float(m)
        for bv in beam_vecs:
            for k, val in bv.items():
                centroid[k] = centroid.get(k, 0.0) + float(val)
        for k in list(centroid.keys()):
            mv = centroid[k] * inv_m
            if abs(mv) <= tol:
                del centroid[k]
            else:
                centroid[k] = mv
    return [sparse_diff(rv, centroid, tol=tol) for rv in raw_vecs]


def jacobi_eigenvalues(
    A: Sequence[Sequence[float]],
    max_iter: int = 100,
    tol: float = 1e-12,
) -> List[float]:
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
    if k < 0:
        raise ValueError("k must be non-negative")
    ranked = sorted(range(len(cands)), key=lambda i: (ast_size(cands[i]), ast_to_str(cands[i])))
    return ranked[:k]


def select_greedy_vendi(cands: Sequence[ASTNode], vecs: Sequence[SparseVec], k: int) -> List[int]:
    n = len(cands)
    if n <= k:
        return list(range(n))
    K = build_signed_gram(vecs)
    tie_keys = [(ast_size(cands[i]), ast_to_str(cands[i])) for i in range(n)]
    first = min(range(n), key=lambda i: tie_keys[i])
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
                and tie_keys[i] < tie_keys[best_i]
            ):
                best_val = vs
                best_i = i
        assert best_i is not None
        selected.append(best_i)
        rem.remove(best_i)
    return selected


def select_residual_signed_kdpp(
    cands: Sequence[ASTNode],
    res_vecs: Sequence[SparseVec],
    k: int,
    beta: float = 0.35,
    eps: float = 1e-9,
) -> List[int]:
    """Baseline BLG-F42F0BD4 lazy-kernel Cholesky MAP k-DPP with signed cosine."""
    if len(cands) != len(res_vecs):
        raise ValueError("cands and res_vecs must have the same length")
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
    ref_c = min(costs)
    q = [math.exp(-beta * (c - ref_c)) for c in costs]
    norms = [_vec_norm(v) for v in res_vecs]
    d2 = [q[i] * q[i] * (1.0 + eps) for i in range(n)]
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
        v_best = res_vecs[best_i]
        n_best = norms[best_i]
        q_best = q[best_i]
        for i in range(n):
            if not chosen[i]:
                vi = res_vecs[i]
                ni = norms[i]
                if ni == 0.0 and n_best == 0.0:
                    k_ib = 1.0
                elif ni == 0.0 or n_best == 0.0:
                    k_ib = 0.0
                else:
                    k_ib = max(-1.0, min(1.0, _sparse_dot(vi, v_best) / (ni * n_best)))
                L_ib = q[i] * q_best * k_ib
                proj = sum(C[i][t] * c_best[t] for t in range(len(c_best)))
                ei = (L_ib - proj) / denom
                C[i].append(ei)
                d2[i] = max(0.0, d2[i] - ei * ei)
    return selected


def select_shifted_centroid_kdpp(
    cands: Sequence[ASTNode],
    raw_vecs: Sequence[SparseVec],
    beam_vecs: Optional[Sequence[SparseVec]] = None,
    k: int = 6,
    beta: float = 0.35,
    eps: float = 1e-9,
) -> List[int]:
    """Lazy-kernel incremental Cholesky MAP k-DPP with k_+ kernel & moving centroid.

    Computes beam centroid residuals r_i = v_i - mean(beam_vecs), evaluates only
    O(N * k) shifted-cosine kernel entries k_+(r_i, r_best) = (1 + cos(r_i, r_best)) / 2,
    updates Cholesky orthogonal projections in O(N * k^2) with zero eigendecompositions,
    and breaks ties canonically by (ast_size, ast_to_str) within 1e-12 tolerance.
    """
    if len(cands) != len(raw_vecs):
        raise ValueError("cands and raw_vecs must have the same length")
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
        return sorted(range(n), key=lambda i: (ast_size(cands[i]), ast_to_str(cands[i])))

    res_vecs = raw_vecs if beam_vecs is None else beam_centroid_residuals(raw_vecs, beam_vecs)
    costs = [ast_size(c) for c in cands]
    tie_keys = [(costs[i], ast_to_str(cands[i])) for i in range(n)]
    ref_c = min(costs)
    q = [math.exp(-beta * (c - ref_c)) for c in costs]
    norms = [_vec_norm(v) for v in res_vecs]
    d2 = [q[i] * q[i] * (1.0 + eps) for i in range(n)]
    C: List[List[float]] = [[] for _ in range(n)]
    selected: List[int] = []
    chosen = [False] * n

    for _ in range(k):
        rem = [i for i in range(n) if not chosen[i]]
        if not rem:
            break
        max_d2 = max(d2[i] for i in rem)
        if max_d2 <= 1e-15:
            best_i = min(rem, key=lambda i: tie_keys[i])
            selected.append(best_i)
            chosen[best_i] = True
            continue
        rel_floor = max_d2 * (1.0 - 1e-12)
        best_i = min((i for i in rem if d2[i] >= rel_floor), key=lambda i: tie_keys[i])
        best_d2 = d2[best_i]

        selected.append(best_i)
        chosen[best_i] = True
        denom = math.sqrt(best_d2)
        c_best = C[best_i]
        v_best = res_vecs[best_i]
        n_best = norms[best_i]
        q_best = q[best_i]
        c_len = len(c_best)

        for i in range(n):
            if not chosen[i]:
                vi = res_vecs[i]
                ni = norms[i]
                if ni == 0.0 and n_best == 0.0:
                    k_ib = 1.0
                elif ni == 0.0 or n_best == 0.0:
                    k_ib = 0.5
                else:
                    cos_val = max(-1.0, min(1.0, _sparse_dot(vi, v_best) / (ni * n_best)))
                    k_ib = 0.5 * (1.0 + cos_val)
                L_ib = q[i] * q_best * k_ib
                proj = sum(C[i][t] * c_best[t] for t in range(c_len))
                ei = (L_ib - proj) / denom
                C[i].append(ei)
                d2[i] = max(0.0, d2[i] - ei * ei)
    return selected


X, Y, Z, A, B = ("var", "x"), ("var", "y"), ("var", "z"), ("var", "a"), ("var", "b")
C0, C1, C2 = ("const", 0), ("const", 1), ("const", 2)

# (task_id, root_core, target_core_size) -> wrapped target = 2 * depth + target_core_size
ORIGINAL_10_TASKS: List[Tuple[str, ASTNode, int]] = [
    ("T01_diff_sq_cancel", ("add", ("mul", ("sub", A, B), ("add", A, B)), ("mul", B, B)), 3),
    ("T02_factor_cancel", ("sub", ("add", ("mul", X, A), ("mul", X, B)), ("mul", X, ("add", A, B))), 1),
    ("T03_distrib_sub", ("sub", ("mul", X, ("add", Y, C1)), ("mul", X, Y)), 1),
    ("T04_nested_cancel", ("sub", ("add", ("mul", A, X), ("add", ("mul", A, Y), Z)), ("mul", A, ("add", X, Y))), 1),
    ("T05_div_factor", ("div", ("add", ("mul", X, A), ("mul", X, B)), ("add", A, B)), 1),
    ("T06_sq_diff_div", ("div", ("sub", ("mul", A, A), ("mul", B, B)), ("add", A, B)), 3),
    ("T07_double_distrib", ("sub", ("mul", ("add", A, C1), ("add", B, C1)), ("add", ("mul", A, B), ("add", A, B))), 1),
    ("T08_assoc_cancel", ("sub", ("add", ("add", X, Y), Z), ("add", Y, X)), 1),
    ("T09_zero_mul_chain", ("add", ("mul", ("sub", ("add", X, Y), ("add", Y, X)), ("mul", A, B)), Z), 1),
    ("T10_neg_factor", ("add", ("mul", X, ("sub", A, B)), ("mul", X, ("sub", B, A))), 1),
]

NEW_4_ANTIPODAL_DRIFT_TASKS: List[Tuple[str, ASTNode, int]] = [
    (
        "T11_antipodal_sign_cancel",
        ("add", ("sub", ("mul", X, ("add", A, C1)), ("mul", X, A)), ("neg", X)),
        1,
    ),
    (
        "T12_antipodal_branch_div",
        ("div", ("add", ("mul", X, ("sub", A, B)), ("mul", X, ("add", A, B))), ("mul", C2, A)),
        1,
    ),
    (
        "T13_deep_drift_chain",
        ("add", ("sub", ("mul", ("add", X, Y), ("add", X, C1)), ("mul", X, ("add", X, Y))), ("neg", ("add", X, Y))),
        1,
    ),
    (
        "T14_double_neg_sq_drift",
        ("sub", ("div", ("sub", ("mul", X, X), ("mul", Y, Y)), ("sub", X, Y)), ("add", ("neg", ("neg", X)), Y)),
        1,
    ),
]

ALL_14_TASKS: List[Tuple[str, ASTNode, int]] = ORIGINAL_10_TASKS + NEW_4_ANTIPODAL_DRIFT_TASKS


def run_beam_eqsat(
    root_core: ASTNode,
    method: str,
    depth: int = 6,
    beam_width: int = 6,
    waves: int = 5,
    beta: float = 0.35,
) -> Dict[str, object]:
    root = wrap_context(root_core, depth=depth)
    root_wl = wl2_histogram(root)
    max_size = 33 + 2 * depth
    beam: List[ASTNode] = [root]
    best_size = ast_size(root)
    best_node = root
    shifted_vs1_vals: List[float] = []
    t0 = time.perf_counter()

    for _ in range(waves):
        beam_vecs = [wl2_histogram(b) for b in beam]
        pool = set(beam)
        for b in beam:
            pool.update(all_one_step_rewrites(b, max_size=max_size))
        cands = sorted(pool, key=lambda n: (ast_size(n), ast_to_str(n)))
        for c in cands:
            sz = ast_size(c)
            if sz < best_size:
                best_size = sz
                best_node = c
        raw_vecs = [wl2_histogram(c) for c in cands]
        root_res_vecs = [sparse_diff(v, root_wl) for v in raw_vecs]
        centroid_res_vecs = beam_centroid_residuals(raw_vecs, beam_vecs)

        if method == "top_k_cost":
            idx = select_top_k_cost(cands, beam_width)
        elif method == "uncentered_wl2_vendi":
            idx = select_greedy_vendi(cands, raw_vecs, beam_width)
        elif method == "residual_wl2_kdpp":
            idx = select_residual_signed_kdpp(cands, root_res_vecs, beam_width, beta=beta)
        elif method == "shifted_centroid_kdpp":
            idx = select_shifted_centroid_kdpp(cands, raw_vecs, beam_vecs, beam_width, beta=beta)
        else:
            raise ValueError(f"Unknown method: {method}")

        beam = [cands[i] for i in idx]
        K_eval = build_shifted_gram([centroid_res_vecs[i] for i in idx])
        shifted_vs1_vals.append(vendi_score_vs1(K_eval))

    dt_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "best_size": best_size,
        "mean_shifted_vs1": sum(shifted_vs1_vals) / len(shifted_vs1_vals),
        "dt_ms": dt_ms,
        "best_expr": ast_to_str(best_node),
    }


def _run_mathematical_verification_checks() -> Dict[str, object]:
    # 1. Antipodal collapse check: u and -u
    u = {"f1": 1.0, "f2": 2.0}
    neg_u = {"f1": -1.0, "f2": -2.0}
    ortho_v = {"f1": 2.0, "f2": -1.0}
    signed_anti = signed_cosine_sim(u, neg_u)
    shifted_anti = shifted_cosine_sim(u, neg_u)

    # Synthetic selection with equal-cost nodes: u, -u, and small-angle neighbor
    n1 = ("var", "p1")
    n2 = ("var", "p2")
    n3 = ("var", "p3")
    cands = [n1, n2, n3]
    raw_vecs = [u, neg_u, ortho_v]
    zero_beam = [{}]
    signed_sel = select_residual_signed_kdpp(cands, raw_vecs, k=2, beta=0.0)
    shifted_sel = select_shifted_centroid_kdpp(cands, raw_vecs, zero_beam, k=2, beta=0.0)

    # 2. Zero-norm trace=n & PSD check
    mixed_vecs = [{}, {}, u, neg_u, ortho_v]
    K_shifted = build_shifted_gram(mixed_vecs)
    diag_all_one = all(abs(K_shifted[i][i] - 1.0) <= 1e-12 for i in range(len(mixed_vecs)))
    trace_val = sum(K_shifted[i][i] for i in range(len(mixed_vecs)))
    eigs = jacobi_eigenvalues(K_shifted)
    min_eig = min(eigs)
    zero_zero = shifted_cosine_sim({}, {})
    zero_nonzero = shifted_cosine_sim({}, u)

    # 3. Shift & outer-context invariance check
    shift = {"ctx_shift_0": 100.0, "ctx_shift_1": -50.0, "f1": 7.0}
    base_beam = [u, ortho_v]
    shifted_raw = [{k: v.get(k, 0.0) + shift.get(k, 0.0) for k in set(v) | set(shift)} for v in raw_vecs]
    shifted_beam = [{k: v.get(k, 0.0) + shift.get(k, 0.0) for k in set(v) | set(shift)} for v in base_beam]
    r_orig = beam_centroid_residuals(raw_vecs, base_beam)
    r_shift = beam_centroid_residuals(shifted_raw, shifted_beam)
    max_shift_err = 0.0
    for a_vec, b_vec in zip(r_orig, r_shift):
        for k in set(a_vec) | set(b_vec):
            max_shift_err = max(max_shift_err, abs(a_vec.get(k, 0.0) - b_vec.get(k, 0.0)))

    # Outer context wrap invariance (depth=6 vs depth=16)
    core_a = ("add", X, Y)
    core_b = ("mul", X, Y)
    raw_d6 = [wl2_histogram(wrap_context(core_a, 6)), wl2_histogram(wrap_context(core_b, 6))]
    raw_d16 = [wl2_histogram(wrap_context(core_a, 16)), wl2_histogram(wrap_context(core_b, 16))]
    res_d6 = beam_centroid_residuals(raw_d6, raw_d6)
    res_d16 = beam_centroid_residuals(raw_d16, raw_d16)
    ctx_gram_diff = max(
        abs(build_shifted_gram(res_d6)[i][j] - build_shifted_gram(res_d16)[i][j])
        for i in range(2)
        for j in range(2)
    )

    # 4. Permutation invariance check
    perm_cands = [n3, n1, n2]
    perm_vecs = [ortho_v, u, neg_u]
    sel_orig_names = sorted(ast_to_str(cands[i]) for i in shifted_sel)
    sel_perm_names = sorted(
        ast_to_str(perm_cands[i])
        for i in select_shifted_centroid_kdpp(perm_cands, perm_vecs, zero_beam, k=2, beta=0.0)
    )

    return {
        "signed_cosine_antipodal": round(signed_anti, 6),
        "shifted_cosine_antipodal": round(shifted_anti, 6),
        "signed_kdpp_selected_indices_on_antipodal_set": signed_sel,
        "shifted_kdpp_selected_indices_on_antipodal_set": shifted_sel,
        "antipodal_collapse_fixed": (0 in shifted_sel and 1 in shifted_sel and 1 not in signed_sel),
        "zero_zero_sim": zero_zero,
        "zero_nonzero_sim": zero_nonzero,
        "gram_diag_all_one": diag_all_one,
        "gram_trace": round(trace_val, 6),
        "gram_min_eigenvalue": round(min_eig, 12),
        "gram_psd_verified": min_eig >= -1e-10,
        "mixed_gram_shifted_vs1": round(vendi_score_vs1(K_shifted), 6),
        "max_common_shift_invariance_error": max_shift_err,
        "depth6_vs_depth16_context_gram_diff": ctx_gram_diff,
        "permutation_invariant": sel_orig_names == sel_perm_names,
    }


def run_comparative_benchmark() -> Dict[str, object]:
    methods = [
        "top_k_cost",
        "uncentered_wl2_vendi",
        "residual_wl2_kdpp",
        "shifted_centroid_kdpp",
    ]
    depths = (6, 16)
    by_depth: Dict[str, Dict[str, object]] = {}

    for depth in depths:
        depth_summary: Dict[str, object] = {}
        for m in methods:
            solved_all = 0
            solved_orig10 = 0
            solved_new4 = 0
            sizes: List[int] = []
            vs1s: List[float] = []
            times: List[float] = []
            per_task: Dict[str, Dict[str, object]] = {}
            for idx_t, (task_id, core, target_core_sz) in enumerate(ALL_14_TASKS):
                target_sz = 2 * depth + target_core_sz
                res = run_beam_eqsat(core, m, depth=depth, beam_width=6, waves=5, beta=0.35)
                bsz = int(res["best_size"])
                is_solved = bsz <= target_sz
                if is_solved:
                    solved_all += 1
                    if idx_t < len(ORIGINAL_10_TASKS):
                        solved_orig10 += 1
                    else:
                        solved_new4 += 1
                sizes.append(bsz)
                vs1s.append(float(res["mean_shifted_vs1"]))
                times.append(float(res["dt_ms"]))
                per_task[task_id] = {
                    "solved": is_solved,
                    "best_size": bsz,
                    "target_size": target_sz,
                    "mean_shifted_vs1": round(float(res["mean_shifted_vs1"]), 4),
                    "dt_ms": round(float(res["dt_ms"]), 2),
                }
            depth_summary[m] = {
                "solved": solved_all,
                "total_tasks": len(ALL_14_TASKS),
                "solved_original_10": solved_orig10,
                "solved_new_4_antipodal_drift": solved_new4,
                "mean_best_size": round(sum(sizes) / len(sizes), 3),
                "mean_shifted_vs1": round(sum(vs1s) / len(vs1s), 4),
                "total_ms": round(sum(times), 2),
                "per_task": per_task,
            }
        by_depth[f"depth_{depth}"] = depth_summary

    checks = _run_mathematical_verification_checks()
    file_sha256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    return {
        "module": "tools/eqsat_shifted_centroid_kdpp_operator.py",
        "sha256": file_sha256,
        "verification_checks": checks,
        "comparative_benchmark": by_depth,
        "summary": by_depth["depth_6"],
    }


if __name__ == "__main__":
    print(json.dumps(run_comparative_benchmark(), indent=2))
