#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Hardened Centered Residual-Edit WL-2 AST Operator & Order-2 Vendi Score (VS_2 >= 3.0) Gate (v7.4).

Solves outer-context cone collapse and inner Name/Load residual-direction cone collapse in
evolutionary Python AST synthesis, while closing four spec-gaming and numerical vulnerabilities:
  1. Reachable-AST pruning strips dead post-terminator statements, constant-false branches, Pass,
     and standalone constant-expression docstrings before WL-2 subtree extraction.
  2. Active residual deduplication filters zero-edit base stubs (delta == 0) and collinear/exact
     Sybil clones prior to pool-mean centering, preventing zero-edit antipodal mirages.
  3. Simplex rank guard requires at least ceil(target_vs2) + 1 unique active residual candidates.
  4. Adaptive multi-sweep Jacobi eigensolver with IEEE-754 finite checks and Gershgorin disk
     lower-bound certification prevents false-PSD bypasses on large or non-finite Gram matrices.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from collections import Counter
from typing import Dict, List, Sequence, Tuple

_TERMINATORS = (ast.Return, ast.Raise, ast.Break, ast.Continue)


def _stable_tag(text: str) -> str:
    return hashlib.blake2b(text.encode('utf-8'), digest_size=8).hexdigest()


def _prune_stmt_list(stmts: List[ast.stmt]) -> List[ast.stmt]:
    """Strip unreachable statements after unconditional terminators and static no-op branches."""
    out: List[ast.stmt] = []
    for stmt in stmts:
        if isinstance(stmt, ast.Pass):
            continue
        if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Constant):
            continue
        if isinstance(stmt, ast.If) and isinstance(stmt.test, ast.Constant):
            branch = stmt.body if bool(stmt.test.value) else stmt.orelse
            for bstmt in _prune_stmt_list(branch):
                out.append(bstmt)
                if isinstance(bstmt, _TERMINATORS):
                    return out
            continue
        if isinstance(stmt, ast.While) and isinstance(stmt.test, ast.Constant) and not bool(stmt.test.value):
            for bstmt in _prune_stmt_list(stmt.orelse):
                out.append(bstmt)
                if isinstance(bstmt, _TERMINATORS):
                    return out
            continue
        pruned = _prune_ast_node(stmt)
        out.append(pruned)
        if isinstance(pruned, _TERMINATORS):
            break
    return out


def _prune_ast_node(node: ast.AST) -> ast.AST:
    for field_name in ('body', 'orelse', 'finalbody'):
        val = getattr(node, field_name, None)
        if isinstance(val, list) and all(isinstance(x, ast.stmt) for x in val):
            setattr(node, field_name, _prune_stmt_list(val))
    handlers = getattr(node, 'handlers', None)
    if isinstance(handlers, list):
        for h in handlers:
            if isinstance(getattr(h, 'body', None), list):
                h.body = _prune_stmt_list(h.body)
    cases = getattr(node, 'cases', None)
    if isinstance(cases, list):
        for c in cases:
            if isinstance(getattr(c, 'body', None), list):
                c.body = _prune_stmt_list(c.body)
    for child in ast.iter_child_nodes(node):
        if not isinstance(child, ast.stmt):
            _prune_ast_node(child)
    return node


def wl2_ast_histogram(source: str, *, prune_dead_code: bool = True) -> Counter[str]:
    """Extract 2-hop Weisfeiler-Lehman (WL-2) subtree multiset from reachable Python AST."""
    tree = ast.parse(source)
    if prune_dead_code:
        _prune_ast_node(tree)
    nodes: List[ast.AST] = []
    children_map: Dict[int, List[int]] = {}

    def walk(node: ast.AST) -> int:
        idx = len(nodes)
        nodes.append(node)
        ch = [walk(c) for c in ast.iter_child_nodes(node)]
        children_map[idx] = ch
        return idx

    walk(tree)
    labels_0 = [type(n).__name__ for n in nodes]
    labels_1 = [
        _stable_tag(f'{labels_0[i]}|{",".join(sorted(labels_0[c] for c in children_map[i]))}')
        for i in range(len(nodes))
    ]
    labels_2 = [
        _stable_tag(f'{labels_1[i]}|{",".join(sorted(labels_1[c] for c in children_map[i]))}')
        for i in range(len(nodes))
    ]
    hist: Counter[str] = Counter()
    for lbl in labels_0:
        hist[f'L0:{lbl}'] += 1
    for lbl in labels_1:
        hist[f'L1:{lbl}'] += 1
    for lbl in labels_2:
        hist[f'L2:{lbl}'] += 1
    return hist


def residual_edit_vector(base_hist: Counter[str], cand_hist: Counter[str]) -> Dict[str, float]:
    """Signed edit residual delta_phi = phi(cand) - phi(base)."""
    keys = set(base_hist.keys()) | set(cand_hist.keys())
    vec: Dict[str, float] = {}
    for k in keys:
        diff = float(cand_hist.get(k, 0) - base_hist.get(k, 0))
        if diff != 0.0:
            vec[k] = diff
    return vec


def deduplicate_active_residuals(
    vectors: Sequence[Dict[str, float]], tol: float = 1e-12
) -> Tuple[List[Dict[str, float]], int, int]:
    """Remove zero-edit base stubs and exact/collinear residual clones prior to centering."""
    unique_vecs: List[Dict[str, float]] = []
    seen_rays: set[str] = set()
    zero_edit_count = 0
    duplicate_clone_count = 0
    for vec in vectors:
        norm = math.sqrt(sum(v * v for v in vec.values()))
        if norm <= tol:
            zero_edit_count += 1
            continue
        sig = '|'.join(
            f'{k}:{round(val / norm, 9):.9f}'
            for k, val in sorted(vec.items())
            if abs(val / norm) > 1e-9
        )
        if sig in seen_rays:
            duplicate_clone_count += 1
            continue
        seen_rays.add(sig)
        unique_vecs.append(vec)
    return unique_vecs, zero_edit_count, duplicate_clone_count


def center_vectors(vectors: Sequence[Dict[str, float]]) -> List[Dict[str, float]]:
    """Subtract pool mean vector so shared edit-direction cones (e.g. Name/Load) cancel out."""
    n = len(vectors)
    if n == 0:
        return []
    mean_vec: Dict[str, float] = {}
    for v in vectors:
        for k, val in v.items():
            mean_vec[k] = mean_vec.get(k, 0.0) + val
    for k in list(mean_vec.keys()):
        mean_vec[k] /= n
    centered: List[Dict[str, float]] = []
    for v in vectors:
        cv: Dict[str, float] = {}
        for k in set(v.keys()) | set(mean_vec.keys()):
            d = v.get(k, 0.0) - mean_vec.get(k, 0.0)
            if abs(d) > 1e-12:
                cv[k] = d
        centered.append(cv)
    return centered


def _cosine_gram(vectors: Sequence[Dict[str, float]]) -> List[List[float]]:
    n = len(vectors)
    norms = [math.sqrt(sum(v * v for v in vec.values())) for vec in vectors]
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            if i == j:
                val = 1.0 if norms[i] > 0.0 else 0.0
            elif norms[i] == 0.0 or norms[j] == 0.0:
                val = 0.0
            else:
                vi, vj = vectors[i], vectors[j]
                if len(vi) > len(vj):
                    vi, vj = vj, vi
                dot = sum(val * vj[k] for k, val in vi.items() if k in vj)
                val = max(-1.0, min(1.0, dot / (norms[i] * norms[j])))
            gram[i][j] = gram[j][i] = val
    return gram


def vendi_vs2_from_gram(gram: Sequence[Sequence[float]], psd_tol: float = 1e-9) -> Tuple[float, float]:
    """Compute exact Order-2 Vendi Score VS_2 = (tr(K))^2 / tr(K^2) and certified min eigenvalue."""
    n = len(gram)
    if n == 0:
        return 0.0, 0.0
    if any(len(row) != n for row in gram):
        return -1.0, float('-inf')
    a: List[List[float]] = []
    for i in range(n):
        row: List[float] = []
        for j in range(n):
            gij = float(gram[i][j])
            gji = float(gram[j][i])
            if not (math.isfinite(gij) and math.isfinite(gji)):
                return -1.0, float('-inf')
            row.append(0.5 * (gij + gji))
        a.append(row)
    tr_k = sum(a[i][i] for i in range(n))
    tr_k2 = sum(a[i][j] * a[i][j] for i in range(n) for j in range(n))
    max_rotations = max(120, 15 * n * max(1, n - 1) // 2)
    for _ in range(max_rotations):
        p, q, mx = 0, 1, 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > mx:
                    mx, p, q = abs(a[i][j]), i, j
        if mx < 1e-13:
            break
        th = math.pi / 4.0 if abs(a[p][p] - a[q][q]) < 1e-15 else 0.5 * math.atan2(2.0 * a[p][q], a[p][p] - a[q][q])
        cs, sn = math.cos(th), math.sin(th)
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = cs * akp + sn * akq
                a[k][q] = a[q][k] = -sn * akp + cs * akq
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        a[p][p] = cs * cs * app + 2.0 * cs * sn * apq + sn * sn * aqq
        a[q][q] = sn * sn * app - 2.0 * cs * sn * apq + cs * cs * aqq
        a[p][q] = a[q][p] = 0.0
    min_eig = min(
        a[i][i] - sum(abs(a[i][j]) for j in range(n) if j != i)
        for i in range(n)
    )
    if min_eig < -psd_tol:
        return -1.0, round(min_eig, 12)
    vs2 = (tr_k * tr_k / tr_k2) if tr_k2 > 1e-18 else 0.0
    return round(vs2, 6), round(min_eig, 12)


def evaluate_ast_pool(
    base_source: str,
    candidate_sources: Sequence[str],
    target_vs2: float = 3.0,
    *,
    prune_dead_code: bool = True,
    deduplicate_residuals: bool = True,
) -> dict:
    """Hardened 3-stage ablation: Raw WL-2 vs Uncentered Residual-Edit vs Centered Residual-Edit."""
    base_hist = wl2_ast_histogram(base_source, prune_dead_code=prune_dead_code)
    cand_hists = [wl2_ast_histogram(src, prune_dead_code=prune_dead_code) for src in candidate_sources]
    raw_vecs = [{k: float(v) for k, v in h.items()} for h in cand_hists]
    res_vecs = [residual_edit_vector(base_hist, h) for h in cand_hists]
    if deduplicate_residuals:
        active_unique_vecs, zero_edit_count, duplicate_clone_count = deduplicate_active_residuals(res_vecs)
    else:
        active_unique_vecs = list(res_vecs)
        zero_edit_count = sum(1 for v in res_vecs if not v)
        duplicate_clone_count = 0
    centered_res_vecs = center_vectors(active_unique_vecs)

    raw_vs2, raw_min_eig = vendi_vs2_from_gram(_cosine_gram(raw_vecs))
    uncentered_vs2, uncentered_min_eig = vendi_vs2_from_gram(_cosine_gram(res_vecs))
    centered_vs2, centered_min_eig = vendi_vs2_from_gram(_cosine_gram(centered_res_vecs))
    min_active_for_target = max(1, int(math.ceil(target_vs2)) + 1) if target_vs2 > 0.0 else 1

    return {
        'pool_size': len(candidate_sources),
        'unique_active_count': len(active_unique_vecs),
        'zero_edit_count': zero_edit_count,
        'duplicate_clone_count': duplicate_clone_count,
        'target_vs2': target_vs2,
        'raw_wl2_vs2': raw_vs2,
        'raw_min_eig': raw_min_eig,
        'raw_gate_pass': raw_vs2 >= target_vs2,
        'uncentered_residual_vs2': uncentered_vs2,
        'uncentered_min_eig': uncentered_min_eig,
        'uncentered_gate_pass': uncentered_vs2 >= target_vs2,
        'centered_residual_vs2': centered_vs2,
        'centered_min_eig': centered_min_eig,
        'centered_gate_pass': centered_vs2 >= target_vs2 and len(active_unique_vecs) >= min_active_for_target,
        'vs2_gain_over_raw': round(centered_vs2 / raw_vs2, 4) if raw_vs2 > 0 else 0.0,
    }


_SHARED_BOILERPLATE = '''
def validate_and_log(records, cfg, audit_sink):
    if records is None:
        raise ValueError("missing records")
    cleaned = []
    for idx, item in enumerate(records):
        if not isinstance(item, dict):
            continue
        key = str(item.get("id", idx)).strip()
        val = int(item.get("weight", 0))
        if val < 0:
            val = 0
        cleaned.append((key, val))
    meta = {"count": len(cleaned), "mode": cfg.get("mode", "std"), "ver": 2}
    audit_sink.append(meta)
    return cleaned

def compute_score(n, cfg, audit_sink):
    _ = validate_and_log([{"id": "k", "weight": n}], cfg, audit_sink)
'''

BENCHMARK_BASE = _SHARED_BOILERPLATE + '''    return n
'''

BENCHMARK_CANDIDATES = [
    _SHARED_BOILERPLATE + '''    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a
''',
    _SHARED_BOILERPLATE + '''    memo = {0: 0, 1: 1}
    def rec(k):
        if k not in memo:
            memo[k] = rec(k - 1) + rec(k - 2)
        return memo[k]
    return rec(n)
''',
    _SHARED_BOILERPLATE + '''    def fd(k):
        if k == 0:
            return (0, 1)
        x, y = fd(k >> 1)
        c = x * ((y << 1) - x)
        d = x * x + y * y
        return (d, c + d) if (k & 1) else (c, d)
    return fd(n)[0]
''',
    _SHARED_BOILERPLATE + '''    def gen():
        x, y = 0, 1
        while True:
            yield x
            x, y = y, x + y
    it = gen()
    ans = 0
    for _ in range(n + 1):
        ans = next(it)
    return ans
''',
    _SHARED_BOILERPLATE + '''    table = [0, 1]
    try:
        while len(table) <= n:
            table.append(table[-1] + table[-2])
        return table[n]
    except IndexError:
        return 0
''',
    _SHARED_BOILERPLATE + '''    class Stepper:
        def __init__(self):
            self.p, self.q = 0, 1
        def step(self):
            self.p, self.q = self.q, self.p + self.q
    st = Stepper()
    for _ in range(n):
        st.step()
    return st.p
''',
]
