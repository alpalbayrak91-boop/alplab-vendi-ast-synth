# SPDX-License-Identifier: MIT
"""AlpLab KONU-4-ONCU-ARGE-VITRIN: Deterministic AST Parsimony & Vendi-Pareto Selector.

Evaluates deterministic AST canonicalization + parsimony penalties combined with
Exact Rank-1 Frobenius Vendi-Pareto selection (alpha=2.0) vs. uncanonicalized
baselines on synthetic bin-packing and multi-modal AST candidate pools.
Zero external dependencies (Python stdlib only).
Currency in comments/strings strictly uses USD without symbol.
"""
from __future__ import annotations

import ast
import copy
import hashlib
import json
import math
import random
import time
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Set, Tuple


ALLOWED_PURE_NODES = (
    ast.Module,
    ast.FunctionDef,
    ast.arguments,
    ast.arg,
    ast.Return,
    ast.Assign,
    ast.AugAssign,
    ast.If,
    ast.Name,
    ast.Load,
    ast.Store,
    ast.Constant,
    ast.BinOp,
    ast.UnaryOp,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.Div,
    ast.FloorDiv,
    ast.Mod,
    ast.Pow,
    ast.UAdd,
    ast.USub,
    ast.IfExp,
    ast.Compare,
    ast.Lt,
    ast.LtE,
    ast.Gt,
    ast.GtE,
    ast.Eq,
    ast.NotEq,
    ast.BoolOp,
    ast.And,
    ast.Or,
)

COMMUTATIVE_BINOPS = (ast.Add, ast.Mult)


@dataclass
class CandidateAST:
    cand_id: str
    family: str
    source: str
    raw_quality: float
    behav_vec: List[float]


def verify_pure_ast(tree: ast.AST) -> bool:
    return all(isinstance(node, ALLOWED_PURE_NODES) for node in ast.walk(tree))


def _count_nodes(tree: ast.AST) -> int:
    return sum(1 for _ in ast.walk(tree))


def _fold_constants_and_identities(node: ast.AST) -> ast.AST:
    if isinstance(node, ast.BinOp):
        node.left = _fold_constants_and_identities(node.left)
        node.right = _fold_constants_and_identities(node.right)
        if (
            isinstance(node.left, ast.Constant)
            and isinstance(node.right, ast.Constant)
            and isinstance(node.left.value, (int, float))
            and isinstance(node.right.value, (int, float))
            and not isinstance(node.left.value, bool)
            and not isinstance(node.right.value, bool)
        ):
            lv, rv = node.left.value, node.right.value
            if isinstance(node.op, ast.Add):
                return ast.Constant(value=lv + rv)
            if isinstance(node.op, ast.Sub):
                return ast.Constant(value=lv - rv)
            if isinstance(node.op, ast.Mult):
                return ast.Constant(value=lv * rv)
            if isinstance(node.op, ast.Div) and rv != 0:
                return ast.Constant(value=lv / rv)
            if isinstance(node.op, ast.FloorDiv) and rv != 0:
                return ast.Constant(value=lv // rv)
        if isinstance(node.op, ast.Add):
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                return node.left
            if isinstance(node.left, ast.Constant) and node.left.value == 0:
                return node.right
        elif isinstance(node.op, ast.Sub):
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                return node.left
        elif isinstance(node.op, ast.Mult):
            if isinstance(node.right, ast.Constant) and node.right.value == 1:
                return node.left
            if isinstance(node.left, ast.Constant) and node.left.value == 1:
                return node.right
            if isinstance(node.right, ast.Constant) and node.right.value == 0:
                return ast.Constant(value=0)
            if isinstance(node.left, ast.Constant) and node.left.value == 0:
                return ast.Constant(value=0)
        elif isinstance(node.op, ast.Div):
            if isinstance(node.right, ast.Constant) and node.right.value == 1:
                return node.left
        return node

    if isinstance(node, ast.UnaryOp):
        node.operand = _fold_constants_and_identities(node.operand)
        if isinstance(node.op, ast.UAdd):
            return node.operand
        if (
            isinstance(node.op, ast.USub)
            and isinstance(node.operand, ast.Constant)
            and isinstance(node.operand.value, (int, float))
            and not isinstance(node.operand.value, bool)
        ):
            return ast.Constant(value=-node.operand.value)
        return node

    if isinstance(node, ast.IfExp):
        node.test = _fold_constants_and_identities(node.test)
        node.body = _fold_constants_and_identities(node.body)
        node.orelse = _fold_constants_and_identities(node.orelse)
        if isinstance(node.test, ast.Constant):
            return node.body if bool(node.test.value) else node.orelse
        return node

    for field, val in ast.iter_fields(node):
        if isinstance(val, ast.AST):
            setattr(node, field, _fold_constants_and_identities(val))
        elif isinstance(val, list):
            updated = []
            for item in val:
                updated.append(_fold_constants_and_identities(item) if isinstance(item, ast.AST) else item)
            setattr(node, field, updated)
    return node


def _collect_loads(node: ast.AST) -> Set[str]:
    return {
        sub.id
        for sub in ast.walk(node)
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load)
    }


def _prune_dead_stmts(stmts: List[ast.stmt]) -> List[ast.stmt]:
    reachable: List[ast.stmt] = []
    for st in stmts:
        if (
            isinstance(st, ast.Assign)
            and len(st.targets) == 1
            and isinstance(st.targets[0], ast.Name)
            and isinstance(st.value, ast.Name)
            and st.targets[0].id == st.value.id
        ):
            continue
        if isinstance(st, ast.If):
            test_f = _fold_constants_and_identities(st.test)
            if isinstance(test_f, ast.Constant):
                branch = st.body if bool(test_f.value) else st.orelse
                for sub_st in _prune_dead_stmts(branch):
                    reachable.append(sub_st)
                    if isinstance(sub_st, ast.Return):
                        break
                if reachable and isinstance(reachable[-1], ast.Return):
                    break
                continue
            st.body = _prune_dead_stmts(st.body)
            st.orelse = _prune_dead_stmts(st.orelse)
        reachable.append(st)
        if isinstance(st, ast.Return):
            break

    live: Set[str] = set()
    kept_rev: List[ast.stmt] = []
    for st in reversed(reachable):
        if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
            t_name = st.targets[0].id
            has_call = any(isinstance(sub, ast.Call) for sub in ast.walk(st.value))
            if t_name not in live and not has_call:
                continue
            live.discard(t_name)
            live.update(_collect_loads(st.value))
            kept_rev.append(st)
        else:
            live.update(_collect_loads(st))
            kept_rev.append(st)
    kept_rev.reverse()
    return kept_rev


def _alpha_normalize(tree: ast.AST) -> ast.AST:
    renames: Dict[str, str] = {}

    def map_name(name: str) -> str:
        if name not in renames:
            renames[name] = f"v{len(renames)}"
        return renames[name]

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            node.name = "fn"
            for arg in node.args.args:
                arg.arg = map_name(arg.arg)
    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            node.id = map_name(node.id)
    return tree


def canonicalize_ast_source(source: str, canonicalize: bool = True) -> Tuple[ast.AST, Dict[str, Any]]:
    tree = ast.parse(source)
    if not verify_pure_ast(tree):
        raise ValueError("Candidate source contains disallowed AST nodes")
    raw_nodes = _count_nodes(tree)
    if not canonicalize:
        return tree, {
            "raw_nodes": raw_nodes,
            "canon_nodes": raw_nodes,
            "intron_nodes": 0,
            "intron_bloat_ratio": 0.0,
        }
    work = copy.deepcopy(tree)
    work = _fold_constants_and_identities(work)
    if isinstance(work, ast.Module):
        for stmt in work.body:
            if isinstance(stmt, ast.FunctionDef):
                stmt.body = _prune_dead_stmts(stmt.body)
        work.body = _prune_dead_stmts(work.body)
    work = _fold_constants_and_identities(work)
    work = _alpha_normalize(work)
    ast.fix_missing_locations(work)
    canon_nodes = _count_nodes(work)
    intron_nodes = max(0, raw_nodes - canon_nodes)
    bloat_ratio = intron_nodes / max(raw_nodes, 1)
    return work, {
        "raw_nodes": raw_nodes,
        "canon_nodes": canon_nodes,
        "intron_nodes": intron_nodes,
        "intron_bloat_ratio": round(bloat_ratio, 6),
    }


def wl2_ast_features(tree: ast.AST) -> Dict[str, float]:
    feats: Dict[str, float] = {}
    for node in ast.walk(tree):
        p = type(node).__name__
        feats[f"N:{p}"] = feats.get(f"N:{p}", 0.0) + 1.0
        for ch in ast.iter_child_nodes(node):
            c = type(ch).__name__
            feats[f"E:{p}->{c}"] = feats.get(f"E:{p}->{c}", 0.0) + 1.0
            for gch in ast.iter_child_nodes(ch):
                g = type(gch).__name__
                feats[f"P:{p}->{c}->{g}"] = feats.get(f"P:{p}->{c}->{g}", 0.0) + 1.0
    return feats


def _cosine_kernel(feat_dicts: Sequence[Dict[str, float]]) -> List[List[float]]:
    n = len(feat_dicts)
    norms = [math.sqrt(sum(v * v for v in d.values())) for d in feat_dicts]
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        ni, di = norms[i], feat_dicts[i]
        for j in range(i + 1, n):
            nj, dj = norms[j], feat_dicts[j]
            if ni <= 1e-12 or nj <= 1e-12:
                sim = 0.0
            else:
                dot = sum(v * dj[k] for k, v in di.items() if k in dj)
                sim = max(-1.0, min(1.0, dot / (ni * nj)))
            mat[i][j] = mat[j][i] = sim
    return mat


def _rbf_kernel(vecs: Sequence[Sequence[float]], sigma: float = 1.5) -> List[List[float]]:
    n = len(vecs)
    denom = 2.0 * max(sigma, 1e-9) ** 2
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        vi = vecs[i]
        for j in range(i + 1, n):
            vj = vecs[j]
            sq = sum((a - b) * (a - b) for a, b in zip(vi, vj))
            mat[i][j] = mat[j][i] = math.exp(-sq / denom)
    return mat


def parsimony_quality(raw_q: float, stats: Dict[str, Any], lam_intron: float = 0.35, lam_size: float = 0.05, target_nodes: int = 24) -> float:
    bloat = float(stats.get("intron_bloat_ratio", 0.0))
    c_nodes = int(stats.get("canon_nodes", 0))
    excess = max(0.0, float(c_nodes - target_nodes)) / float(max(target_nodes, 1))
    return max(0.0, min(1.0, float(raw_q) - lam_intron * bloat - lam_size * excess))


def select_rank1_vendi_pareto(
    kernel: Sequence[Sequence[float]],
    qualities: Sequence[float],
    k: int,
    beta: float = 0.55,
) -> Dict[str, Any]:
    n = len(kernel)
    if k <= 0 or k > n:
        raise ValueError("Invalid k")
    t0 = time.perf_counter()
    selected: List[int] = []
    remaining: List[int] = list(range(n))
    sq_sum: List[float] = [0.0] * n
    frob_sq = 0.0
    vs2_cur = 0.0
    for step in range(k):
        m_new = step + 1
        m_sq = float(m_new * m_new)
        if step == 0:
            best_idx = max(remaining, key=lambda idx: (qualities[idx], -idx))
        else:
            best_idx = -1
            best_val = -1e18
            for c in remaining:
                diag_sq = kernel[c][c] * kernel[c][c]
                f_new = frob_sq + 2.0 * sq_sum[c] + diag_sq
                vs2_new = m_sq / f_new
                delta_vs2 = vs2_new - vs2_cur
                val = (1.0 - beta) * qualities[c] + beta * delta_vs2
                if val > best_val + 1e-15 or (abs(val - best_val) <= 1e-15 and c < best_idx):
                    best_val = val
                    best_idx = c
        diag_w = kernel[best_idx][best_idx] * kernel[best_idx][best_idx]
        frob_sq = frob_sq + 2.0 * sq_sum[best_idx] + diag_w
        vs2_cur = m_sq / frob_sq
        selected.append(best_idx)
        remaining.remove(best_idx)
        row_w = kernel[best_idx]
        for u in remaining:
            kv = row_w[u]
            sq_sum[u] += kv * kv
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    return {
        "selected_indices": selected,
        "vs2_exact": round(vs2_cur, 6),
        "mean_quality": round(sum(qualities[i] for i in selected) / k, 6),
        "elapsed_ms": round(elapsed_ms, 4),
    }


def eval_binpack(fn: Callable[[float, float, float], float], instances: List[Tuple[int, List[int]]]) -> float:
    total_bins = 0
    for cap, items in instances:
        bins: List[int] = []
        for w in items:
            best_i, best_sc = -1, -1e18
            for idx, rem in enumerate(bins):
                if rem >= w:
                    sc = float(fn(rem, w, cap))
                    if sc > best_sc:
                        best_sc, best_i = sc, idx
            if best_i == -1:
                bins.append(cap - w)
            else:
                bins[best_i] -= w
        total_bins += len(bins)
    return total_bins / len(instances)


def run_experiment() -> Dict[str, Any]:
    rng = random.Random(20261123)
    instances = [(100, [rng.randint(15, 72) for _ in range(28)]) for _ in range(20)]
    probes = [(r, w, 100.0) for r in (25.0, 50.0, 75.0, 95.0) for w in (15.0, 30.0, 45.0, 65.0) if r >= w]
    specs = [
        ("best_fit", "fit", "def score(rem, w, cap):\n    return -(rem - w)\n", 0.92),
        ("best_fit_clone_bloat", "fit", "def score_c1(rem, w, cap):\n    _pad = (rem + 0) * 1 + (cap * 0)\n    return -((rem - w) + 0)\n    return -999.0\n", 0.94),
        ("pade_fit", "pade", "def score(rem, w, cap):\n    return 100.0 / (((rem - w) * (rem - w) + 9.0) ** 0.5)\n", 0.95),
        ("pade_clone_bloat", "pade", "def score_c2(rem, w, cap):\n    _z = (w * 1) - 0\n    return 100.0 / (((rem - w) * (rem - w) + 9.0) + 0.0) ** 0.5\n", 0.97),
        ("slack_balance", "slack", "def score(rem, w, cap):\n    return (rem - w) * 1.2 - w * 0.1\n", 0.90),
        ("slack_clone_bloat", "slack", "def score_c3(rem, w, cap):\n    _x = rem + 0\n    return ((rem - w) * 1.2 - w * 0.1) * 1.0\n", 0.92),
        ("ratio_cap", "ratio", "def score(rem, w, cap):\n    return (w * w) / (rem + 1.0) if w >= 35.0 else -(rem - w) * 0.4\n", 0.93),
        ("ratio_clone_bloat", "ratio", "def score_c4(rem, w, cap):\n    _y = cap - 0\n    return ((w * w) / (rem + 1.0) if w >= 35.0 else -(rem - w) * 0.4) + 0.0\n", 0.95),
    ]
    cands: List[CandidateAST] = []
    for cid, fam, src, rq in specs:
        tree = ast.parse(src)
        ns: Dict[str, Any] = {}
        exec(compile(tree, f"<{cid}>", "exec"), {"__builtins__": {}}, ns)
        fn = next(v for v in ns.values() if callable(v))
        avg_bins = eval_binpack(fn, instances)
        bvec = [float(fn(r, w, c)) / 100.0 for (r, w, c) in probes]
        cands.append(CandidateAST(cid, fam, src, rq, bvec))

    raw_feats, raw_q, raw_bloat = [], [], []
    can_feats, can_q, can_bloat = [], [], []
    for c in cands:
        t_raw, st_raw = canonicalize_ast_source(c.source, canonicalize=False)
        t_can, st_can = canonicalize_ast_source(c.source, canonicalize=True)
        raw_feats.append(wl2_ast_features(t_raw))
        can_feats.append(wl2_ast_features(t_can))
        raw_q.append(parsimony_quality(c.raw_quality, st_raw))
        can_q.append(parsimony_quality(c.raw_quality, st_can))
        raw_bloat.append(st_raw["intron_bloat_ratio"])
        can_bloat.append(st_can["intron_bloat_ratio"])

    b_gram = _rbf_kernel([c.behav_vec for c in cands], sigma=1.5)
    s_raw = _cosine_kernel(raw_feats)
    s_can = _cosine_kernel(can_feats)
    k_raw = [[0.55 * s_raw[i][j] + 0.45 * b_gram[i][j] for j in range(len(cands))] for i in range(len(cands))]
    k_can = [[0.55 * s_can[i][j] + 0.45 * b_gram[i][j] for j in range(len(cands))] for i in range(len(cands))]

    sel_raw = select_rank1_vendi_pareto(k_raw, raw_q, k=4, beta=0.55)
    sel_can = select_rank1_vendi_pareto(k_can, can_q, k=4, beta=0.55)

    picked_raw = [cands[i].cand_id for i in sel_raw["selected_indices"]]
    picked_can = [cands[i].cand_id for i in sel_can["selected_indices"]]
    clones_raw = sum(1 for cid in picked_raw if "clone" in cid)
    clones_can = sum(1 for cid in picked_can if "clone" in cid)
    fams_raw = len({cands[i].family for i in sel_raw["selected_indices"]})
    fams_can = len({cands[i].family for i in sel_can["selected_indices"]})

    out = {
        "k_selected": 4,
        "picked_raw": picked_raw,
        "picked_can": picked_can,
        "clones_picked_raw": clones_raw,
        "clones_picked_can": clones_can,
        "distinct_families_raw": fams_raw,
        "distinct_families_can": fams_can,
        "vs2_raw": sel_raw["vs2_exact"],
        "vs2_can": sel_can["vs2_exact"],
        "mean_q_raw": sel_raw["mean_quality"],
        "mean_q_can": sel_can["mean_quality"],
        "mean_bloat_picked_raw": round(sum(raw_bloat[i] for i in sel_raw["selected_indices"]) / 4.0, 4),
        "mean_bloat_picked_can": round(sum(can_bloat[i] for i in sel_can["selected_indices"]) / 4.0, 4),
        "elapsed_ms_can": sel_can["elapsed_ms"],
        "marginal_cost_usd": 0.0,
    }
    out["sha256"] = hashlib.sha256(json.dumps(out, sort_keys=True).encode("utf-8")).hexdigest()
    return out


if __name__ == "__main__":
    print(json.dumps(run_experiment(), indent=2, sort_keys=True))
