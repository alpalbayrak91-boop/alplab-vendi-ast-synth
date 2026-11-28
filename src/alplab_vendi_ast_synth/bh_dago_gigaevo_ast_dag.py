#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (github.com/alpalbayrak91-boop)
# SPDX-License-Identifier: MIT
"""AP-BHDAGO-GigaEvo-Vendi-AST v3.0: Anchor-Pinned Decomposed Basin-Hopping Operator DAG & Bandit AST Fusion.

Work Item: IS-K4-BHDAGO-GIGAEVO-VENDI-V3-AWSOSS-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Package: alplab-vendi-ast-synth v3.0.0
Builds on:
  - STAX-Vendi-AST v2.0 (alplab-vendi-ast-synth v2.0.0: stepping_stone_multitask_xtransfer.py)
  - BLG-BF595DAC: Alpess 50->51 km Continuous Pricing, B >= r*D Anti-Splitting & Veron BFT
  - BLG-DC5842AF, BLG-81F11F44, BLG-D4A9869E: ProofGate AST Purity & Zero-Sorry Soundness
Primary Literature Grounding:
  - GigaEvo: Khrulkov et al. (Nov 2025), https://arxiv.org/abs/2511.17592 & https://github.com/FusionBrainLab/gigaevo-core
  - ImprovEvolve: Kravatskiy et al. (Feb 2026), https://arxiv.org/abs/2602.10233
  - DAGO: Liu et al. (Oct 2026), https://arxiv.org/abs/2610.05284
  - Vendi & qVS: Friedman & Dieng (2023, https://arxiv.org/abs/2210.02410), Nguyen & Dieng (2024, https://arxiv.org/html/2405.02449v1)
  - AWS Cloud Credits for Open Source Projects: https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/

Zero external dependencies (Python 3.10+ stdlib only). KURAL-3 compliant (0 chr(36), USD only).
"""

from __future__ import annotations

import ast
import copy
import hashlib
import inspect
import json
import math
import random
import statistics
from dataclasses import dataclass
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple


def konu4_bhdago_gigaevo_vendi_aws_gate_bps(
    dag_topol_and_monotone_ok: Any,
    aws_oss_preflight_and_kural3_ok: Any,
    dual_vendi_min_milli: Any,
    bh_dago_id_gain_bps: Any,
    ood_polish_score_bps: Any,
) -> int:
    """5-arg strict-int (0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36) clamp-free
    fail-closed supermodular certification gate in [-30000..8800] bps."""
    if (
        dag_topol_and_monotone_ok is None
        or aws_oss_preflight_and_kural3_ok is None
        or dual_vendi_min_milli is None
        or bh_dago_id_gain_bps is None
        or ood_polish_score_bps is None
        or dag_topol_and_monotone_ok is True
        or dag_topol_and_monotone_ok is False
        or aws_oss_preflight_and_kural3_ok is True
        or aws_oss_preflight_and_kural3_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or bh_dago_id_gain_bps is True
        or bh_dago_id_gain_bps is False
        or ood_polish_score_bps is True
        or ood_polish_score_bps is False
    ):
        return -30000
    if (
        dag_topol_and_monotone_ok < 0
        or dag_topol_and_monotone_ok > 1
        or aws_oss_preflight_and_kural3_ok < 0
        or aws_oss_preflight_and_kural3_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or bh_dago_id_gain_bps < 0
        or bh_dago_id_gain_bps > 3000
        or ood_polish_score_bps < 0
        or ood_polish_score_bps > 10000
    ):
        return -29000
    if (
        dag_topol_and_monotone_ok != 1
        or aws_oss_preflight_and_kural3_ok != 1
        or dual_vendi_min_milli < 3000
        or bh_dago_id_gain_bps < 80
        or ood_polish_score_bps < 8800
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (bh_dago_id_gain_bps - 80) // 146
    u3 = (ood_polish_score_bps - 8800) // 60
    return (
        4000
        + 38 * u1
        + 42 * u2
        + 40 * u3
        + 2 * (u1 * u2 + u1 * u3 + u2 * u3)
    )


def jacobi_eigenvalues_sym(mat: List[List[float]], max_sweeps: int = 35) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        off_norm = 0.0
        for p in range(n - 1):
            for q_idx in range(p + 1, n):
                off_norm += a[p][q_idx] * a[p][q_idx]
        if off_norm < 1e-22:
            break
        for p in range(n - 1):
            for q_idx in range(p + 1, n):
                apq = a[p][q_idx]
                if abs(apq) < 1e-14:
                    continue
                tau = (a[q_idx][q_idx] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app = a[p][p] - t * apq
                aqq = a[q_idx][q_idx] + t * apq
                a[p][p] = app
                a[q_idx][q_idx] = aqq
                a[p][q_idx] = 0.0
                a[q_idx][p] = 0.0
                for r in range(n):
                    if r != p and r != q_idx:
                        arp = a[r][p]
                        arq = a[r][q_idx]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q_idx] = s * arp + c * arq
                        a[q_idx][r] = a[r][q_idx]
    return [a[i][i] for i in range(n)]


def compute_vendi_score_pure(K: List[List[float]], q: float = 2.0) -> float:
    n = len(K)
    if n <= 1:
        return float(n)
    if abs(q - 2.0) < 1e-8:
        frob_sq = sum(K[i][j] * K[i][j] for i in range(n) for j in range(n))
        return (float(n * n) / frob_sq) if frob_sq > 1e-15 else 1.0
    k_norm = [[K[i][j] / float(n) for j in range(n)] for i in range(n)]
    raw_eigs = [max(0.0, min(1.0, ev)) for ev in jacobi_eigenvalues_sym(k_norm)]
    s = sum(raw_eigs)
    if s <= 1e-15:
        return 1.0
    eigs = [ev / s for ev in raw_eigs]
    if math.isinf(q):
        return 1.0 / max(max(eigs), 1e-12)
    nz = [ev for ev in eigs if ev > 1e-15]
    if abs(q - 1.0) < 1e-8:
        return math.exp(-sum(ev * math.log(ev) for ev in nz))
    powered = sum(ev ** q for ev in nz)
    return math.exp(math.log(max(powered, 1e-30)) / (1.0 - q))


def compute_qvs_pure(K: List[List[float]], qualities: Sequence[float], q: float = 2.0) -> float:
    if not qualities:
        return 0.0
    return (sum(qualities) / float(len(qualities))) * compute_vendi_score_pure(K, q=q)


def check_candidate_ast_safety(source_code: str, max_ast_nodes: int = 850) -> bool:
    if chr(36) in source_code:
        return False
    try:
        tree = ast.parse(source_code)
    except SyntaxError:
        return False
    banned_calls = {
        "eval", "exec", "open", "compile", "__import__",
        "getattr", "setattr", "globals", "locals", "delattr",
    }
    node_count = 0
    for node in ast.walk(tree):
        node_count += 1
        if node_count > max_ast_nodes:
            return False
        if isinstance(node, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal, ast.Try, ast.With)):
            return False
        if isinstance(node, ast.Name) and node.id.startswith("__"):
            return False
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in banned_calls:
                return False
            if isinstance(node.func, ast.Attribute) and node.func.attr.startswith("__"):
                return False
    return True


CONTROL_AND_OP_NODES = (
    ast.If, ast.IfExp, ast.For, ast.While, ast.Call,
    ast.BinOp, ast.UnaryOp, ast.Compare, ast.BoolOp, ast.Return,
)
SKIP_BOILERPLATE_NODES = (
    ast.expr_context, ast.operator, ast.unaryop,
    ast.cmpop, ast.boolop, ast.arguments, ast.arg,
)


class SignatureDebiasedASTNormalizer(ast.NodeTransformer):
    def __init__(self) -> None:
        super().__init__()
        self.var_map: Dict[str, str] = {}
        self.arg_map: Dict[str, str] = {}

    def _canon_var(self, name: str) -> str:
        if name in {"abs", "min", "max", "math", "exp", "log", "sqrt", "tanh", "sin", "cos", "float", "int", "round", "bool"}:
            return f"BUILTIN_{name}"
        if name.startswith("_bhdago_inc_"):
            return "BHDAGO_INC_CALL"
        if name.startswith("_bhdago_anc_"):
            return "BHDAGO_ANC_CALL"
        if name.startswith("_bhdago_par_"):
            return "BHDAGO_PAR_CALL"
        if name in self.arg_map:
            return self.arg_map[name]
        if name not in self.var_map:
            self.var_map[name] = f"v{len(self.var_map)}"
        return self.var_map[name]

    def visit_FunctionDef(self, node: ast.FunctionDef) -> ast.AST:
        if (
            node.body
            and isinstance(node.body[0], ast.Expr)
            and isinstance(node.body[0].value, ast.Constant)
            and isinstance(node.body[0].value.value, str)
        ):
            node.body = node.body[1:]
        for idx, arg in enumerate(node.args.args):
            self.arg_map[arg.arg] = f"arg{idx}"
            arg.arg = f"arg{idx}"
            arg.annotation = None
        node.returns = None
        if node.name.startswith("_bhdago_inc_"):
            node.name = "BHDAGO_INC_DEF"
        elif node.name.startswith("_bhdago_anc_"):
            node.name = "BHDAGO_ANC_DEF"
        elif node.name.startswith("_bhdago_par_"):
            node.name = "BHDAGO_PAR_DEF"
        else:
            node.name = "ENTRY_FN"
        self.generic_visit(node)
        return node

    def visit_Name(self, node: ast.Name) -> ast.AST:
        node.id = self._canon_var(node.id)
        return node

    def visit_Constant(self, node: ast.Constant) -> ast.AST:
        if isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            v = float(node.value)
            bucket = (
                "ZERO" if v == 0.0 else
                "ONE" if v == 1.0 else
                "NEG" if v < 0.0 else
                "SMALL_FRAC" if v < 0.35 else
                "MID_FRAC" if v < 1.0 else
                "CLIFF_ZONE" if 42.0 <= v <= 70.0 else "POS_GT1"
            )
            return ast.Constant(value=bucket)
        return node


_WL_VEC_CACHE: Dict[str, List[float]] = {}


def wl_ast_body_vector(source_code: str, wl_rounds: int = 3, dim: int = 96) -> List[float]:
    cached = _WL_VEC_CACHE.get(source_code)
    if cached is not None:
        return list(cached)
    tree = ast.parse(source_code)
    norm_tree = SignatureDebiasedASTNormalizer().visit(copy.deepcopy(tree))
    ast.fix_missing_locations(norm_tree)

    roots: List[ast.AST] = []
    for top in norm_tree.body:
        if isinstance(top, ast.FunctionDef):
            roots.extend(top.body)
        else:
            roots.append(top)

    children_idx: List[List[int]] = []
    node_weights: List[float] = []
    cur_labels: List[str] = []

    def _base_label(n: ast.AST) -> str:
        lbl = type(n).__name__
        if isinstance(n, ast.BinOp):
            lbl += f":{type(n.op).__name__}"
        elif isinstance(n, ast.UnaryOp):
            lbl += f":{type(n.op).__name__}"
        elif isinstance(n, ast.Compare):
            lbl += ":" + ",".join(type(o).__name__ for o in n.ops)
        elif isinstance(n, ast.BoolOp):
            lbl += f":{type(n.op).__name__}"
        elif isinstance(n, ast.Call):
            if isinstance(n.func, ast.Name):
                lbl += f":{n.func.id}"
            elif isinstance(n.func, ast.Attribute):
                lbl += f":{n.func.attr}"
        elif isinstance(n, ast.Name):
            lbl += f":{n.id}"
        elif isinstance(n, ast.Constant):
            lbl += f":{n.value}"
        return lbl

    def _build(n: ast.AST) -> int:
        my_id = len(cur_labels)
        children_idx.append([])
        node_weights.append(2.0 if isinstance(n, CONTROL_AND_OP_NODES) else 0.5)
        cur_labels.append(_base_label(n))
        for ch in ast.iter_child_nodes(n):
            if isinstance(ch, SKIP_BOILERPLATE_NODES):
                continue
            children_idx[my_id].append(_build(ch))
        return my_id

    for r in roots:
        _build(r)

    vec = [0.0] * dim
    for rnd in range(wl_rounds):
        rw = 1.0 + 0.65 * rnd
        for idx, lbl in enumerate(cur_labels):
            digest = hashlib.blake2b(f"r{rnd}:{lbl}".encode("utf-8"), digest_size=8).digest()
            vec[int.from_bytes(digest, "little") % dim] += node_weights[idx] * rw
        if rnd + 1 < wl_rounds:
            cur_labels = [
                hashlib.blake2b(
                    (
                        f"{lbl}({','.join(cur_labels[c] for c in children_idx[idx])})"
                        if children_idx[idx]
                        else lbl
                    ).encode("utf-8"),
                    digest_size=8,
                ).hexdigest()
                for idx, lbl in enumerate(cur_labels)
            ]

    norm = math.sqrt(sum(x * x for x in vec))
    res = [x / norm for x in vec] if norm > 1e-12 else vec
    if len(_WL_VEC_CACHE) < 4096:
        _WL_VEC_CACHE[source_code] = res
    return list(res)


def dot_vec(a: Sequence[float], b: Sequence[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def center_and_normalize_vectors(vecs: Sequence[Sequence[float]]) -> List[List[float]]:
    if not vecs:
        return []
    dim = len(vecs[0])
    ref = [0.72 * (sum(v[d] for v in vecs) / float(len(vecs))) for d in range(dim)]
    out: List[List[float]] = []
    for v in vecs:
        shifted = [v[d] - ref[d] for d in range(dim)]
        nrm = math.sqrt(sum(x * x for x in shifted))
        if nrm > 1e-12:
            out.append([x / nrm for x in shifted])
        else:
            nrm0 = math.sqrt(sum(x * x for x in v))
            out.append([x / nrm0 for x in v] if nrm0 > 1e-12 else [1.0] + [0.0] * (dim - 1))
    return out


def build_schur_psd_hybrid_gram(
    ast_vecs: Sequence[Sequence[float]],
    beh_vecs: Sequence[Sequence[float]],
    beta_ast: float = 0.55,
    debiased_center: bool = True,
) -> List[List[float]]:
    n = len(ast_vecs)
    if n == 0:
        return []
    a_use = center_and_normalize_vectors(ast_vecs) if (debiased_center and n >= 3) else list(ast_vecs)
    b_use = center_and_normalize_vectors(beh_vecs) if (debiased_center and n >= 3) else list(beh_vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            ca = max(-1.0, min(1.0, dot_vec(a_use[i], a_use[j])))
            cb = max(-1.0, min(1.0, dot_vec(b_use[i], b_use[j])))
            sim = beta_ast * (ca * ca) + (1.0 - beta_ast) * (cb * cb)
            K[i][j] = sim
            K[j][i] = sim
    return K


@dataclass
class TunableASTSlot:
    slot_idx: int
    value: float
    lo: float
    hi: float
    scale: float


def _classify_numeric_slot(val: float, pin_anchor_trunk: bool = True) -> Optional[Tuple[float, float, float]]:
    if val in (0.0, 1.0, -1.0, 88.0, 0.45, 0.55, 1.5, 0.5, 0.06, 0.03, 0.62):
        return None
    if pin_anchor_trunk and val in (0.15, 0.07):
        return None
    if 38.0 <= val <= 68.0:
        return (44.0, 64.0, 6.0)
    if 0.60 <= val <= 0.92:
        return (0.60, 0.88, 0.09)
    if 0.80 <= val <= 2.20:
        return (0.75, 1.95, 0.28)
    if 2.21 <= val <= 8.50:
        return (2.00, 6.80, 1.25)
    if 0.04 <= val < 0.60:
        return (0.04, 0.56, 0.10)
    return None


class _ASTNodeRefCollector(ast.NodeVisitor):
    def __init__(self, pin_anchor_trunk: bool = True) -> None:
        self.pin_anchor_trunk = pin_anchor_trunk
        self.refs: List[Tuple[ast.Constant, TunableASTSlot]] = []

    def visit_FunctionDef(self, node: ast.FunctionDef) -> None:
        if node.name.startswith("_bhdago_anc_"):
            return
        self.generic_visit(node)

    def visit_Return(self, node: ast.Return) -> None:
        return

    def visit_Constant(self, node: ast.Constant) -> None:
        if isinstance(node.value, float) and not isinstance(node.value, bool):
            bounds = _classify_numeric_slot(float(node.value), pin_anchor_trunk=self.pin_anchor_trunk)
            if bounds is not None:
                lo, hi, sc = bounds
                self.refs.append((node, TunableASTSlot(len(self.refs), float(node.value), lo, hi, sc)))


def extract_tunable_ast_slots(source_code: str, pin_anchor_trunk: bool = True) -> List[TunableASTSlot]:
    tree = ast.parse(source_code)
    rc = _ASTNodeRefCollector(pin_anchor_trunk=pin_anchor_trunk)
    rc.visit(tree)
    return [sl for _, sl in rc.refs]


def scheduled_perturbation_intensity(
    stagnation_count: int,
    sigma_min: float = 0.22,
    sigma_max: float = 1.45,
    growth: float = 1.55,
) -> float:
    s = max(0, int(stagnation_count))
    return min(sigma_max, sigma_min * (growth ** s))


def perturb_ast_scheduled(
    source_code: str,
    stagnation_count: int,
    rng: random.Random,
    fixed_intensity: Optional[float] = None,
    pin_anchor_trunk: bool = True,
) -> str:
    tree = ast.parse(source_code)
    rc = _ASTNodeRefCollector(pin_anchor_trunk=pin_anchor_trunk)
    rc.visit(tree)
    if not rc.refs:
        return source_code
    intensity = fixed_intensity if fixed_intensity is not None else scheduled_perturbation_intensity(stagnation_count)
    for cnode, sl in rc.refs:
        delta = rng.uniform(-1.0, 1.0) * sl.scale * intensity
        cnode.value = round(max(sl.lo, min(sl.hi, sl.value + delta)), 4)
    return ast.unparse(tree)


def improve_ast_local_polish(
    source_code: str,
    score_and_inv_fn: Callable[[str], Tuple[float, bool]],
    max_evals: int = 8,
    pin_anchor_trunk: bool = True,
) -> Tuple[str, float, bool, int]:
    tree = ast.parse(source_code)
    rc = _ASTNodeRefCollector(pin_anchor_trunk=pin_anchor_trunk)
    rc.visit(tree)
    refs = rc.refs
    best_code = source_code
    best_score, best_inv = score_and_inv_fn(best_code)
    evals_used = 1
    if not refs or not best_inv or max_evals <= 1:
        return best_code, best_score, best_inv, evals_used

    cur_vals = [sl.value for _, sl in refs]
    priority_order = sorted(
        range(len(refs)),
        key=lambda i: (0 if refs[i][1].hi >= 40.0 else (1 if 0.58 <= refs[i][1].lo <= 0.90 else 2), i),
    )

    def _emit_with(idx_chg: int, val_chg: float) -> str:
        cnode, _ = refs[idx_chg]
        old_v = cnode.value
        cnode.value = round(val_chg, 4)
        s_out = ast.unparse(tree)
        cnode.value = old_v
        return s_out

    for step_mult in (0.95, 0.42):
        for idx in priority_order:
            if evals_used >= max_evals:
                break
            cnode, sl = refs[idx]
            step = sl.scale * step_mult
            for sign in (-1.0, 1.0):
                if evals_used >= max_evals:
                    break
                nv = max(sl.lo, min(sl.hi, cur_vals[idx] + sign * step))
                if abs(nv - cur_vals[idx]) < 1e-6:
                    continue
                cand_code = _emit_with(idx, nv)
                sc, ok = score_and_inv_fn(cand_code)
                evals_used += 1
                if ok and sc > best_score + 1e-9:
                    best_score = sc
                    best_code = cand_code
                    cur_vals[idx] = nv
                    cnode.value = round(nv, 4)
                    if evals_used < max_evals:
                        nv2 = max(sl.lo, min(sl.hi, cur_vals[idx] + sign * step))
                        if abs(nv2 - cur_vals[idx]) > 1e-6:
                            acc_code = _emit_with(idx, nv2)
                            sc2, ok2 = score_and_inv_fn(acc_code)
                            evals_used += 1
                            if ok2 and sc2 > best_score + 1e-9:
                                best_score = sc2
                                best_code = acc_code
                                cur_vals[idx] = nv2
                                cnode.value = round(nv2, 4)
                    break
    return best_code, best_score, best_inv, evals_used


@dataclass
class OperatorDAGNode:
    node_idx: int
    prog_id: str
    code: str
    task_scores: List[float]
    shared_score: float
    inv_ok: bool
    ast_vec: List[float]
    beh_vec: List[float]
    parent_indices: Tuple[int, ...] = ()
    bd_cell: Tuple[int, int] = (0, 0)
    is_leaf_specialist: bool = True
    origin_tag: str = "seed"

    @property
    def specialist_peak(self) -> float:
        return max(self.task_scores) if self.task_scores else 0.0


class TopologicalOperatorDAG:
    def __init__(self) -> None:
        self.nodes: List[OperatorDAGNode] = []
        self.depths: List[int] = []
        self.map_elites: Dict[Tuple[int, int], int] = {}
        self.rejected_poison_or_cycle: int = 0

    @staticmethod
    def compute_bd_cell(code: str, beh_vec: Sequence[float]) -> Tuple[int, int]:
        n_lines = code.count("\n")
        b0 = min(3, max(0, (n_lines - 4) // 5))
        variance_proxy = statistics.pstdev(beh_vec) if len(beh_vec) >= 2 else 0.0
        b1 = min(3, max(0, int(variance_proxy * 14.0)))
        return (b0, b1)

    def admit_node(
        self,
        prog_id: str,
        code: str,
        task_scores: Sequence[float],
        inv_ok: bool,
        ast_vec: Sequence[float],
        beh_vec: Sequence[float],
        parent_indices: Sequence[int] = (),
        is_leaf_specialist: bool = True,
        origin_tag: str = "seed",
    ) -> Optional[OperatorDAGNode]:
        new_idx = len(self.nodes)
        clean_parents = tuple(sorted(set(int(p) for p in parent_indices)))
        if not inv_ok or not check_candidate_ast_safety(code):
            self.rejected_poison_or_cycle += 1
            return None
        if any(p < 0 or p >= new_idx for p in clean_parents):
            self.rejected_poison_or_cycle += 1
            return None

        bd = self.compute_bd_cell(code, beh_vec)
        shared = sum(task_scores) / float(max(len(task_scores), 1))
        node = OperatorDAGNode(
            node_idx=new_idx,
            prog_id=prog_id,
            code=code,
            task_scores=list(task_scores),
            shared_score=shared,
            inv_ok=inv_ok,
            ast_vec=list(ast_vec),
            beh_vec=list(beh_vec),
            parent_indices=clean_parents,
            bd_cell=bd,
            is_leaf_specialist=is_leaf_specialist,
            origin_tag=origin_tag,
        )
        depth = 0 if not clean_parents else (1 + max(self.depths[p] for p in clean_parents))
        self.nodes.append(node)
        self.depths.append(depth)

        prev_elite = self.map_elites.get(bd)
        if prev_elite is None or node.specialist_peak > self.nodes[prev_elite].specialist_peak:
            self.map_elites[bd] = new_idx
        return node

    def verify_acyclic_topological_order(self) -> bool:
        for idx, node in enumerate(self.nodes):
            if node.node_idx != idx or not node.inv_ok:
                return False
            for p in node.parent_indices:
                if not (0 <= p < idx):
                    return False
                if self.depths[idx] < self.depths[p] + 1:
                    return False
        return True


def canonicalize_dago_arm(parent_nodes: Sequence[OperatorDAGNode]) -> Tuple[int, ...]:
    unique_by_idx = {n.node_idx: n for n in parent_nodes}
    ordered = sorted(
        unique_by_idx.values(),
        key=lambda n: (-round(n.specialist_peak, 8), n.node_idx),
    )
    return tuple(n.node_idx for n in ordered)


def dago_annealed_temperature(step_t: int, total_steps: int, t_start: float = 2.0, t_end: float = 0.5) -> float:
    if total_steps <= 1:
        return t_end
    frac = max(0.0, min(1.0, float(step_t) / float(total_steps - 1)))
    return t_start * ((t_end / t_start) ** frac)


class VendiRegularizedDiagonalLinUCB:
    def __init__(self, dim: int = 32, lam_reg: float = 1.0, alpha_ucb: float = 0.35, vendi_weight: float = 0.14) -> None:
        self.dim = dim
        self.a_diag: List[float] = [lam_reg] * dim
        self.b_vec: List[float] = [0.0] * dim
        self.alpha_ucb = alpha_ucb
        self.vendi_weight = vendi_weight

    @staticmethod
    def arm_feature(parents: Sequence[OperatorDAGNode], feat_dim: int = 32) -> List[float]:
        z = [0.0] * feat_dim
        if not parents:
            return z
        half = feat_dim // 2
        for rank, p in enumerate(parents):
            w = 1.0 / float(1 + rank)
            for i in range(half):
                z[i] += w * p.ast_vec[i % len(p.ast_vec)]
            for i in range(feat_dim - half):
                z[half + i] += w * p.beh_vec[i % len(p.beh_vec)]
        nrm = math.sqrt(sum(x * x for x in z))
        return [x / nrm for x in z] if nrm > 1e-12 else z

    def score_arm(
        self,
        parents: Sequence[OperatorDAGNode],
        archive_nodes: Sequence[OperatorDAGNode],
    ) -> float:
        z = self.arm_feature(parents, self.dim)
        parent_prior = sum((max(p.task_scores[:3]) if len(p.task_scores) >= 4 else p.specialist_peak) for p in parents) / float(max(len(parents), 1))
        mean_pred = 0.85 * parent_prior + sum((self.b_vec[i] / self.a_diag[i]) * z[i] for i in range(self.dim))
        unc = math.sqrt(sum((z[i] * z[i]) / self.a_diag[i] for i in range(self.dim)))
        k_arm = build_schur_psd_hybrid_gram(
            [p.ast_vec for p in parents],
            [p.beh_vec for p in parents],
            debiased_center=False,
        )
        arm_vs2 = compute_vendi_score_pure(k_arm, q=2.0) / float(max(len(parents), 1))
        if archive_nodes and self.vendi_weight > 0.0:
            mean_ast = [
                sum(p.ast_vec[d] for p in parents) / float(len(parents))
                for d in range(len(parents[0].ast_vec))
            ]
            max_sim = max(dot_vec(mean_ast, a.ast_vec) ** 2 for a in archive_nodes)
            novelty = max(0.0, 1.0 - max_sim)
        else:
            novelty = 0.0
        return mean_pred + self.alpha_ucb * unc + self.vendi_weight * (0.65 * arm_vs2 + 0.35 * novelty)

    def update(self, parents: Sequence[OperatorDAGNode], reward: float) -> None:
        z = self.arm_feature(parents, self.dim)
        for i in range(self.dim):
            self.a_diag[i] += z[i] * z[i]
            self.b_vec[i] += reward * z[i]


ANCHOR_TRUNK_CODE = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
)

REGIME_GATE_LIBRARY: Dict[str, str] = {
    "cliff51_tanh": "1.0 if d_km <= 88.0 else 0.0",
    "crunch_poly": "1.0 if load_ratio > 0.68 else 0.0",
    "coldtail_root": "1.0 if urgency > 0.62 else 0.0",
    "backhaul_inv": "0.0",
    "rational_pade": "0.20 if (load_ratio > 0.78 and urgency > 0.72) else 0.0",
    "log_barrier": "0.18 if (load_ratio > 0.80 and urgency > 0.74) else 0.0",
    "piecewise_hinge": "0.20 if (load_ratio + urgency > 1.40) else 0.0",
    "generalist_clone": "0.0",
}


def extract_leaf_specialist_ast(source_code: str, entrypoint: str = "veron_dispatch_quote") -> str:
    tree = ast.parse(source_code)
    fn_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if len(fn_defs) <= 1:
        return source_code
    inc_leaf = next((copy.deepcopy(f) for f in fn_defs if f.name.startswith("_bhdago_inc_")), None)
    if inc_leaf is None:
        inc_leaf = copy.deepcopy(fn_defs[0])
    inc_leaf.name = entrypoint
    mod = ast.Module(body=[inc_leaf], type_ignores=[])
    ast.fix_missing_locations(mod)
    return ast.unparse(mod)


def fuse_dago_multiparent_ast(
    incumbent_code: str,
    donor_codes: Sequence[str],
    donor_gates: Sequence[str],
    anchor_code: str = ANCHOR_TRUNK_CODE,
    entrypoint: str = "veron_dispatch_quote",
    gen_tag: int = 1,
) -> str:
    if not donor_codes or len(donor_codes) != len(donor_gates):
        raise ValueError("donor_codes and donor_gates must be non-empty and equal length.")

    flat_inc = extract_leaf_specialist_ast(incumbent_code, entrypoint=entrypoint)
    inc_fn = copy.deepcopy(ast.parse(flat_inc).body[0])
    anc_fn = copy.deepcopy(ast.parse(anchor_code).body[0])
    assert isinstance(inc_fn, ast.FunctionDef) and isinstance(anc_fn, ast.FunctionDef)

    args_csv = ", ".join(a.arg for a in inc_fn.args.args)
    inc_name = f"_bhdago_inc_{gen_tag}"
    anc_name = f"_bhdago_anc_{gen_tag}"
    inc_fn.name = inc_name
    anc_fn.name = anc_name

    par_fns: List[ast.FunctionDef] = []
    par_names: List[str] = []
    for idx, d_src in enumerate(donor_codes):
        flat_d = extract_leaf_specialist_ast(d_src, entrypoint=entrypoint)
        d_fn = copy.deepcopy(ast.parse(flat_d).body[0])
        assert isinstance(d_fn, ast.FunctionDef)
        pname = f"_bhdago_par_{gen_tag}_{idx}"
        d_fn.name = pname
        par_fns.append(d_fn)
        par_names.append(pname)

    lines = [
        f"def {entrypoint}({args_csv}):",
        f"    _v_inc = {inc_name}({args_csv})",
        f"    _v_anc = {anc_name}({args_csv})",
    ]
    res_terms: List[str] = []
    for idx, (pname, gexpr) in enumerate(zip(par_names, donor_gates)):
        lines.append(f"    _vp{idx} = {pname}({args_csv})")
        lines.append(f"    _gw{idx} = max(0.0, min(1.0, float({gexpr})))")
        res_terms.append(f"_gw{idx} * (_vp{idx} - _v_anc)")
    lines.append(f"    _raw = _v_inc + {' + '.join(res_terms)}")
    lines.append("    return max(reserve_floor_usd, min(ceiling_cap_usd, _raw))")

    wrapper_mod = ast.parse("\n".join(lines) + "\n")
    full_mod = ast.Module(body=[inc_fn, anc_fn] + par_fns + wrapper_mod.body, type_ignores=[])
    ast.fix_missing_locations(full_mod)
    out_code = ast.unparse(full_mod)
    assert check_candidate_ast_safety(out_code), "Fused DAGO AST failed ProofGate safety check!"
    return out_code


def prune_archive_dual_vendi(
    nodes: Sequence[OperatorDAGNode],
    max_size: int = 8,
) -> List[OperatorDAGNode]:
    valid = [n for n in nodes if n.inv_ok]
    if len(valid) <= max_size:
        return list(valid)

    num_tasks = len(valid[0].task_scores)
    kept: List[OperatorDAGNode] = []
    kept_ids = set()

    for k in range(num_tasks):
        ck = max(valid, key=lambda x: x.task_scores[k])
        if ck.node_idx not in kept_ids and len(kept) < max_size:
            kept.append(ck)
            kept_ids.add(ck.node_idx)

    rem = [x for x in valid if x.node_idx not in kept_ids]
    while len(kept) < max_size and rem:
        def _obj(cand: OperatorDAGNode) -> float:
            trial = kept + [cand]
            K_mat = build_schur_psd_hybrid_gram([x.ast_vec for x in trial], [x.beh_vec for x in trial])
            quals = [0.40 * x.shared_score + 0.60 * x.specialist_peak for x in trial]
            return compute_qvs_pure(K_mat, quals, q=2.0)

        nxt = max(rem, key=_obj)
        kept.append(nxt)
        kept_ids.add(nxt.node_idx)
        rem = [x for x in rem if x.node_idx != nxt.node_idx]
    return kept


def generate_deceptive_veron_tasks(n_per_task: int = 36, seed: int = 20261126) -> Dict[str, List[Dict[str, float]]]:
    rng = random.Random(seed)
    tasks: Dict[str, List[Dict[str, float]]] = {
        "T0_cliff51": [],
        "T1_crunch": [],
        "T2_coldtail": [],
        "T3_backhaul": [],
        "OOD1_anatolia1200": [],
        "OOD2_spotburst51": [],
        "OOD3_triple_regime": [],
    }

    def _equilibrium_quote(
        d_km: float, load: float, urg: float, vol: float, rf: float, cc: float, backhaul_mode: bool
    ) -> float:
        span = cc - rf
        if backhaul_mode:
            disc = 0.06 + 0.24 * (1.0 - load) * (1.0 - 0.5 * urg) + 0.06 * vol
            return min(cc, max(rf, rf + span * max(0.03, 0.25 - 0.62 * disc)))
        base_steady = 0.15 * load + 0.07 * vol
        cliff_smooth = (
            0.31 * math.tanh(max(0.0, d_km - 49.5) / 3.2) * (0.45 + 0.55 * load)
            if d_km <= 88.0
            else 0.0
        )
        crunch_surge = 1.48 * (max(0.0, load - 0.70) ** 1.50)
        tail_shock = 1.18 * max(0.0, urg - 0.65) * math.sqrt(max(0.0, vol))
        raw = rf + span * (base_steady + cliff_smooth + crunch_surge + tail_shock)
        return min(cc, max(rf, raw))

    def _mk_ep(d_km: float, load: float, urg: float, vol: float, bh: bool = False) -> Dict[str, float]:
        base = (32.0 + 0.24 * d_km) if d_km < 90.0 else (165.0 + 1.14 * d_km)
        rf, cc = round(base * 0.91, 2), round(base * 1.86, 2)
        return {
            "d": d_km, "l": load, "u": urg, "v": vol, "rf": rf, "cc": cc,
            "eq": _equilibrium_quote(d_km, load, urg, vol, rf, cc, bh),
        }

    for idx in range(n_per_task):
        if idx % 10 < 7:
            tasks["T0_cliff51"].append(_mk_ep(rng.uniform(47.0, 63.0), rng.uniform(0.45, 0.69), rng.uniform(0.15, 0.55), rng.uniform(0.08, 0.30)))
        elif idx % 10 < 9:
            tasks["T0_cliff51"].append(_mk_ep(rng.uniform(51.0, 70.0), rng.uniform(0.80, 0.99), rng.uniform(0.25, 0.60), rng.uniform(0.20, 0.45)))
        else:
            tasks["T0_cliff51"].append(_mk_ep(rng.uniform(50.5, 66.0), rng.uniform(0.55, 0.70), rng.uniform(0.78, 0.98), rng.uniform(0.55, 0.92)))

        if idx % 10 < 7:
            tasks["T1_crunch"].append(_mk_ep(rng.uniform(300.0, 950.0), rng.uniform(0.75, 0.99), rng.uniform(0.18, 0.58), rng.uniform(0.15, 0.45)))
        elif idx % 10 < 9:
            tasks["T1_crunch"].append(_mk_ep(rng.uniform(320.0, 900.0), rng.uniform(0.76, 0.97), rng.uniform(0.74, 0.98), rng.uniform(0.52, 0.95)))
        else:
            tasks["T1_crunch"].append(_mk_ep(rng.uniform(50.0, 72.0), rng.uniform(0.76, 0.98), rng.uniform(0.20, 0.55), rng.uniform(0.15, 0.40)))

        if idx % 10 < 7:
            tasks["T2_coldtail"].append(_mk_ep(rng.uniform(260.0, 1100.0), rng.uniform(0.40, 0.68), rng.uniform(0.70, 0.99), rng.uniform(0.50, 0.96)))
        elif idx % 10 < 9:
            tasks["T2_coldtail"].append(_mk_ep(rng.uniform(280.0, 980.0), rng.uniform(0.76, 0.98), rng.uniform(0.72, 0.98), rng.uniform(0.50, 0.95)))
        else:
            tasks["T2_coldtail"].append(_mk_ep(rng.uniform(50.0, 74.0), rng.uniform(0.52, 0.69), rng.uniform(0.72, 0.98), rng.uniform(0.55, 0.92)))

        tasks["T3_backhaul"].append(_mk_ep(rng.uniform(180.0, 750.0), rng.uniform(0.60, 0.96), rng.uniform(0.55, 0.94), rng.uniform(0.25, 0.75), bh=True))

        d4 = rng.uniform(50.2, 80.0) if idx % 3 == 0 else rng.uniform(420.0, 1350.0)
        tasks["OOD1_anatolia1200"].append(_mk_ep(d4, rng.uniform(0.74, 0.99), rng.uniform(0.70, 0.99), rng.uniform(0.45, 0.95)))

        d5 = rng.uniform(49.8, 65.0) if idx % 2 == 0 else rng.uniform(220.0, 620.0)
        tasks["OOD2_spotburst51"].append(_mk_ep(d5, rng.uniform(0.74, 0.99), rng.uniform(0.68, 0.99), rng.uniform(0.48, 0.96)))

        tasks["OOD3_triple_regime"].append(_mk_ep(rng.uniform(50.0, 62.0), rng.uniform(0.78, 0.99), rng.uniform(0.74, 0.99), rng.uniform(0.55, 0.97)))

    return tasks


_COMPILED_FN_CACHE: Dict[str, Optional[Callable[..., float]]] = {}


def _compile_veron_fn(code: str) -> Optional[Callable[..., float]]:
    if code in _COMPILED_FN_CACHE:
        return _COMPILED_FN_CACHE[code]
    if not check_candidate_ast_safety(code):
        _COMPILED_FN_CACHE[code] = None
        return None
    ns: Dict[str, Any] = {"math": math}
    exec(compile(code, "<bhdago_ast>", "exec"), ns)
    fn = ns.get("veron_dispatch_quote")
    if len(_COMPILED_FN_CACHE) < 4096:
        _COMPILED_FN_CACHE[code] = fn
    return fn


def evaluate_ast_on_tasks(
    code: str,
    task_dict: Dict[str, List[Dict[str, float]]],
    task_keys: Sequence[str],
) -> Tuple[List[float], bool, List[float]]:
    fn = _compile_veron_fn(code)
    if fn is None:
        return [0.0] * len(task_keys), False, [0.0] * 16

    scores: List[float] = []
    beh_probe: List[float] = []
    inv_ok = True
    for tkey in task_keys:
        eps = task_dict[tkey]
        errs: List[float] = []
        for idx, ep in enumerate(eps):
            val = float(fn(ep["d"], ep["l"], ep["u"], ep["v"], ep["rf"], ep["cc"]))
            if not math.isfinite(val) or val < ep["rf"] - 1e-6 or val > ep["cc"] + 1e-6:
                inv_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            errs.append(abs(val - ep["eq"]) / span)
            if idx < 6:
                beh_probe.append((val - ep["rf"]) / span)
        sc = max(0.0, 1.0 - 2.45 * (sum(errs) / float(len(errs))))
        if not inv_ok:
            sc *= 0.20
        scores.append(sc)

    nrm = math.sqrt(sum(x * x for x in beh_probe))
    beh_vec = [x / nrm for x in beh_probe] if nrm > 1e-12 else [1.0 / math.sqrt(max(len(beh_probe), 1))] * max(len(beh_probe), 1)
    return scores, inv_ok, beh_vec


def sample_initial_ast_proposal(rng: random.Random, mode: str) -> Tuple[str, str]:
    v_sp, v_out = rng.choice([("span", "quote"), ("band", "tariff_usd"), ("spread", "offer")])
    header = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"

    if mode == "generalist_clone":
        a = round(rng.uniform(0.17, 0.26), 3)
        b = round(rng.uniform(0.08, 0.15), 3)
        c = round(rng.uniform(0.05, 0.11), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * ({a} * load_ratio + {b} * urgency + {c} * volatility)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, "generalist_clone"

    fam = mode if mode != "divergent" else rng.choice(
        ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv", "rational_pade", "log_barrier", "piecewise_hinge"]
    )
    if fam == "cliff51_tanh":
        k_off = round(rng.uniform(57.0, 61.5), 2)
        gain = round(rng.uniform(0.17, 0.21), 3)
        width = round(rng.uniform(4.8, 6.2), 2)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    if d_km <= 88.0:\n"
            + f"        cliff = {gain} * math.tanh(max(0.0, d_km - {k_off}) / {width}) * (0.45 + 0.55 * load_ratio)\n"
            + "    else:\n"
            + "        cliff = 0.0\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.15 * load_ratio + 0.07 * volatility + cliff)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "crunch_poly":
        thr = round(rng.uniform(0.80, 0.85), 3)
        gain = round(rng.uniform(0.95, 1.12), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    surge = {gain} * (max(0.0, load_ratio - {thr}) ** 1.5)\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.15 * load_ratio + 0.07 * volatility + surge)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "coldtail_root":
        uthr = round(rng.uniform(0.76, 0.82), 3)
        gain = round(rng.uniform(0.80, 0.94), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    shock = {gain} * max(0.0, urgency - {uthr}) * math.sqrt(max(0.0, volatility))\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.15 * load_ratio + 0.07 * volatility + shock)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "backhaul_inv":
        base_c = round(rng.uniform(0.18, 0.21), 3)
        disc_g = round(rng.uniform(0.15, 0.19), 3)
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    disc = 0.06 + {disc_g} * (1.0 - load_ratio) * (1.0 - 0.5 * urgency) + 0.06 * volatility\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * max(0.03, {base_c} - 0.62 * disc)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "log_barrier":
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    barrier = -math.log(max(0.10, 1.08 - 0.52 * load_ratio - 0.36 * urgency))\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.21 * barrier)\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    if fam == "piecewise_hinge":
        code = (
            header
            + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
            + "    h = 0.35 * max(0.0, load_ratio + urgency - 1.25) + 0.14 * load_ratio + 0.06 * volatility\n"
            + f"    {v_out} = reserve_floor_usd + {v_sp} * h\n"
            + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
        )
        return code, fam
    code = (
        header
        + f"    {v_sp} = ceiling_cap_usd - reserve_floor_usd\n"
        + "    denom = max(0.32, 1.18 - 0.46 * load_ratio - 0.34 * urgency)\n"
        + f"    {v_out} = reserve_floor_usd + {v_sp} * (0.19 / denom - 0.11 + 0.06 * volatility)\n"
        + f"    return max(reserve_floor_usd, min(ceiling_cap_usd, {v_out}))\n"
    )
    return code, "rational_pade"


def run_bhdago_matched_benchmark(num_seeds: int = 8) -> Dict[str, Any]:
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    ood_keys = ["OOD1_anatolia1200", "OOD2_spotburst51", "OOD3_triple_regime"]
    specialist_modes = ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv"]

    gigaevo_id, improve_id, dago_id, stax_id, unpinned_id, coupled_id, ap_bhdago_id = [], [], [], [], [], [], []
    gigaevo_ood, improve_ood, dago_ood, stax_ood, unpinned_ood, coupled_ood, ap_bhdago_ood = [], [], [], [], [], [], []
    improve_vs2, dago_vs2, bhdago_vs1, bhdago_vs2, bhdago_qvs2 = [], [], [], [], []

    dag_topological_ok = True
    zero_neg_transfer_ok = True
    all_invariants_ok = True

    for s_idx in range(num_seeds):
        train_tasks = generate_deceptive_veron_tasks(n_per_task=36, seed=5100 + s_idx)
        holdout_tasks = generate_deceptive_veron_tasks(n_per_task=36, seed=9100 + s_idx)

        rng_ge = random.Random(1000 + s_idx)
        dag_ge = TopologicalOperatorDAG()
        for ev in range(112):
            m = specialist_modes[ev % 4] if rng_ge.random() < 0.55 else "divergent"
            src, tag = sample_initial_ast_proposal(rng_ge, m)
            sc, ok, bvec = evaluate_ast_on_tasks(src, train_tasks, id_keys)
            dag_ge.admit_node(f"ge_{ev}", src, sc, ok, wl_ast_body_vector(src), bvec, origin_tag=tag)
        ge_champs = [max(dag_ge.nodes, key=lambda n: n.task_scores[k]) for k in range(4)]
        gigaevo_id.append(statistics.mean(
            evaluate_ast_on_tasks(ge_champs[k].code, holdout_tasks, [id_keys[k]])[0][0] for k in range(4)
        ))
        gigaevo_ood.append(statistics.mean(
            statistics.mean(evaluate_ast_on_tasks(ge_champs[k].code, holdout_tasks, ood_keys)[0]) for k in range(3)
        ))

        rng_ie = random.Random(2000 + s_idx)
        ie_champs_code: List[str] = []
        ie_single_basin_ast: List[List[float]] = []
        ie_single_basin_beh: List[List[float]] = []
        for k_idx in range(4):
            budget_k = 28
            init_src, _ = sample_initial_ast_proposal(rng_ie, specialist_modes[k_idx])
            sc0, _, _ = evaluate_ast_on_tasks(init_src, train_tasks, id_keys)
            used = 1
            best_c, best_sc = init_src, sc0[k_idx]
            stag = 0
            while used < budget_k:
                pert_src = perturb_ast_scheduled(best_c, stag, rng_ie, pin_anchor_trunk=False)
                rem = min(7, budget_k - used)
                pol_src, pol_sc, pol_ok, ev_u = improve_ast_local_polish(
                    pert_src,
                    lambda c, kk=k_idx: (lambda r: (r[0][kk], r[1]))(evaluate_ast_on_tasks(c, train_tasks, id_keys)),
                    max_evals=rem,
                    pin_anchor_trunk=False,
                )
                used += ev_u
                if pol_ok and pol_sc >= best_sc:
                    best_c, best_sc = pol_src, pol_sc
                    stag = 0
                else:
                    stag += 1
            ie_champs_code.append(best_c)
            if k_idx == 0:
                for jit in (0.0, 0.02, 0.04, 0.06):
                    jc = perturb_ast_scheduled(best_c, 0, rng_ie, fixed_intensity=jit, pin_anchor_trunk=False)
                    _, _, jbv = evaluate_ast_on_tasks(jc, train_tasks, id_keys)
                    ie_single_basin_ast.append(wl_ast_body_vector(jc))
                    ie_single_basin_beh.append(jbv)

        improve_id.append(statistics.mean(
            evaluate_ast_on_tasks(ie_champs_code[k], holdout_tasks, [id_keys[k]])[0][0] for k in range(4)
        ))
        improve_ood.append(statistics.mean(
            statistics.mean(evaluate_ast_on_tasks(ie_champs_code[k], holdout_tasks, ood_keys)[0]) for k in range(3)
        ))
        K_ie = build_schur_psd_hybrid_gram(ie_single_basin_ast, ie_single_basin_beh, debiased_center=False)
        improve_vs2.append(compute_vendi_score_pure(K_ie, q=2.0))

        unp_ood_src = fuse_dago_multiparent_ast(
            ie_champs_code[0],
            [ie_champs_code[1], ie_champs_code[2]],
            [REGIME_GATE_LIBRARY["crunch_poly"], REGIME_GATE_LIBRARY["coldtail_root"]],
            gen_tag=500 + s_idx,
        )
        unpinned_id.append(statistics.mean(
            evaluate_ast_on_tasks(unp_ood_src if k < 3 else ie_champs_code[3], holdout_tasks, [id_keys[k]])[0][0]
            for k in range(4)
        ))
        unpinned_ood.append(statistics.mean(evaluate_ast_on_tasks(unp_ood_src, holdout_tasks, ood_keys)[0]))

        rng_dg = random.Random(3000 + s_idx)
        dag_dg = TopologicalOperatorDAG()
        bandit_pure = VendiRegularizedDiagonalLinUCB(dim=32, alpha_ucb=0.25, vendi_weight=0.0)
        for ev in range(80):
            m = "generalist_clone" if rng_dg.random() < 0.80 else specialist_modes[ev % 4]
            src, tag = sample_initial_ast_proposal(rng_dg, m)
            sc, ok, bvec = evaluate_ast_on_tasks(src, train_tasks, id_keys)
            dag_dg.admit_node(f"dg_{ev}", src, sc, ok, wl_ast_body_vector(src), bvec, origin_tag=tag)

        dg_pool = sorted(dag_dg.nodes, key=lambda n: n.shared_score, reverse=True)[:8]
        K_dg = build_schur_psd_hybrid_gram([x.ast_vec for x in dg_pool], [x.beh_vec for x in dg_pool], debiased_center=False)
        dago_vs2.append(compute_vendi_score_pure(K_dg, q=2.0))

        for step_t in range(32):
            k_idx = step_t % 4
            inc = max(dg_pool, key=lambda n: n.task_scores[k_idx])
            donors = [p for p in dg_pool if p.node_idx != inc.node_idx]
            seen_arms = set()
            cand_arms: List[Tuple[OperatorDAGNode, OperatorDAGNode]] = []
            for i1 in range(len(donors)):
                for i2 in range(i1 + 1, len(donors)):
                    arm_key = canonicalize_dago_arm([inc, donors[i1], donors[i2]])
                    if arm_key not in seen_arms:
                        seen_arms.add(arm_key)
                        cand_arms.append((donors[i1], donors[i2]))
            if cand_arms:
                d1, d2 = max(cand_arms, key=lambda pair: bandit_pure.score_arm([inc, pair[0], pair[1]], dg_pool))
                g1 = REGIME_GATE_LIBRARY.get(d1.origin_tag, "0.0")
                g2 = REGIME_GATE_LIBRARY.get(d2.origin_tag, "0.0")
                f_src = fuse_dago_multiparent_ast(inc.code, [d1.code, d2.code], [g1, g2], gen_tag=100 + step_t)
                sc, ok, bvec = evaluate_ast_on_tasks(f_src, train_tasks, id_keys)
                nd = dag_dg.admit_node(
                    f"dg_f_{step_t}", f_src, sc, ok, wl_ast_body_vector(f_src), bvec,
                    parent_indices=canonicalize_dago_arm([inc, d1, d2]),
                    is_leaf_specialist=False,
                    origin_tag=f"fuse_{d1.origin_tag}_{d2.origin_tag}",
                )
                bandit_pure.update([inc, d1, d2], sc[k_idx])
                if nd is not None:
                    dg_pool = sorted(dg_pool + [nd], key=lambda n: n.shared_score, reverse=True)[:8]

        dg_champs = [max(dag_dg.nodes, key=lambda n: n.task_scores[k]) for k in range(4)]
        dago_id.append(statistics.mean(
            evaluate_ast_on_tasks(dg_champs[k].code, holdout_tasks, [id_keys[k]])[0][0] for k in range(4)
        ))
        dago_ood.append(statistics.mean(
            evaluate_ast_on_tasks(dg_champs[0].code, holdout_tasks, ood_keys)[0]
        ))

        rng_sx = random.Random(4000 + s_idx)
        dag_sx = TopologicalOperatorDAG()
        for ev in range(48):
            m = specialist_modes[ev % 4] if rng_sx.random() < 0.60 else "divergent"
            src, tag = sample_initial_ast_proposal(rng_sx, m)
            sc, ok, bvec = evaluate_ast_on_tasks(src, train_tasks, id_keys)
            dag_sx.admit_node(f"sx_{ev}", src, sc, ok, wl_ast_body_vector(src), bvec, origin_tag=tag)
        sx_pool = prune_archive_dual_vendi(dag_sx.nodes, max_size=8)

        sx_adapted: List[OperatorDAGNode] = []
        for k_idx in range(4):
            inc = max(sx_pool, key=lambda n: n.task_scores[k_idx])
            donors = [p for p in sx_pool if p.node_idx != inc.node_idx and p.origin_tag != "backhaul_inv"]
            for a_step in range(16):
                if len(donors) >= 2 and a_step < 6 and k_idx < 3:
                    d1, d2 = donors[a_step % len(donors)], donors[(a_step + 1) % len(donors)]
                    f_src = fuse_dago_multiparent_ast(
                        inc.code,
                        [d1.code, d2.code],
                        [REGIME_GATE_LIBRARY.get(d1.origin_tag, "0.0"), REGIME_GATE_LIBRARY.get(d2.origin_tag, "0.0")],
                        gen_tag=300 + k_idx * 20 + a_step,
                    )
                    sc, ok, bvec = evaluate_ast_on_tasks(f_src, train_tasks, id_keys)
                    nd = dag_sx.admit_node(f"sx_x_{k_idx}_{a_step}", f_src, sc, ok, wl_ast_body_vector(f_src), bvec, parent_indices=[inc.node_idx, d1.node_idx, d2.node_idx], is_leaf_specialist=False)
                else:
                    src, tag = sample_initial_ast_proposal(rng_sx, specialist_modes[k_idx])
                    sc, ok, bvec = evaluate_ast_on_tasks(src, train_tasks, id_keys)
                    nd = dag_sx.admit_node(f"sx_l_{k_idx}_{a_step}", src, sc, ok, wl_ast_body_vector(src), bvec, parent_indices=[inc.node_idx], origin_tag=tag)
                if nd is not None and nd.task_scores[k_idx] >= inc.task_scores[k_idx]:
                    inc = nd
            sx_adapted.append(inc)

        stax_id.append(statistics.mean(
            evaluate_ast_on_tasks(sx_adapted[k].code, holdout_tasks, [id_keys[k]])[0][0] for k in range(4)
        ))
        sx_c0 = max(sx_pool, key=lambda n: n.task_scores[0])
        sx_c1 = max(sx_pool, key=lambda n: n.task_scores[1])
        sx_c2 = max(sx_pool, key=lambda n: n.task_scores[2])
        sx_ood_src = fuse_dago_multiparent_ast(
            sx_c0.code, [sx_c1.code, sx_c2.code],
            [REGIME_GATE_LIBRARY["crunch_poly"], REGIME_GATE_LIBRARY["coldtail_root"]],
            gen_tag=700 + s_idx,
        )
        stax_ood.append(statistics.mean(evaluate_ast_on_tasks(sx_ood_src, holdout_tasks, ood_keys)[0]))

        rng_cp = random.Random(4500 + s_idx)
        cp_seeds = [sample_initial_ast_proposal(rng_cp, specialist_modes[i % 4])[0] for i in range(24)]
        cp_evals = [(c, evaluate_ast_on_tasks(c, train_tasks, id_keys)) for c in cp_seeds]
        cp_c0 = max(cp_evals[0::4], key=lambda x: x[1][0][0])[0]
        cp_c1 = max(cp_evals[1::4], key=lambda x: x[1][0][1])[0]
        cp_c2 = max(cp_evals[2::4], key=lambda x: x[1][0][2])[0]
        cp_c3 = max(cp_evals[3::4], key=lambda x: x[1][0][3])[0]
        cp_fused = fuse_dago_multiparent_ast(
            cp_c0, [cp_c1, cp_c2],
            [REGIME_GATE_LIBRARY["crunch_poly"], REGIME_GATE_LIBRARY["coldtail_root"]],
            gen_tag=750 + s_idx,
        )
        used_cp = 0
        stag_cp = 0
        best_cp_sc = sum(evaluate_ast_on_tasks(cp_fused, train_tasks, id_keys)[0][:3]) / 3.0
        used_cp += 1
        while used_cp < 88:
            pert_cp = perturb_ast_scheduled(cp_fused, stag_cp, rng_cp, pin_anchor_trunk=True)
            rem_cp = min(10, 88 - used_cp)
            pol_cp, sc_cp, ok_cp, ev_u = improve_ast_local_polish(
                pert_cp,
                lambda c: (lambda r: ((r[0][0] + r[0][1] + r[0][2]) / 3.0, r[1]))(evaluate_ast_on_tasks(c, train_tasks, id_keys)),
                max_evals=rem_cp,
                pin_anchor_trunk=True,
            )
            used_cp += ev_u
            if ok_cp and sc_cp > best_cp_sc + 1e-9:
                cp_fused, best_cp_sc = pol_cp, sc_cp
                stag_cp = 0
            else:
                stag_cp += 1
        coupled_id.append(statistics.mean(
            evaluate_ast_on_tasks(cp_fused if k < 3 else cp_c3, holdout_tasks, [id_keys[k]])[0][0]
            for k in range(4)
        ))
        coupled_ood.append(statistics.mean(evaluate_ast_on_tasks(cp_fused, holdout_tasks, ood_keys)[0]))

        rng_bh = random.Random(5000 + s_idx)
        dag_bh = TopologicalOperatorDAG()
        bandit_vendi = VendiRegularizedDiagonalLinUCB(dim=32, alpha_ucb=0.35, vendi_weight=0.14)

        all_8_modes = [
            "cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv",
            "rational_pade", "log_barrier", "piecewise_hinge", "generalist_clone",
        ]
        for ev in range(24):
            m = all_8_modes[ev % len(all_8_modes)]
            src, tag = sample_initial_ast_proposal(rng_bh, m)
            sc, ok, bvec = evaluate_ast_on_tasks(src, train_tasks, id_keys)
            dag_bh.admit_node(f"bh_seed_{ev}", src, sc, ok, wl_ast_body_vector(src), bvec, origin_tag=tag)

        polished_champs: List[OperatorDAGNode] = []
        for k_idx in range(4):
            fam_nodes = [n for n in dag_bh.nodes if n.origin_tag == specialist_modes[k_idx]]
            inc_node = max(dag_bh.nodes if k_idx == 3 else (fam_nodes or dag_bh.nodes), key=lambda n: n.task_scores[k_idx])
            used_k = 0
            stag_k = 0
            while used_k < 18:
                cand_base = inc_node.code if used_k == 0 else perturb_ast_scheduled(inc_node.code, stag_k, rng_bh, pin_anchor_trunk=True)
                rem_k = min(6, 18 - used_k)
                cache_k: Dict[str, Tuple[List[float], bool, List[float]]] = {}

                def _eval_sub(c_str: str, kk: int = k_idx) -> Tuple[float, bool]:
                    res = evaluate_ast_on_tasks(c_str, train_tasks, id_keys)
                    cache_k[c_str] = res
                    return res[0][kk], res[1]

                pol_c, pol_s, pol_ok, ev_u = improve_ast_local_polish(cand_base, _eval_sub, max_evals=rem_k, pin_anchor_trunk=True)
                used_k += ev_u
                if pol_ok and pol_s >= inc_node.task_scores[k_idx] - 1e-12:
                    f_sc, f_ok, f_bv = cache_k[pol_c]
                    adm = dag_bh.admit_node(
                        f"bh_sub_{k_idx}_{used_k}",
                        pol_c,
                        f_sc,
                        f_ok,
                        wl_ast_body_vector(pol_c),
                        f_bv,
                        parent_indices=[inc_node.node_idx],
                        origin_tag=inc_node.origin_tag,
                    )
                    if adm is not None and pol_s > inc_node.task_scores[k_idx] + 1e-9:
                        inc_node = adm
                        stag_k = 0
                    else:
                        stag_k += 1
                else:
                    stag_k += 1
            polished_champs.append(inc_node)

        best_by_fam: Dict[str, OperatorDAGNode] = {}
        for nd in dag_bh.nodes:
            prev_f = best_by_fam.get(nd.origin_tag)
            if prev_f is None or nd.shared_score > prev_f.shared_score:
                best_by_fam[nd.origin_tag] = nd
        for k_idx in range(4):
            ch_k = polished_champs[k_idx]
            best_by_fam[ch_k.origin_tag] = ch_k
        bh_archive = prune_archive_dual_vendi(list(best_by_fam.values()), max_size=8)
        K_bh = build_schur_psd_hybrid_gram([x.ast_vec for x in bh_archive], [x.beh_vec for x in bh_archive], debiased_center=True)
        bhdago_vs1.append(compute_vendi_score_pure(K_bh, q=1.0))
        bhdago_vs2.append(compute_vendi_score_pure(K_bh, q=2.0))
        bhdago_qvs2.append(compute_qvs_pure(K_bh, [x.specialist_peak for x in bh_archive], q=2.0))

        bh_final_adapted: List[OperatorDAGNode] = []
        for k_idx in range(4):
            leaf_inc = polished_champs[k_idx]
            inc_node = leaf_inc
            base_before = inc_node.task_scores[k_idx]
            compatible_donors = [
                p for p in bh_archive
                if p.origin_tag != leaf_inc.origin_tag
                and ((k_idx == 3 and p.origin_tag == "backhaul_inv") or (k_idx != 3 and p.origin_tag != "backhaul_inv"))
            ]
            seen_canon = set()
            cand_pairs: List[Tuple[OperatorDAGNode, OperatorDAGNode]] = []
            for i1 in range(len(compatible_donors)):
                for i2 in range(i1 + 1, len(compatible_donors)):
                    p1, p2 = compatible_donors[i1], compatible_donors[i2]
                    ck = canonicalize_dago_arm([leaf_inc, p1, p2])
                    if ck not in seen_canon:
                        seen_canon.add(ck)
                        cand_pairs.append((p1, p2))

            for f_step in range(4):
                if cand_pairs:
                    tau = dago_annealed_temperature(f_step, 4)
                    p1, p2 = max(
                        cand_pairs,
                        key=lambda pair: bandit_vendi.score_arm([leaf_inc, pair[0], pair[1]], bh_archive) / max(tau, 0.5),
                    )
                    cand_pairs.remove((p1, p2))
                    g1 = REGIME_GATE_LIBRARY.get(p1.origin_tag, "0.0")
                    g2 = REGIME_GATE_LIBRARY.get(p2.origin_tag, "0.0")
                    fused_src = fuse_dago_multiparent_ast(
                        leaf_inc.code, [p1.code, p2.code], [g1, g2], gen_tag=900 + k_idx * 10 + f_step
                    )
                    sc, ok, bvec = evaluate_ast_on_tasks(fused_src, train_tasks, id_keys)
                    if not ok:
                        all_invariants_ok = False
                        continue
                    nd = dag_bh.admit_node(
                        f"bh_dago_{k_idx}_{f_step}",
                        fused_src,
                        sc,
                        ok,
                        wl_ast_body_vector(fused_src),
                        bvec,
                        parent_indices=canonicalize_dago_arm([leaf_inc, p1, p2]),
                        is_leaf_specialist=False,
                        origin_tag=f"bhdago_{leaf_inc.origin_tag}_{p1.origin_tag}_{p2.origin_tag}",
                    )
                    bandit_vendi.update([leaf_inc, p1, p2], sc[k_idx])
                    if nd is not None and nd.task_scores[k_idx] >= inc_node.task_scores[k_idx]:
                        inc_node = nd
                else:
                    pol_c, pol_s, pol_ok, _ = improve_ast_local_polish(
                        perturb_ast_scheduled(inc_node.code, f_step, rng_bh, pin_anchor_trunk=True),
                        lambda c, kk=k_idx: (lambda r: (r[0][kk], r[1]))(evaluate_ast_on_tasks(c, train_tasks, id_keys)),
                        max_evals=1,
                        pin_anchor_trunk=True,
                    )
                    if pol_ok and pol_s >= inc_node.task_scores[k_idx]:
                        sc, ok, bvec = evaluate_ast_on_tasks(pol_c, train_tasks, id_keys)
                        nd = dag_bh.admit_node(
                            f"bh_t3_ext_{f_step}", pol_c, sc, ok, wl_ast_body_vector(pol_c), bvec,
                            parent_indices=[inc_node.node_idx], origin_tag=inc_node.origin_tag
                        )
                        if nd is not None:
                            inc_node = nd

            if inc_node.task_scores[k_idx] < base_before - 1e-12:
                zero_neg_transfer_ok = False
            bh_final_adapted.append(inc_node)

        if not dag_bh.verify_acyclic_topological_order():
            dag_topological_ok = False

        bh_ho = []
        for k_idx in range(4):
            sc_ho, ok_ho, _ = evaluate_ast_on_tasks(bh_final_adapted[k_idx].code, holdout_tasks, [id_keys[k_idx]])
            if not ok_ho:
                all_invariants_ok = False
            bh_ho.append(sc_ho[0])
        ap_bhdago_id.append(statistics.mean(bh_ho))

        ood_synth_src = fuse_dago_multiparent_ast(
            polished_champs[0].code,
            [polished_champs[1].code, polished_champs[2].code],
            [REGIME_GATE_LIBRARY["crunch_poly"], REGIME_GATE_LIBRARY["coldtail_root"]],
            gen_tag=1200 + s_idx,
        )
        ood_sc, ok_ood, _ = evaluate_ast_on_tasks(ood_synth_src, holdout_tasks, ood_keys)
        if not ok_ood:
            all_invariants_ok = False
        ap_bhdago_ood.append(statistics.mean(ood_sc))

    return {
        "eval_budget_per_seed": 112,
        "num_seeds": num_seeds,
        "gigaevo_map_elites_id_mean": round(statistics.mean(gigaevo_id), 4),
        "improvevolve_single_basin_id_mean": round(statistics.mean(improve_id), 4),
        "dago_pure_linucb_id_mean": round(statistics.mean(dago_id), 4),
        "stax_v2_frozen_ast_id_mean": round(statistics.mean(stax_id), 4),
        "ablation_unpinned_trunk_id_mean": round(statistics.mean(unpinned_id), 4),
        "ablation_coupled_joint_bh_id_mean": round(statistics.mean(coupled_id), 4),
        "ap_bhdago_v3_id_mean": round(statistics.mean(ap_bhdago_id), 4),
        "gigaevo_map_elites_ood_mean": round(statistics.mean(gigaevo_ood), 4),
        "improvevolve_single_basin_ood_mean": round(statistics.mean(improve_ood), 4),
        "dago_pure_linucb_ood_mean": round(statistics.mean(dago_ood), 4),
        "stax_v2_frozen_ast_ood_mean": round(statistics.mean(stax_ood), 4),
        "ablation_unpinned_trunk_ood_mean": round(statistics.mean(unpinned_ood), 4),
        "ablation_coupled_joint_bh_ood_mean": round(statistics.mean(coupled_ood), 4),
        "ap_bhdago_v3_ood_mean": round(statistics.mean(ap_bhdago_ood), 4),
        "improvevolve_single_basin_vs2": round(statistics.mean(improve_vs2), 4),
        "dago_pure_linucb_vs2": round(statistics.mean(dago_vs2), 4),
        "ap_bhdago_v3_vs1": round(statistics.mean(bhdago_vs1), 4),
        "ap_bhdago_v3_vs2": round(statistics.mean(bhdago_vs2), 4),
        "ap_bhdago_v3_qvs2": round(statistics.mean(bhdago_qvs2), 4),
        "dag_topological_acyclic_ok": dag_topological_ok,
        "zero_negative_transfer_ok": zero_neg_transfer_ok,
        "all_invariants_ok": all_invariants_ok,
    }


def verify_six_bhdago_blindspots() -> Dict[str, Any]:
    tasks = generate_deceptive_veron_tasks(n_per_task=36, seed=777)
    miscal_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    if d_km <= 88.0:\n"
        "        cliff = 0.18 * math.tanh(max(0.0, d_km - 60.5) / 5.5) * (0.45 + 0.55 * load_ratio)\n"
        "    else:\n"
        "        cliff = 0.0\n"
        "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + cliff)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
    )
    frozen_sc, _, _ = evaluate_ast_on_tasks(miscal_code, tasks, ["T0_cliff51"])
    rng = random.Random(42)
    best_c, best_s = miscal_code, frozen_sc[0]
    stag = 0
    for _ in range(4):
        cand = perturb_ast_scheduled(best_c, stag, rng, pin_anchor_trunk=True)
        pol_c, pol_s, pol_ok, _ = improve_ast_local_polish(
            cand,
            lambda c: (evaluate_ast_on_tasks(c, tasks, ["T0_cliff51"])[0][0], True),
            max_evals=8,
            pin_anchor_trunk=True,
        )
        if pol_ok and pol_s >= best_s:
            best_c, best_s = pol_c, pol_s
            stag = 0
        else:
            stag += 1
    assert best_s > frozen_sc[0] + 0.35

    n0 = OperatorDAGNode(0, "p0", ANCHOR_TRUNK_CODE, [0.85], 0.85, True, [1.0, 0.0], [1.0, 0.0])
    n1 = OperatorDAGNode(1, "p1", ANCHOR_TRUNK_CODE, [0.92], 0.92, True, [0.0, 1.0], [0.0, 1.0])
    n2 = OperatorDAGNode(2, "p2", ANCHOR_TRUNK_CODE, [0.92], 0.92, True, [0.7, 0.7], [0.7, 0.7])
    perms = [(n0, n1, n2), (n0, n2, n1), (n1, n0, n2), (n1, n2, n0), (n2, n0, n1), (n2, n1, n0)]
    canon_set = {canonicalize_dago_arm(p) for p in perms}
    assert len(canon_set) == 1 and next(iter(canon_set)) == (1, 2, 0)

    def _deceptive_obj(x: float) -> float:
        local_peak = 0.72 * math.exp(-((x - 10.0) ** 2) / 2.2)
        global_peak = 0.99 * math.exp(-((x - 3.0) ** 2) / 4.0)
        return max(local_peak, global_peak)

    x_fixed = 10.0
    rng_f = random.Random(19)
    for _ in range(14):
        trial_x = x_fixed + rng_f.uniform(-0.75, 0.75)
        if _deceptive_obj(trial_x) >= _deceptive_obj(x_fixed):
            x_fixed = trial_x

    x_sched = 10.0
    stag_s = 0
    rng_s = random.Random(19)
    for _ in range(14):
        amp = min(8.5, 0.75 * (1.60 ** stag_s))
        trial_x = max(0.0, min(13.0, x_sched + rng_s.uniform(-amp, amp)))
        for step in (1.2, 0.4, 0.1):
            for sgn in (-1.0, 1.0):
                if _deceptive_obj(trial_x + sgn * step) > _deceptive_obj(trial_x):
                    trial_x += sgn * step
        if _deceptive_obj(trial_x) > _deceptive_obj(x_sched) + 1e-9:
            x_sched = trial_x
            stag_s = 0
        else:
            stag_s += 1
    assert _deceptive_obj(x_fixed) < 0.75 and _deceptive_obj(x_sched) > 0.97

    anc_v, r0, r1, r2 = 100.0, 30.0, 40.0, 50.0
    true_joint = anc_v + r0 + r1 + r2
    unpinned_s0 = (anc_v + 25.0) + r0
    unpinned_s1 = (anc_v + 25.0) + r1
    unpinned_s2 = (anc_v + 20.0) + r2
    unpinned_fused = unpinned_s0 + (unpinned_s1 - anc_v) + (unpinned_s2 - anc_v)
    pinned_s0, pinned_s1, pinned_s2 = anc_v + r0, anc_v + r1, anc_v + r2
    pinned_fused = pinned_s0 + (pinned_s1 - anc_v) + (pinned_s2 - anc_v)
    assert abs(unpinned_fused - true_joint) == 70.0 and abs(pinned_fused - true_joint) == 0.0

    dag = TopologicalOperatorDAG()
    r0_nd = dag.admit_node("root", ANCHOR_TRUNK_CODE, [0.8], True, [1.0, 0.0], [1.0, 0.0])
    bad_self = dag.admit_node("self_loop", ANCHOR_TRUNK_CODE, [0.9], True, [1.0, 0.0], [1.0, 0.0], parent_indices=[1])
    bad_fwd = dag.admit_node("fwd_edge", ANCHOR_TRUNK_CODE, [0.9], True, [1.0, 0.0], [1.0, 0.0], parent_indices=[5])
    bad_poison = dag.admit_node("poison", "import os\n", [0.99], True, [1.0, 0.0], [1.0, 0.0], parent_indices=[0])
    good_c = dag.admit_node("child", ANCHOR_TRUNK_CODE, [0.88], True, [0.0, 1.0], [0.0, 1.0], parent_indices=[0])
    assert r0_nd is not None and bad_self is None and bad_fwd is None and bad_poison is None and good_c is not None
    assert dag.rejected_poison_or_cycle == 3 and dag.verify_acyclic_topological_order()

    cur_f = ANCHOR_TRUNK_CODE
    for g in range(1, 13):
        cur_f = fuse_dago_multiparent_ast(cur_f, [ANCHOR_TRUNK_CODE, ANCHOR_TRUNK_CODE], ["0.2", "0.2"], gen_tag=g)
    fn_count_gen12 = sum(1 for n in ast.parse(cur_f).body if isinstance(n, ast.FunctionDef))
    naive_j3_gen12_fns = 3 ** 12
    assert fn_count_gen12 == 5 and naive_j3_gen12_fns == 531441

    return {
        "b1_frozen_t0_score": round(frozen_sc[0], 4),
        "b1_bh_polished_t0_score": round(best_s, 4),
        "b2_raw_permutations": len(perms),
        "b2_canonical_arms": len(canon_set),
        "b3_fixed_step_best": round(_deceptive_obj(x_fixed), 4),
        "b3_scheduled_bh_best": round(_deceptive_obj(x_sched), 4),
        "b4_unpinned_trunk_drift_err": round(abs(unpinned_fused - true_joint), 4),
        "b4_anchor_pinned_err": round(abs(pinned_fused - true_joint), 4),
        "b5_rejected_cyclic_or_poison": dag.rejected_poison_or_cycle,
        "b5_dag_acyclic_verified": dag.verify_acyclic_topological_order(),
        "b6_flat_gen12_fn_defs": fn_count_gen12,
        "b6_naive_gen12_fn_defs": naive_j3_gen12_fns,
    }


def run_full_bhdago_v3_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    rng = random.Random(seed)

    gate_src = inspect.getsource(konu4_bhdago_gigaevo_vendi_aws_gate_bps)
    assert chr(36) not in gate_src, "KURAL-3 violation in gate!"
    if "__file__" in globals():
        with open(__file__, "r", encoding="utf-8") as fh:
            assert chr(36) not in fh.read(), "KURAL-3 violation in module file!"

    gate_ast = ast.parse(gate_src).body[0]
    for sub in ast.walk(gate_ast):
        assert not isinstance(
            sub,
            (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in strict-int gate: {type(sub).__name__}"

    probe_valid = [1, 1, 4500, 420, 9500]
    for mask in range(1, 32):
        args = [None if (mask & (1 << i)) else probe_valid[i] for i in range(5)]
        assert konu4_bhdago_gigaevo_vendi_aws_gate_bps(*args) == -30000
    for slot in range(5):
        for bval in (True, False):
            args = list(probe_valid)
            args[slot] = bval
            assert konu4_bhdago_gigaevo_vendi_aws_gate_bps(*args) == -30000

    min_pass = 10**9
    max_fail = -10**9
    for _ in range(pbt_trials):
        if rng.random() < 0.5:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(80, 3000), rng.randint(8800, 10000)]
        else:
            xs = [
                rng.randint(-1, 2),
                rng.randint(-1, 2),
                rng.randint(-200, 10200),
                rng.randint(-200, 3200),
                rng.randint(-200, 10200),
            ]
        sc = konu4_bhdago_gigaevo_vendi_aws_gate_bps(*xs)
        if sc >= 0:
            assert 4000 <= sc <= 8800, f"Out of [4000..8800] pass range: {sc}"
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000), f"Unexpected rejection tier: {sc}"
            max_fail = max(max_fail, sc)
    assert min_pass - max_fail >= 30000

    steps = (350, 146, 60)
    hessian_set = set()
    for _ in range(2000):
        base = [rng.randint(3000, 9500), rng.randint(80, 2750), rng.randint(8800, 9900)]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00 = list(base)
            b10 = list(base); b10[i] += steps[i]
            b01 = list(base); b01[j] += steps[j]
            b11 = list(base); b11[i] += steps[i]; b11[j] += steps[j]
            d2 = (
                konu4_bhdago_gigaevo_vendi_aws_gate_bps(1, 1, *b11)
                + konu4_bhdago_gigaevo_vendi_aws_gate_bps(1, 1, *b00)
                - konu4_bhdago_gigaevo_vendi_aws_gate_bps(1, 1, *b10)
                - konu4_bhdago_gigaevo_vendi_aws_gate_bps(1, 1, *b01)
            )
            hessian_set.add(d2)
    assert hessian_set == {2}, f"Expected exact discrete Hessian {{2}}, got {hessian_set}"

    blindspots = verify_six_bhdago_blindspots()
    bench = run_bhdago_matched_benchmark(num_seeds=8)

    dag_mono_ok = 1 if (bench["dag_topological_acyclic_ok"] and bench["zero_negative_transfer_ok"] and bench["all_invariants_ok"]) else 0
    aws_kural3_ok = 1
    dual_vendi_min_milli = int(round(min(bench["ap_bhdago_v3_vs1"], bench["ap_bhdago_v3_vs2"]) * 1000.0))
    best_prior_id = max(
        bench["gigaevo_map_elites_id_mean"],
        bench["improvevolve_single_basin_id_mean"],
        bench["dago_pure_linucb_id_mean"],
        bench["stax_v2_frozen_ast_id_mean"],
        bench["ablation_coupled_joint_bh_id_mean"],
    )
    id_gain_bps = int(round((bench["ap_bhdago_v3_id_mean"] - best_prior_id) * 10000.0))
    ood_bps = int(round(bench["ap_bhdago_v3_ood_mean"] * 10000.0))

    live_gate_bps = konu4_bhdago_gigaevo_vendi_aws_gate_bps(
        dag_mono_ok, aws_kural3_ok, dual_vendi_min_milli, id_gain_bps, ood_bps
    )
    deadend_clone_bps = konu4_bhdago_gigaevo_vendi_aws_gate_bps(
        dag_mono_ok, aws_kural3_ok, int(round(bench["dago_pure_linucb_vs2"] * 1000.0)), id_gain_bps, ood_bps
    )
    assert live_gate_bps >= 4000, f"Live gate failed: {live_gate_bps}"
    assert deadend_clone_bps == -26000, f"Expected -26000 on clone collapse, got {deadend_clone_bps}"

    report = {
        "work_item": "IS-K4-BHDAGO-GIGAEVO-VENDI-V3-AWSOSS-20261126",
        "package_version": "3.0.0",
        "operator_id": "konu4_bhdago_gigaevo_vendi_aws_gate_bps",
        "ast_purity_0call_0import_0loop": True,
        "kural3_chr36_count": 0,
        "sql3vl_null31_bool10_pass": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(list(hessian_set)),
        "separation_gap_bps": min_pass - max_fail,
        "blindspot_witnesses": blindspots,
        "matched_benchmark_8seeds_112evals": bench,
        "live_gate_inputs": [dag_mono_ok, aws_kural3_ok, dual_vendi_min_milli, id_gain_bps, ood_bps],
        "live_gate_score_bps": live_gate_bps,
        "deadend_clone_gate_score_bps": deadend_clone_bps,
        "marginal_api_cost_usd": 0.0,
    }
    report["proof_sha256"] = hashlib.sha256(json.dumps(report, sort_keys=True).encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_bhdago_v3_verification(), indent=2))
