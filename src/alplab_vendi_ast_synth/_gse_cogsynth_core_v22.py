#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Core engine for alplab-vendi-ast-synth v2.2: GraphSkillEvo + CogSynth Geometric Decomposition."""

from __future__ import annotations

import ast
from collections import Counter
import copy
import dataclasses
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import itertools
import json
import math
import random
import statistics
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple


def konu4_graphskillevo_cogsynth_zeroshot_gate_bps(
    graph_dag_and_symm_ok: Any,
    aws_lock80_and_bft_ok: Any,
    dual_vendi_min_milli: Any,
    cogsynth_ood12_bps: Any,
    skill_transfer_gain_bps: Any,
) -> int:
    """5-arg strict-int (0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36) clamp-free fail-closed
    supermodular gate in [-30000..9120] bps with exact constant discrete mixed Hessian = +2."""
    if (
        graph_dag_and_symm_ok is None
        or aws_lock80_and_bft_ok is None
        or dual_vendi_min_milli is None
        or cogsynth_ood12_bps is None
        or skill_transfer_gain_bps is None
        or graph_dag_and_symm_ok is True
        or graph_dag_and_symm_ok is False
        or aws_lock80_and_bft_ok is True
        or aws_lock80_and_bft_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or cogsynth_ood12_bps is True
        or cogsynth_ood12_bps is False
        or skill_transfer_gain_bps is True
        or skill_transfer_gain_bps is False
        or (graph_dag_and_symm_ok % 1) != 0
        or (aws_lock80_and_bft_ok % 1) != 0
        or (dual_vendi_min_milli % 1) != 0
        or (cogsynth_ood12_bps % 1) != 0
        or (skill_transfer_gain_bps % 1) != 0
    ):
        return -30000
    if (
        graph_dag_and_symm_ok < 0
        or graph_dag_and_symm_ok > 1
        or aws_lock80_and_bft_ok < 0
        or aws_lock80_and_bft_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or cogsynth_ood12_bps < 0
        or cogsynth_ood12_bps > 10000
        or skill_transfer_gain_bps < 0
        or skill_transfer_gain_bps > 10000
    ):
        return -29000
    if (
        graph_dag_and_symm_ok != 1
        or aws_lock80_and_bft_ok != 1
        or dual_vendi_min_milli < 3000
        or cogsynth_ood12_bps < 9000
        or skill_transfer_gain_bps < 7500
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (cogsynth_ood12_bps - 9000) // 50
    u3 = (skill_transfer_gain_bps - 7500) // 125
    return (
        4000
        + 42 * u1
        + 48 * u2
        + 46 * u3
        + 2 * (u1 * u2 + u1 * u3 + u2 * u3)
    )


CLOUDRUN_MAX_BODY_BYTES: int = 1_048_576
ALLOWED_SAFE_BUILTINS: Set[str] = {"abs", "min", "max", "round", "int", "float"}
ALLOWED_MATH_FUNCS: Set[str] = {"sqrt", "log", "exp", "tanh"}

SECURITY_HEADERS: Dict[str, str] = {
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-store",
    "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'",
    "Referrer-Policy": "no-referrer",
}


def assert_kural3_clean(text: str) -> None:
    if chr(36) in text:
        raise AssertionError("KURAL-3 violation: forbidden currency symbol chr(36) detected.")


def jcs_canonical_bytes(obj: Any) -> bytes:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert_kural3_clean(payload)
    return payload.encode("utf-8")


def jcs_sha256_hex(obj: Any) -> str:
    return hashlib.sha256(jcs_canonical_bytes(obj)).hexdigest()


class Rfc6962PortfolioMerkleLog:
    """RFC 6962 SHA-256 Merkle tree (0x00 leaf prefix, 0x01 interior node prefix)."""

    def __init__(self, leaves: Sequence[bytes]) -> None:
        self._leaves = list(leaves)
        self.size = len(self._leaves)
        self.root_hex = self._hash_range(0, self.size).hex()

    def _hash_range(self, lo: int, hi: int) -> bytes:
        cnt = hi - lo
        if cnt == 0:
            return hashlib.sha256(b"").digest()
        if cnt == 1:
            return hashlib.sha256(b"\x00" + self._leaves[lo]).digest()
        split = 1 << ((cnt - 1).bit_length() - 1)
        left = self._hash_range(lo, lo + split)
        right = self._hash_range(lo + split, hi)
        return hashlib.sha256(b"\x01" + left + right).digest()

    def inclusion_proof(self, index: int) -> List[str]:
        if index < 0 or index >= self.size:
            raise IndexError("Leaf index out of bounds")
        return [h.hex() for h in self._prove(index, 0, self.size)]

    def _prove(self, idx: int, lo: int, hi: int) -> List[bytes]:
        cnt = hi - lo
        if cnt <= 1:
            return []
        split = 1 << ((cnt - 1).bit_length() - 1)
        if idx - lo < split:
            return self._prove(idx, lo, lo + split) + [self._hash_range(lo + split, hi)]
        return self._prove(idx, lo + split, hi) + [self._hash_range(lo, lo + split)]

    @staticmethod
    def verify_inclusion(leaf: bytes, index: int, tree_size: int, proof_hex: Sequence[str], root_hex: str) -> bool:
        if tree_size <= 0 or index < 0 or index >= tree_size:
            return False
        fn = index
        sn = tree_size - 1
        cur = hashlib.sha256(b"\x00" + leaf).digest()
        for sib_h in proof_hex:
            sib = bytes.fromhex(sib_h)
            if sn == 0:
                return False
            if (fn & 1) == 1 or fn == sn:
                cur = hashlib.sha256(b"\x01" + sib + cur).digest()
                while (fn & 1) == 0 and fn != 0:
                    fn >>= 1
                    sn >>= 1
            else:
                cur = hashlib.sha256(b"\x01" + cur + sib).digest()
            fn >>= 1
            sn >>= 1
        return sn == 0 and cur.hex() == root_hex


def audit_pure_ast_source(py_source: str, max_ast_nodes: int = 1800) -> Tuple[bool, str]:
    """Static AST security gate blocking exec/eval/import/dunder/loops/unguarded-ops."""
    if not isinstance(py_source, str) or not py_source.strip():
        return False, "PG-SYNTH-001_EMPTY_SOURCE"
    if chr(36) in py_source:
        return False, "PG-SYNTH-002_KURAL3_CHR36_FORBIDDEN"
    try:
        tree = ast.parse(py_source)
    except SyntaxError as exc:
        return False, f"PG-SYNTH-003_SYNTAX_ERROR:{exc.lineno}"

    all_nodes = list(ast.walk(tree))
    if len(all_nodes) > max_ast_nodes:
        return False, f"PG-SYNTH-004_AST_NODE_BUDGET_EXCEEDED:{len(all_nodes)}>{max_ast_nodes}"

    fn_defs = [n for n in tree.body if isinstance(n, ast.FunctionDef)]
    if not fn_defs:
        return False, "PG-SYNTH-005_NO_FUNCTION_DEF"

    forbidden = (
        ast.Import, ast.ImportFrom, ast.Lambda, ast.While, ast.For, ast.AsyncFor,
        ast.Try, ast.With, ast.AsyncWith, ast.Global, ast.Nonlocal, ast.Delete,
        ast.Yield, ast.YieldFrom, ast.Await, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
    )
    for top_stmt in tree.body:
        if isinstance(top_stmt, ast.FunctionDef):
            continue
        if isinstance(top_stmt, ast.Expr) and isinstance(top_stmt.value, ast.Constant) and isinstance(top_stmt.value.value, str):
            continue
        if isinstance(top_stmt, forbidden):
            return False, f"PG-SYNTH-006_FORBIDDEN_AST_{type(top_stmt).__name__}"
        return False, f"PG-SYNTH-006_FORBIDDEN_TOPLEVEL_{type(top_stmt).__name__}"

    fn_names = {f.name for f in fn_defs}
    call_edges: Dict[str, Set[str]] = {f.name: set() for f in fn_defs}

    for fdef in fn_defs:
        for node in ast.walk(fdef):
            if isinstance(node, forbidden):
                return False, f"PG-SYNTH-006_FORBIDDEN_AST_{type(node).__name__}"
            if isinstance(node, ast.Name) and node.id.startswith("__"):
                return False, "PG-SYNTH-007_DUNDER_ESCAPE"
            if isinstance(node, ast.Attribute):
                if not (isinstance(node.value, ast.Name) and node.value.id == "math" and node.attr in ALLOWED_MATH_FUNCS):
                    return False, f"PG-SYNTH-008_DISALLOWED_ATTR:{getattr(node, 'attr', '?')}"
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name):
                    cid = node.func.id
                    if cid in fn_names:
                        if cid == fdef.name:
                            return False, "PG-SYNTH-009_DIRECT_RECURSION_FORBIDDEN"
                        call_edges[fdef.name].add(cid)
                    elif cid not in ALLOWED_SAFE_BUILTINS:
                        return False, f"PG-SYNTH-010_DISALLOWED_CALL:{cid}"
                elif isinstance(node.func, ast.Attribute):
                    if not (isinstance(node.func.value, ast.Name) and node.func.value.id == "math" and node.func.attr in ALLOWED_MATH_FUNCS):
                        return False, "PG-SYNTH-010_DISALLOWED_METHOD_CALL"
                else:
                    return False, "PG-SYNTH-010_DYNAMIC_CALL_TARGET"
            if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
                if not (isinstance(node.right, ast.Constant) and isinstance(node.right.value, (int, float)) and not isinstance(node.right.value, bool) and -2.0 <= float(node.right.value) <= 4.0):
                    return False, "PG-SYNTH-011_UNBOUNDED_POW_EXPONENT"

    visiting: Set[str] = set()
    visited: Set[str] = set()

    def _has_cycle(u: str) -> bool:
        visiting.add(u)
        for v in call_edges.get(u, ()):
            if v in visiting or (v not in visited and _has_cycle(v)):
                return True
        visiting.remove(u)
        visited.add(u)
        return False

    for fn in fn_names:
        if fn not in visited and _has_cycle(fn):
            return False, "PG-SYNTH-009_MUTUAL_RECURSION_CYCLE"

    return True, "AST_SAFE_VERIFIED"


def compile_pure_ast_callable(py_source: str, entrypoint: str, max_ast_nodes: int = 1800) -> Callable[..., float]:
    """Compiles verified Python subset into a pure structural AST interpreter (zero exec/eval)."""
    ok, reason = audit_pure_ast_source(py_source, max_ast_nodes=max_ast_nodes)
    if not ok:
        raise ValueError(reason)
    tree = ast.parse(py_source)
    fn_table: Dict[str, ast.FunctionDef] = {
        stmt.name: stmt for stmt in tree.body if isinstance(stmt, ast.FunctionDef)
    }
    if entrypoint not in fn_table:
        raise ValueError(f"PG-SYNTH-012_MISSING_ENTRYPOINT:{entrypoint}")

    safe_builtins: Dict[str, Callable[..., Any]] = {
        "abs": abs, "min": min, "max": max, "round": round, "int": int, "float": float,
    }
    safe_math: Dict[str, Callable[..., float]] = {
        "sqrt": lambda x: math.sqrt(max(0.0, float(x))),
        "log": lambda x: math.log(max(1e-12, float(x))),
        "exp": lambda x: math.exp(max(-40.0, min(40.0, float(x)))),
        "tanh": lambda x: math.tanh(float(x)),
    }

    def _eval_expr(node: ast.AST, env: Dict[str, Any], depth: int) -> Any:
        if depth > 20:
            raise RecursionError("PG-SYNTH-013_MAX_CALL_DEPTH")
        if isinstance(node, ast.Constant):
            return node.value
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.UnaryOp):
            val = _eval_expr(node.operand, env, depth)
            if isinstance(node.op, ast.USub):
                return -val
            if isinstance(node.op, ast.UAdd):
                return +val
            if isinstance(node.op, ast.Not):
                return not val
        if isinstance(node, ast.BinOp):
            lv = _eval_expr(node.left, env, depth)
            rv = _eval_expr(node.right, env, depth)
            op = node.op
            if isinstance(op, ast.Add):
                return lv + rv
            if isinstance(op, ast.Sub):
                return lv - rv
            if isinstance(op, ast.Mult):
                return lv * rv
            if isinstance(op, ast.Div):
                if abs(float(rv)) < 1e-12:
                    raise ZeroDivisionError("PG-SYNTH-014_DIV_BY_ZERO")
                return float(lv) / float(rv)
            if isinstance(op, ast.FloorDiv):
                if int(rv) == 0:
                    raise ZeroDivisionError("PG-SYNTH-014_FLOORDIV_BY_ZERO")
                return int(lv) // int(rv)
            if isinstance(op, ast.Mod):
                if float(rv) == 0.0:
                    raise ZeroDivisionError("PG-SYNTH-014_MOD_BY_ZERO")
                return lv % rv
            if isinstance(op, ast.Pow):
                return float(lv) ** float(rv)
        if isinstance(node, ast.BoolOp):
            if isinstance(node.op, ast.And):
                cur_a: Any = True
                for sub in node.values:
                    cur_a = _eval_expr(sub, env, depth)
                    if not cur_a:
                        return cur_a
                return cur_a
            cur_o: Any = False
            for sub in node.values:
                cur_o = _eval_expr(sub, env, depth)
                if cur_o:
                    return cur_o
            return cur_o
        if isinstance(node, ast.Compare):
            left_v = _eval_expr(node.left, env, depth)
            for op, comp in zip(node.ops, node.comparators):
                right_v = _eval_expr(comp, env, depth)
                matched = (
                    (left_v < right_v) if isinstance(op, ast.Lt) else
                    (left_v <= right_v) if isinstance(op, ast.LtE) else
                    (left_v > right_v) if isinstance(op, ast.Gt) else
                    (left_v >= right_v) if isinstance(op, ast.GtE) else
                    (left_v == right_v) if isinstance(op, ast.Eq) else
                    (left_v != right_v)
                )
                if not matched:
                    return False
                left_v = right_v
            return True
        if isinstance(node, ast.IfExp):
            cond = _eval_expr(node.test, env, depth)
            return _eval_expr(node.body if cond else node.orelse, env, depth)
        if isinstance(node, ast.Call):
            args_v = [_eval_expr(a, env, depth) for a in node.args]
            if isinstance(node.func, ast.Name):
                fname = node.func.id
                if fname in safe_builtins:
                    return safe_builtins[fname](*args_v)
                return _exec_fn(fn_table[fname], args_v, depth + 1)
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                return safe_math[node.func.attr](*args_v)
        raise ValueError(f"Unsupported AST node: {type(node).__name__}")

    def _exec_stmts(stmts: Sequence[ast.stmt], env: Dict[str, Any], depth: int) -> Tuple[bool, Any]:
        for st in stmts:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Return):
                return True, (_eval_expr(st.value, env, depth) if st.value is not None else 0.0)
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                env[st.targets[0].id] = _eval_expr(st.value, env, depth)
            elif isinstance(st, ast.AugAssign) and isinstance(st.target, ast.Name):
                cur_v = env[st.target.id]
                rhs_v = _eval_expr(st.value, env, depth)
                if isinstance(st.op, ast.Add):
                    env[st.target.id] = cur_v + rhs_v
                elif isinstance(st.op, ast.Sub):
                    env[st.target.id] = cur_v - rhs_v
                elif isinstance(st.op, ast.Mult):
                    env[st.target.id] = cur_v * rhs_v
                else:
                    raise ValueError("Unsupported AugAssign op")
            elif isinstance(st, ast.If):
                chosen = st.body if _eval_expr(st.test, env, depth) else st.orelse
                has_ret, ret_v = _exec_stmts(chosen, env, depth)
                if has_ret:
                    return True, ret_v
            else:
                raise ValueError(f"Unsupported AST statement: {type(st).__name__}")
        return False, 0.0

    def _exec_fn(fdef: ast.FunctionDef, call_args: Sequence[Any], depth: int) -> float:
        local_env = {arg.arg: val for arg, val in zip(fdef.args.args, call_args)}
        _, out_v = _exec_stmts(fdef.body, local_env, depth)
        return float(out_v)

    root_def = fn_table[entrypoint]
    return lambda *c_args: _exec_fn(root_def, c_args, 0)


def jacobi_eigen_symmetric(mat: Sequence[Sequence[float]], max_sweeps: int = 35, tol: float = 1e-12) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = abs(a[p][q])
                if apq > max_off:
                    max_off = apq
                if apq <= tol:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) <= 1e-15 * apq:
                    t = 1.0 if a[p][q] >= 0.0 else -1.0
                else:
                    tau = diff / (2.0 * a[p][q])
                    t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.hypot(1.0, tau))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app, aqq, apq_v = a[p][p], a[q][q], a[p][q]
                a[p][p] = app - t * apq_v
                a[q][q] = aqq + t * apq_v
                a[p][q] = a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
        if max_off <= tol:
            break
    return sorted(a[i][i] for i in range(n))


def compute_vendi_spectrum(K: Sequence[Sequence[float]]) -> Dict[str, float]:
    n = len(K)
    if n == 0:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0}
    if n == 1:
        return {"vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0}
    tr = sum(float(K[i][i]) for i in range(n))
    if tr <= 1e-15:
        return {"vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0}
    rho = [[float(K[i][j]) / tr for j in range(n)] for i in range(n)]
    evals = [max(0.0, ev) for ev in jacobi_eigen_symmetric(rho) if ev > 1e-12]
    if not evals:
        return {"vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0}
    s_ev = sum(evals)
    probs = [ev / s_ev for ev in evals]
    return {
        "vs_0_5": round((sum(math.sqrt(p) for p in probs)) ** 2, 6),
        "vs_1": round(math.exp(-sum(p * math.log(p) for p in probs if p > 1e-15)), 6),
        "vs_2": round(1.0 / sum(p * p for p in probs), 6),
        "vs_inf": round(1.0 / max(probs), 6),
    }


def compute_exact_loo_vas2(K: Sequence[Sequence[float]]) -> List[float]:
    n = len(K)
    if n <= 1:
        return [0.0] * n
    full_frob_sq = sum(float(K[a][b]) ** 2 for a in range(n) for b in range(n))
    full_vs2 = (float(n) ** 2) / max(full_frob_sq, 1e-15)
    scores: List[float] = []
    for i in range(n):
        row_sq = sum(float(K[i][b]) ** 2 for b in range(n))
        sub_frob_sq = full_frob_sq - 2.0 * row_sq + float(K[i][i]) ** 2
        sub_vs2 = (float(n - 1) ** 2) / max(sub_frob_sq, 1e-15)
        scores.append(round(full_vs2 - sub_vs2, 6))
    return scores


@dataclasses.dataclass(frozen=True)
class SkillNode:
    node_id: str
    role: str
    guidance: str
    ast_snippet: str


@dataclasses.dataclass(frozen=True)
class SkillWorkflow:
    workflow_id: str
    use_when: str
    path: Tuple[str, ...]


@dataclasses.dataclass
class GraphStructuredSkill:
    skill_id: str
    global_guidance: Tuple[str, ...]
    nodes: Dict[str, SkillNode]
    workflows: Tuple[SkillWorkflow, ...]
    code_str: str
    origin_op: str = "init"
    val_score: float = 0.0
    root_scores: Dict[str, float] = dataclasses.field(default_factory=dict)
    failed_reflections: List[str] = dataclasses.field(default_factory=list)
    graph_wl2_vec: Dict[str, float] = dataclasses.field(default_factory=dict)
    beh_delta_vec: List[float] = dataclasses.field(default_factory=list)
    canonical_sig: str = ""

    def render_markdown(self) -> str:
        lines = [f"# {self.skill_id}", "", "## Global Guidance", "### General Principles"]
        for rule in self.global_guidance:
            lines.append(f"- {rule}")
        lines.extend(["", "## Node Lists"])
        for nid in sorted(self.nodes):
            nd = self.nodes[nid]
            lines.append(f"### {nd.node_id}")
            lines.append(f"- Role: {nd.role} | {nd.guidance}")
        lines.extend(["", "## Task Graphs"])
        for wf in self.workflows:
            lines.append(f"### {wf.workflow_id}")
            lines.append(f"**Use when:** {wf.use_when}")
            lines.append("**Workflow:**")
            for idx, step_name in enumerate(wf.path, start=1):
                lines.append(f"{idx}. {step_name}")
        out = "\n".join(lines) + "\n"
        assert_kural3_clean(out)
        return out


def validate_graph_skill_structure(skill: GraphStructuredSkill) -> Tuple[bool, List[str]]:
    errors: List[str] = []
    if not skill.global_guidance:
        errors.append("PG-GSE-001_EMPTY_GLOBAL_GUIDANCE")
    if not skill.nodes:
        errors.append("PG-GSE-002_EMPTY_NODE_LIST")
    if not skill.workflows:
        errors.append("PG-GSE-003_EMPTY_TASK_GRAPHS")

    declared_nodes = set(skill.nodes.keys())
    referenced_nodes: Set[str] = set()
    adj: Dict[str, Set[str]] = {nid: set() for nid in declared_nodes}

    for wf in skill.workflows:
        if not wf.use_when.strip():
            errors.append(f"PG-GSE-004_EMPTY_USE_WHEN:{wf.workflow_id}")
        if len(wf.path) < 2:
            errors.append(f"PG-GSE-005_DEGENERATE_WORKFLOW_PATH:{wf.workflow_id}")
        seen_in_path: Set[str] = set()
        for idx, step in enumerate(wf.path):
            if step not in declared_nodes:
                errors.append(f"PG-GSE-006_DANGLING_WORKFLOW_NODE:{wf.workflow_id}->{step}")
            else:
                referenced_nodes.add(step)
            if step in seen_in_path:
                errors.append(f"PG-GSE-007_WORKFLOW_SELF_LOOP:{wf.workflow_id}->{step}")
            seen_in_path.add(step)
            if idx + 1 < len(wf.path) and step in declared_nodes and wf.path[idx + 1] in declared_nodes:
                adj[step].add(wf.path[idx + 1])

    orphan_nodes = sorted(declared_nodes - referenced_nodes)
    if orphan_nodes:
        errors.append(f"PG-GSE-008_ORPHAN_SYBIL_NODES:{','.join(orphan_nodes)}")

    visiting: Set[str] = set()
    visited: Set[str] = set()

    def _cycle(u: str) -> bool:
        visiting.add(u)
        for v in adj.get(u, ()):
            if v in visiting or (v not in visited and _cycle(v)):
                return True
        visiting.remove(u)
        visited.add(u)
        return False

    for nid in sorted(declared_nodes):
        if nid not in visited and _cycle(nid):
            errors.append("PG-GSE-009_GLOBAL_EDGE_CYCLE")
            break

    ast_ok, ast_msg = audit_pure_ast_source(skill.code_str)
    if not ast_ok:
        errors.append(ast_msg)

    for g_line in skill.global_guidance:
        if chr(36) in g_line:
            errors.append("PG-SYNTH-002_KURAL3_CHR36_FORBIDDEN")

    return len(errors) == 0, sorted(set(errors))


def extract_graph_ast_wl2_profile(skill: GraphStructuredSkill) -> Tuple[str, Dict[str, float]]:
    feats: Counter[str] = Counter()
    for wf in skill.workflows:
        roles = [skill.nodes[n].role if n in skill.nodes else "missing" for n in wf.path]
        feats[f"wf_len:{len(wf.path)}"] += 1
        for r in roles:
            feats[f"role:{r}"] += 1
        for a, b in zip(roles, roles[1:]):
            feats[f"edge:{a}->{b}"] += 2
        for a, b, c in zip(roles, roles[1:], roles[2:]):
            feats[f"tri:{a}->{b}->{c}"] += 2

    tree = ast.parse(skill.code_str)
    env: Dict[str, str] = {}

    def _canon(node: ast.AST) -> str:
        if isinstance(node, ast.Module):
            res = "M(" + ",".join(_canon(s) for s in node.body) + ")"
        elif isinstance(node, ast.FunctionDef):
            saved = dict(env)
            for idx, arg in enumerate(node.args.args):
                env[arg.arg] = f"a{idx}"
            body_stmts = [
                s for s in node.body
                if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str))
            ]
            body_s = ",".join(_canon(s) for s in body_stmts)
            env.clear()
            env.update(saved)
            res = f"F({len(node.args.args)}:{body_s})"
        elif isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name):
            rhs = _canon(node.value)
            tname = node.targets[0].id
            if tname not in env:
                env[tname] = f"v{len(env)}"
            res = f"Set({env[tname]}={rhs})"
        elif isinstance(node, ast.Return):
            res = "Ret(" + (_canon(node.value) if node.value is not None else "0") + ")"
        elif isinstance(node, ast.If):
            res = f"If({_canon(node.test)}?{','.join(_canon(x) for x in node.body)}:{','.join(_canon(x) for x in node.orelse)})"
        elif isinstance(node, ast.IfExp):
            res = f"IfE({_canon(node.test)}?{_canon(node.body)}:{_canon(node.orelse)})"
        elif isinstance(node, ast.BinOp):
            op_nm = type(node.op).__name__
            l_s, r_s = _canon(node.left), _canon(node.right)
            if isinstance(node.op, (ast.Add, ast.Mult)):
                pair = sorted((l_s, r_s))
                res = f"{op_nm}({pair[0]},{pair[1]})"
            else:
                res = f"{op_nm}({l_s},{r_s})"
        elif isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
            op = node.ops[0]
            l_s, r_s = _canon(node.left), _canon(node.comparators[0])
            if isinstance(op, ast.Gt):
                res = f"Lt({r_s},{l_s})"
            elif isinstance(op, ast.GtE):
                res = f"LtE({r_s},{l_s})"
            else:
                res = f"{type(op).__name__}({l_s},{r_s})"
        elif isinstance(node, ast.Name):
            res = env.get(node.id, f"G({node.id})")
        elif isinstance(node, ast.Constant):
            if isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                v = float(node.value)
                bkt = "0" if v == 0.0 else ("1" if v == 1.0 else ("neg" if v < 0 else ("sm" if v < 0.5 else ("md" if v <= 65.0 else "lg"))))
                res = f"C({bkt})"
            else:
                res = f"C({repr(node.value)})"
        else:
            res = type(node).__name__ + "(" + ",".join(_canon(c) for c in ast.iter_child_nodes(node)) + ")"
        if not isinstance(node, (ast.Module, ast.FunctionDef, ast.Name)):
            feats[f"ast:{res[:88]}"] += 1
        return res

    canon_ast = _canon(tree)
    wf_sig = "|".join(f"{w.use_when}:{'->'.join(skill.nodes[n].role for n in w.path if n in skill.nodes)}" for w in skill.workflows)
    sig_hex = hashlib.sha256(f"{wf_sig}||{canon_ast}".encode("utf-8")).hexdigest()[:16]
    norm = math.sqrt(sum(float(v * v) for v in feats.values()))
    vec = {k: float(v) / norm for k, v in feats.items()} if norm > 1e-12 else {}
    return sig_hex, vec


def build_graph_delta_schoenberg_kernel(
    skills: Sequence[GraphStructuredSkill],
    gamma_graph: float = 2.5,
    gamma_beh: float = 1.8,
) -> List[List[float]]:
    n = len(skills)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            exact = 1.0 if (skills[i].canonical_sig and skills[i].canonical_sig == skills[j].canonical_sig) else 0.0
            keys = set(skills[i].graph_wl2_vec) | set(skills[j].graph_wl2_vec)
            d_g = sum((skills[i].graph_wl2_vec.get(k, 0.0) - skills[j].graph_wl2_vec.get(k, 0.0)) ** 2 for k in keys)
            if skills[i].beh_delta_vec and skills[j].beh_delta_vec and len(skills[i].beh_delta_vec) == len(skills[j].beh_delta_vec):
                d_b = sum((a - b) ** 2 for a, b in zip(skills[i].beh_delta_vec, skills[j].beh_delta_vec))
                k_cont = 0.50 * math.exp(-gamma_graph * d_g) + 0.50 * math.exp(-gamma_beh * d_b)
            else:
                k_cont = math.exp(-gamma_graph * d_g)
            val = 0.45 * exact + 0.55 * k_cont
            K[i][j] = K[j][i] = max(0.0, min(1.0, val))
    return K


def rank_proportional_weights(pop_size: int) -> List[float]:
    raw = [1.0 / float(r + pop_size) for r in range(1, pop_size + 1)]
    tot = sum(raw)
    return [w / tot for w in raw]


def sample_by_weights(items: Sequence[Any], weights: Sequence[float], rng: random.Random) -> Any:
    pick = rng.random() * sum(weights)
    acc = 0.0
    for it, w in zip(items, weights):
        acc += w
        if pick <= acc:
            return it
    return items[-1]


@dataclasses.dataclass(frozen=True)
class CogSynthAxisDiagnosis:
    root_key: str
    arg_name: str
    arg_index: int
    zero_inflation_threshold: float
    span_homogeneous: bool
    monotone_sign: int
    subadditive_safe: bool


@dataclasses.dataclass(frozen=True)
class CogSynthSymmetryDiagnosis:
    permutation_equivariant: bool
    max_asymmetry_gap: float
    subadditive_tariff_safe: bool
    veron_5025_cents: int


def diagnose_freight_specialist_geometry(
    fn: Callable[..., float],
    ref_fn: Callable[..., float],
    root_key: str,
) -> CogSynthAxisDiagnosis:
    sp_a = 117.00 - 52.80
    sp_b = 2.0 * sp_a

    axis_map = {
        "R1_crunch": ("load_ratio", 1, [round(0.50 + 0.01 * i, 2) for i in range(46)]),
        "R2_tail_vol": ("urgency", 2, [round(0.50 + 0.01 * i, 2) for i in range(46)]),
        "R3_veron_lh": ("d_km", 0, [float(120 + 5 * i) for i in range(25)]),
        "R4_backhaul_asym": ("imbalance", 5, [round(0.45 + 0.01 * i, 2) for i in range(46)]),
    }
    arg_name, arg_idx, grid = axis_map[root_key]

    tau_est = grid[-1]
    signs: List[int] = []
    homog_errs: List[float] = []

    for g_val in grid:
        d_v = g_val if arg_idx == 0 else 50.0
        k_v = 4.0 if root_key == "R3_veron_lh" else 1.0
        vol_v = 0.65 if root_key == "R2_tail_vol" else 0.20
        anch_a = (60.0 + 1.20 * max(0.0, d_v - 50.0)) * (0.85 if k_v >= 3.0 else 1.0)
        rf_a, cc_a = anch_a * 0.88, anch_a * 0.88 + sp_a
        rf_b, cc_b = anch_a * 0.88, anch_a * 0.88 + sp_b

        p_a = [d_v, 0.40, 0.30, vol_v, k_v, 0.30, rf_a, cc_a]
        p_b = [d_v, 0.40, 0.30, vol_v, k_v, 0.30, rf_b, cc_b]
        p_a[arg_idx] = g_val
        p_b[arg_idx] = g_val

        delta_a = fn(*p_a) - ref_fn(*p_a)
        delta_b = fn(*p_b) - ref_fn(*p_b)
        if abs(delta_a) > 1e-4:
            tau_est = min(tau_est, g_val)
            signs.append(1 if delta_a > 0 else -1)
            homog_errs.append(abs((delta_b / sp_b) - (delta_a / sp_a)))

    step_sz = grid[1] - grid[0]
    if tau_est > grid[0]:
        lo_g, hi_g = tau_est - step_sz, tau_est
        for _ in range(12):
            mid_g = 0.5 * (lo_g + hi_g)
            d_m = mid_g if arg_idx == 0 else 50.0
            k_m = 4.0 if root_key == "R3_veron_lh" else 1.0
            vol_m = 0.65 if root_key == "R2_tail_vol" else 0.20
            anch_m = (60.0 + 1.20 * max(0.0, d_m - 50.0)) * (0.85 if k_m >= 3.0 else 1.0)
            pm = [d_m, 0.40, 0.30, vol_m, k_m, 0.30, anch_m * 0.88, anch_m * 0.88 + sp_a]
            pm[arg_idx] = mid_g
            if abs(fn(*pm) - ref_fn(*pm)) > 1e-6:
                hi_g = mid_g
            else:
                lo_g = mid_g
        tau_clean = round(0.5 * (lo_g + hi_g), 2)
    else:
        tau_clean = grid[0]
    dom_sign = (1 if sum(signs) >= 0 else -1) if signs else 1
    span_homog = (max(homog_errs) < 1e-3) if homog_errs else True

    subadd_ok = True
    for d1, d2, kv in ((25.125, 25.125, 3.0), (40.0, 45.0, 1.0), (90.0, 110.0, 3.0)):
        for ld, ur, vl, im in ((0.35, 0.25, 0.20, 0.25), (0.85, 0.85, 0.70, 0.80)):
            h1 = (60.0 + 1.20 * max(0.0, d1 - 50.0)) * (0.85 if kv >= 3.0 else 1.0)
            h2 = (60.0 + 1.20 * max(0.0, d2 - 50.0)) * (0.85 if kv >= 3.0 else 1.0)
            h12 = (60.0 + 1.20 * max(0.0, d1 + d2 - 50.0)) * (0.85 if kv >= 3.0 else 1.0)
            q1 = fn(d1, ld, ur, vl, kv, im, h1 * 0.88, h1 * 1.95)
            q2 = fn(d2, ld, ur, vl, kv, im, h2 * 0.88, h2 * 1.95)
            q12 = fn(d1 + d2, ld, ur, vl, kv, im, h12 * 0.88, h12 * 1.95)
            if q12 > q1 + q2 + 1e-5:
                subadd_ok = False

    return CogSynthAxisDiagnosis(
        root_key=root_key,
        arg_name=arg_name,
        arg_index=arg_idx,
        zero_inflation_threshold=tau_clean,
        span_homogeneous=span_homog,
        monotone_sign=dom_sign,
        subadditive_safe=subadd_ok,
    )


def diagnose_obpp_symmetry(pack_fn: Callable[[float, float, float, int, int, int], float]) -> Tuple[bool, float]:
    perms = list(itertools.permutations((0, 1, 2)))
    max_asym = 0.0
    for sz, rem, cap in ((32.0, 80.0, 100.0), (170.0, 340.0, 500.0)):
        for frag in (0, 1):
            for c_item in (0, 1, 2):
                for c_bin in (0, 1, 2):
                    base_sc = pack_fn(sz, rem, cap, c_item, c_bin, frag)
                    for perm in perms:
                        perm_sc = pack_fn(sz, rem, cap, perm[c_item], perm[c_bin], frag)
                        max_asym = max(max_asym, abs(base_sc - perm_sc))
    return max_asym < 1e-9, round(max_asym, 6)


def verify_veron_5025_decimal_and_bft_quorum() -> Tuple[int, bool]:
    b_usd = Decimal("50.00")
    d_inc = Decimal("50.00")
    r_usd = Decimal("1.20")
    d_km = Decimal("50.25")
    ham_baz = b_usd + r_usd * max(Decimal("0.00"), d_km - d_inc)
    discounted = (ham_baz * Decimal("0.85")).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
    cents = int((discounted * Decimal("100")).to_integral_exact(rounding=ROUND_HALF_UP))
    n_val = 4
    f_tol = (n_val - 1) // 3
    q_quorum = max(3, n_val - f_tol)
    bft_ok = (cents == 4276) and (2 * q_quorum - n_val >= f_tol + 1)
    return cents, bft_ok


FREIGHT_ROOTS: Tuple[str, ...] = ("R1_crunch", "R2_tail_vol", "R3_veron_lh", "R4_backhaul_asym")

FREIGHT_OOD12_SPECS: Dict[str, Tuple[str, ...]] = {
    "OOD01_base_knife5025": (),
    "OOD02_crunch_tail": ("R1_crunch", "R2_tail_vol"),
    "OOD03_crunch_veron": ("R1_crunch", "R3_veron_lh"),
    "OOD04_crunch_backhaul": ("R1_crunch", "R4_backhaul_asym"),
    "OOD05_tail_veron": ("R2_tail_vol", "R3_veron_lh"),
    "OOD06_tail_backhaul": ("R2_tail_vol", "R4_backhaul_asym"),
    "OOD07_veron_backhaul": ("R3_veron_lh", "R4_backhaul_asym"),
    "OOD08_crunch_tail_veron": ("R1_crunch", "R2_tail_vol", "R3_veron_lh"),
    "OOD09_crunch_tail_backhaul": ("R1_crunch", "R2_tail_vol", "R4_backhaul_asym"),
    "OOD10_crunch_veron_backhaul": ("R1_crunch", "R3_veron_lh", "R4_backhaul_asym"),
    "OOD11_tail_veron_backhaul": ("R2_tail_vol", "R3_veron_lh", "R4_backhaul_asym"),
    "OOD12_quad_stress_corridor": ("R1_crunch", "R2_tail_vol", "R3_veron_lh", "R4_backhaul_asym"),
}


def generate_freight_episodes_v22(
    variant_name: str,
    active_constraints: Tuple[str, ...],
    n: int = 40,
    seed: int = 2026,
) -> List[Dict[str, float]]:
    salt = int.from_bytes(hashlib.blake2b(variant_name.encode("utf-8"), digest_size=4).digest(), "little")
    rng = random.Random(seed ^ salt)
    rows: List[Dict[str, float]] = []
    has_c1 = "R1_crunch" in active_constraints
    has_c2 = "R2_tail_vol" in active_constraints
    has_c3 = "R3_veron_lh" in active_constraints
    has_c4 = "R4_backhaul_asym" in active_constraints

    for idx in range(n):
        if variant_name == "OOD01_base_knife5025" and idx == 0:
            d_km, k_cas = 50.25, 3
        elif has_c3:
            d_km = round(rng.uniform(165.0, 760.0), 2)
            k_cas = int(rng.choice((3, 4, 5, 6)))
        elif variant_name == "OOD01_base_knife5025":
            d_km = round(rng.uniform(47.5, 54.5), 2)
            k_cas = int(rng.choice((1, 2, 3)))
        else:
            d_km = round(rng.uniform(32.0, 142.0), 2)
            k_cas = int(rng.choice((1, 2)))

        load = round(rng.uniform(0.74, 0.99) if has_c1 else rng.uniform(0.22, 0.66), 4)
        urg = round(rng.uniform(0.72, 0.99) if has_c2 else rng.uniform(0.10, 0.62), 4)
        vol = round(rng.uniform(0.45, 0.95) if has_c2 else rng.uniform(0.08, 0.38), 4)
        imb = round(rng.uniform(0.64, 0.98) if has_c4 else rng.uniform(0.05, 0.54), 4)

        anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cas >= 3 else 1.0)
        rf, cc = anch * 0.88, anch * 1.95
        span = cc - rf
        base_adj = 0.16 * span * (0.50 * load + 0.30 * vol + 0.20 * imb)
        c1_adj = (0.28 * span * ((max(0.0, load - 0.70) / 0.30) ** 1.4)) if load > 0.70 else 0.0
        c2_adj = (0.27 * span * ((max(0.0, urg - 0.68) / 0.32) * math.sqrt(vol))) if urg > 0.68 else 0.0
        c3_adj = (-0.085 * span * min(1.0, (k_cas - 2.0) / 4.0) * min(1.0, (d_km - 140.0) / 80.0)) if (k_cas >= 3 and d_km >= 150.0) else 0.0
        c4_adj = (0.24 * span * math.log(1.0 + 1.8 * max(0.0, imb - 0.60))) if imb > 0.60 else 0.0

        eq = min(cc, max(rf, anch + base_adj + c1_adj + c2_adj + c3_adj + c4_adj))
        rows.append({
            "d": d_km, "l": load, "u": urg, "v": vol,
            "k": float(k_cas), "imb": imb, "anch": anch, "rf": rf, "cc": cc, "eq": eq,
        })
    return rows


def build_specialist_graph_skill(root_key: str, variant_idx: int = 0) -> GraphStructuredSkill:
    global_rules = (
        "Enforce BLG-BF595DAC continuous hinge anchor B=60.00 USD >= r*D (1.20*50.0) for zero split-leg arbitrage.",
        "Preserve Veron k >= 3 consolidation factor 0.85 and strict [reserve_floor, ceiling_cap] USD bounds.",
    )
    sig = "def freight_quote(d_km, load_ratio, urgency, volatility, k_cassettes, imbalance, reserve_floor, ceiling_cap):\n"
    if root_key == "REF_BASE":
        code = (
            sig
            + "    anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)\n"
            + "    span = ceiling_cap - reserve_floor\n"
            + "    base = 0.16 * span * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)\n"
            + "    return max(reserve_floor, min(ceiling_cap, anch + base))\n"
        )
        nodes = {
            "ParseCorridor": SkillNode("ParseCorridor", "parse", "Extract corridor distance and cassette count.", "anch"),
            "ComputeBaseLinear": SkillNode("ComputeBaseLinear", "compute", "Evaluate linear utilization baseline.", "base"),
            "ClampVerifyUSD": SkillNode("ClampVerifyUSD", "clamp_verify", "Clamp output to [reserve_floor, ceiling_cap] USD.", "clamp"),
        }
        wfs = (SkillWorkflow("SteadyCorridorFlow", "load_ratio <= 0.70 and urgency <= 0.68", ("ParseCorridor", "ComputeBaseLinear", "ClampVerifyUSD")),)
    elif root_key == "R1_crunch":
        gain = round(0.266 + 0.007 * variant_idx, 4)
        exp_p = round(1.34 + 0.03 * (variant_idx % 3), 2)
        code = (
            sig
            + "    anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)\n"
            + "    span = ceiling_cap - reserve_floor\n"
            + "    base = 0.16 * span * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)\n"
            + f"    crunch = ({gain} * span * (((load_ratio - 0.70) / 0.30) ** {exp_p})) if load_ratio > 0.70 else 0.0\n"
            + "    return max(reserve_floor, min(ceiling_cap, anch + base + crunch))\n"
        )
        nodes = {
            "ParseCapacity": SkillNode("ParseCapacity", "parse", "Inspect fleet load_ratio against 0.70 threshold.", "load_ratio"),
            "DiagnoseCrunch": SkillNode("DiagnoseCrunch", "diagnose", "Detect nonlinear utilization crunch regime.", "load_ratio > 0.70"),
            "ComputePowerSurge": SkillNode("ComputePowerSurge", "compute", "Apply convex 1.4-power crunch surcharge.", "crunch"),
            "ClampVerifyUSD": SkillNode("ClampVerifyUSD", "clamp_verify", "Verify USD corridor bounds.", "clamp"),
        }
        wfs = (
            SkillWorkflow("CrunchSurgePath", "load_ratio > 0.70", ("ParseCapacity", "DiagnoseCrunch", "ComputePowerSurge", "ClampVerifyUSD")),
            SkillWorkflow("NominalLoadPath", "load_ratio <= 0.70", ("ParseCapacity", "ClampVerifyUSD")),
        )
    elif root_key == "R2_tail_vol":
        gain = round(0.258 + 0.008 * variant_idx, 4)
        code = (
            sig
            + "    anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)\n"
            + "    span = ceiling_cap - reserve_floor\n"
            + "    base = 0.16 * span * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)\n"
            + f"    tail = ({gain} * span * ((urgency - 0.68) / 0.32) * math.sqrt(volatility)) if urgency > 0.68 else 0.0\n"
            + "    return min(ceiling_cap, max(reserve_floor, anch + base + tail))\n"
        )
        nodes = {
            "ParseUrgencyVol": SkillNode("ParseUrgencyVol", "parse", "Extract urgency and spot volatility.", "urgency,volatility"),
            "DiagnoseTailShock": SkillNode("DiagnoseTailShock", "diagnose", "Check urgency > 0.68 coupled with volatility.", "urgency > 0.68"),
            "ComputeSqrtBuffer": SkillNode("ComputeSqrtBuffer", "compute", "Compute square-root volatility risk buffer.", "tail"),
            "ClampVerifyUSD": SkillNode("ClampVerifyUSD", "clamp_verify", "Enforce corridor USD reserve/ceiling.", "clamp"),
        }
        wfs = (SkillWorkflow("TailShockWorkflow", "urgency > 0.68", ("ParseUrgencyVol", "DiagnoseTailShock", "ComputeSqrtBuffer", "ClampVerifyUSD")),)
    elif root_key == "R3_veron_lh":
        disc = round(0.081 + 0.002 * variant_idx, 4)
        code = (
            sig
            + "    anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)\n"
            + "    span = ceiling_cap - reserve_floor\n"
            + "    base = 0.16 * span * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)\n"
            + "    if k_cassettes >= 3.0 and d_km >= 150.0:\n"
            + f"        v_disc = -{disc} * span * min(1.0, (k_cassettes - 2.0) / 4.0) * min(1.0, (d_km - 140.0) / 80.0)\n"
            + "    else:\n"
            + "        v_disc = 0.0\n"
            + "    return max(reserve_floor, min(ceiling_cap, anch + base + v_disc))\n"
        )
        nodes = {
            "ParseVeronQuorum": SkillNode("ParseVeronQuorum", "parse", "Read k_cassettes and long-haul d_km.", "k_cassettes,d_km"),
            "DiagnoseConsolidation": SkillNode("DiagnoseConsolidation", "diagnose", "Verify k >= 3 and d_km >= 150 km.", "k>=3"),
            "ComputeMonotoneRebate": SkillNode("ComputeMonotoneRebate", "compute", "Apply non-positive monotone consolidation rebate.", "v_disc"),
            "ClampVerifyUSD": SkillNode("ClampVerifyUSD", "clamp_verify", "Preserve subadditivity and USD bounds.", "clamp"),
        }
        wfs = (
            SkillWorkflow("VeronLongHaulRebate", "k_cassettes >= 3 and d_km >= 150", ("ParseVeronQuorum", "DiagnoseConsolidation", "ComputeMonotoneRebate", "ClampVerifyUSD")),
            SkillWorkflow("ShortHaulStandard", "k_cassettes < 3 or d_km < 150", ("ParseVeronQuorum", "ClampVerifyUSD")),
        )
    else:
        gain = round(0.228 + 0.007 * variant_idx, 4)
        code = (
            sig
            + "    anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)\n"
            + "    span = ceiling_cap - reserve_floor\n"
            + "    base = 0.16 * span * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)\n"
            + f"    asym = ({gain} * span * math.log(1.0 + 1.8 * max(0.0, imbalance - 0.60))) if imbalance > 0.60 else 0.0\n"
            + "    return max(reserve_floor, min(ceiling_cap, anch + base + asym))\n"
        )
        nodes = {
            "ParseBackhaulImb": SkillNode("ParseBackhaulImb", "parse", "Inspect lane directional imbalance.", "imbalance"),
            "DiagnoseDeadheadRisk": SkillNode("DiagnoseDeadheadRisk", "diagnose", "Check imbalance > 0.60 empty-return regime.", "imbalance > 0.60"),
            "ComputeLogDeadhead": SkillNode("ComputeLogDeadhead", "compute", "Add concave logarithmic deadhead buffer.", "asym"),
            "ClampVerifyUSD": SkillNode("ClampVerifyUSD", "clamp_verify", "Clamp quote within corridor USD band.", "clamp"),
        }
        wfs = (SkillWorkflow("BackhaulAsymmetryGuard", "imbalance > 0.60", ("ParseBackhaulImb", "DiagnoseDeadheadRisk", "ComputeLogDeadhead", "ClampVerifyUSD")),)

    sk = GraphStructuredSkill(
        skill_id=f"skill_{root_key}_{variant_idx}",
        global_guidance=global_rules,
        nodes=nodes,
        workflows=wfs,
        code_str=code,
    )
    sig_h, vec = extract_graph_ast_wl2_profile(sk)
    sk.canonical_sig = sig_h
    sk.graph_wl2_vec = vec
    return sk


def apply_graphskillevo_operator(
    op_name: str,
    parent_a: GraphStructuredSkill,
    parent_b: Optional[GraphStructuredSkill],
    gen_id: int,
) -> GraphStructuredSkill:
    if op_name == "global_mutation":
        refl_rule = f"Reflection-gen{gen_id}: enforce non-positive consolidation delta at d_km >= 150 km."
        new_guidance = tuple(dict.fromkeys(list(parent_a.global_guidance) + [refl_rule]))
        child = dataclasses.replace(
            parent_a,
            skill_id=f"{parent_a.skill_id}_gmut{gen_id}",
            global_guidance=new_guidance,
            origin_op="global_mutation",
        )
    elif op_name == "graph_mutation":
        new_nodes = dict(parent_a.nodes)
        guard_id = "VerifySubadditiveMargin"
        new_nodes[guard_id] = SkillNode(
            guard_id, "clamp_verify", "Verify split-leg subadditivity before final USD return.", "subadd_check"
        )
        new_wfs = tuple(
            SkillWorkflow(wf.workflow_id, wf.use_when, wf.path[:-1] + (guard_id, wf.path[-1]))
            if guard_id not in wf.path else wf
            for wf in parent_a.workflows
        )
        child = dataclasses.replace(
            parent_a,
            skill_id=f"{parent_a.skill_id}_smut{gen_id}",
            nodes=new_nodes,
            workflows=new_wfs,
            origin_op="graph_mutation",
        )
    elif op_name == "global_crossover":
        assert parent_b is not None
        merged_guidance = tuple(dict.fromkeys(list(parent_a.global_guidance) + list(parent_b.global_guidance)))
        child = dataclasses.replace(
            parent_a,
            skill_id=f"{parent_a.skill_id}_gxov{gen_id}",
            global_guidance=merged_guidance,
            origin_op="global_crossover",
        )
    elif op_name == "graph_crossover":
        assert parent_b is not None
        merged_nodes = dict(parent_a.nodes)
        for k, v in parent_b.nodes.items():
            if k not in merged_nodes:
                merged_nodes[k] = v
        seen_wf = {w.workflow_id for w in parent_a.workflows}
        merged_wfs = list(parent_a.workflows)
        for w in parent_b.workflows:
            if w.workflow_id not in seen_wf:
                merged_wfs.append(w)
        ta = ast.parse(parent_a.code_str)
        tb = ast.parse(parent_b.code_str)
        helpers: List[ast.stmt] = []
        seen_h: Set[str] = set()
        for tr in (ta, tb):
            for n in tr.body:
                if isinstance(n, ast.FunctionDef) and n.name != "freight_quote" and n.name not in seen_h:
                    seen_h.add(n.name)
                    helpers.append(copy.deepcopy(n))
        fa = copy.deepcopy(next(n for n in ta.body if isinstance(n, ast.FunctionDef) and n.name == "freight_quote"))
        fb = copy.deepcopy(next(n for n in tb.body if isinstance(n, ast.FunctionDef) and n.name == "freight_quote"))
        fa.name = f"_pa_{gen_id}"
        fb.name = f"_pb_{gen_id}"
        args_csv = "d_km, load_ratio, urgency, volatility, k_cassettes, imbalance, reserve_floor, ceiling_cap"
        wrap_src = (
            f"def freight_quote({args_csv}):\n"
            f"    _va = _pa_{gen_id}({args_csv})\n"
            f"    _vb = _pb_{gen_id}({args_csv})\n"
            "    _anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)\n"
            "    _sp = ceiling_cap - reserve_floor\n"
            "    _ref = _anch + 0.16 * _sp * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)\n"
            "    _raw = _ref + (_va - _ref) + (_vb - _ref)\n"
            "    return max(reserve_floor, min(ceiling_cap, _raw))\n"
        )
        mod = ast.Module(body=helpers + [fa, fb] + ast.parse(wrap_src).body, type_ignores=[])
        ast.fix_missing_locations(mod)
        code_x = ast.unparse(mod)
        child = GraphStructuredSkill(
            skill_id=f"xov_{gen_id}",
            global_guidance=parent_a.global_guidance,
            nodes=merged_nodes,
            workflows=tuple(merged_wfs),
            code_str=code_x,
            origin_op="graph_crossover",
        )
    else:
        raise ValueError(f"Unknown operator: {op_name}")

    sig_h, vec = extract_graph_ast_wl2_profile(child)
    child.canonical_sig = sig_h
    child.graph_wl2_vec = vec
    return child


def synthesize_cogsynth_graph_dispatcher(
    portfolio: Sequence[GraphStructuredSkill],
    ref_skill: GraphStructuredSkill,
    root_keys: Sequence[str] = FREIGHT_ROOTS,
) -> Tuple[GraphStructuredSkill, Dict[str, CogSynthAxisDiagnosis]]:
    ref_fn = compile_pure_ast_callable(ref_skill.code_str, "freight_quote")
    best_by_root: Dict[str, Tuple[int, GraphStructuredSkill, CogSynthAxisDiagnosis]] = {}

    for r_key in root_keys:
        best_idx = max(range(len(portfolio)), key=lambda i: portfolio[i].root_scores.get(r_key, 0.0))
        sp_skill = portfolio[best_idx]
        sp_fn = compile_pure_ast_callable(sp_skill.code_str, "freight_quote")
        diag = diagnose_freight_specialist_geometry(sp_fn, ref_fn, r_key)
        best_by_root[r_key] = (best_idx, sp_skill, diag)

    helper_defs: List[ast.stmt] = []
    idx_to_name: Dict[int, str] = {}
    for _, (idx, sk, _) in best_by_root.items():
        if idx in idx_to_name:
            continue
        tr = ast.parse(sk.code_str)
        seen_sub = {h.name for h in helper_defs if isinstance(h, ast.FunctionDef)}
        for stmt in tr.body:
            if isinstance(stmt, ast.FunctionDef) and stmt.name != "freight_quote" and stmt.name not in seen_sub:
                seen_sub.add(stmt.name)
                helper_defs.append(copy.deepcopy(stmt))
        for stmt in tr.body:
            if isinstance(stmt, ast.FunctionDef) and stmt.name == "freight_quote":
                m_name = f"_skill_specialist_{idx}"
                stmt_copy = copy.deepcopy(stmt)
                stmt_copy.name = m_name
                helper_defs.append(stmt_copy)
                idx_to_name[idx] = m_name

    d1 = best_by_root["R1_crunch"][2]
    d2 = best_by_root["R2_tail_vol"][2]
    d3 = best_by_root["R3_veron_lh"][2]
    d4 = best_by_root["R4_backhaul_asym"][2]
    fn1 = idx_to_name[best_by_root["R1_crunch"][0]]
    fn2 = idx_to_name[best_by_root["R2_tail_vol"][0]]
    fn3 = idx_to_name[best_by_root["R3_veron_lh"][0]]
    fn4 = idx_to_name[best_by_root["R4_backhaul_asym"][0]]

    t1, t2, t3, t4 = d1.zero_inflation_threshold, d2.zero_inflation_threshold, d3.zero_inflation_threshold, d4.zero_inflation_threshold

    body_lines = [
        "def freight_quote(d_km, load_ratio, urgency, volatility, k_cassettes, imbalance, reserve_floor, ceiling_cap):",
        "    _anch = (60.0 + 1.20 * max(0.0, d_km - 50.0)) * (0.85 if k_cassettes >= 3.0 else 1.0)",
        "    _span = ceiling_cap - reserve_floor",
        "    _base = _anch + 0.16 * _span * (0.50 * load_ratio + 0.30 * volatility + 0.20 * imbalance)",
        "    _sp50 = 64.20",
        f"    _m1 = (({fn1}(50.0, load_ratio, 0.30, 0.20, 1.0, 0.30, 52.80, 117.00) - (60.0 + 0.16 * _sp50 * (0.50 * load_ratio + 0.12))) / _sp50 * _span) if load_ratio > {t1} else 0.0",
        f"    _m2 = (({fn2}(50.0, 0.40, urgency, volatility, 1.0, 0.30, 52.80, 117.00) - (60.0 + 0.16 * _sp50 * (0.26 + 0.30 * volatility))) / _sp50 * _span) if urgency > {t2} else 0.0",
        "    _ref3 = _anch + 0.16 * _span * (0.26 + 0.30 * volatility)",
        f"    _m3 = min(0.0, {fn3}(d_km, 0.40, 0.30, volatility, k_cassettes, 0.30, reserve_floor, ceiling_cap) - _ref3) if (k_cassettes >= 3.0 and d_km >= {t3}) else 0.0",
        f"    _m4 = (({fn4}(50.0, 0.40, 0.30, 0.20, 1.0, imbalance, 52.80, 117.00) - (60.0 + 0.16 * _sp50 * (0.26 + 0.20 * imbalance))) / _sp50 * _span) if imbalance > {t4} else 0.0",
        "    _raw = _base + _m1 + _m2 + _m3 + _m4",
        "    return max(reserve_floor, min(ceiling_cap, _raw))",
    ]
    mod = ast.Module(body=helper_defs + ast.parse("\n".join(body_lines) + "\n").body, type_ignores=[])
    ast.fix_missing_locations(mod)
    compiled_code = ast.unparse(mod)
    assert_kural3_clean(compiled_code)

    merged_nodes: Dict[str, SkillNode] = {
        "ParseCorridorState": SkillNode("ParseCorridorState", "parse", "Extract corridor distance, load, urgency, volatility, cassettes, and imbalance.", "parse"),
        "DiagnoseZeroInflationGates": SkillNode("DiagnoseZeroInflationGates", "diagnose", f"CogSynth thresholds: load>{t1}, urgency>{t2}, d_km>={t3}, imbalance>{t4}.", "gates"),
        "ProjectSpanEquivariantDeltas": SkillNode("ProjectSpanEquivariantDeltas", "compute", "Evaluate counterfactual orthogonal marginal deltas scaled by corridor span.", "deltas"),
        "EnforceSubadditiveClampUSD": SkillNode("EnforceSubadditiveClampUSD", "clamp_verify", "Enforce non-positive long-haul rebate and [reserve_floor, ceiling_cap] USD.", "clamp"),
    }
    merged_wfs = (
        SkillWorkflow(
            "ZeroShotCompositeDispatch",
            "Any unseen combination of {R1_crunch, R2_tail_vol, R3_veron_lh, R4_backhaul_asym}",
            ("ParseCorridorState", "DiagnoseZeroInflationGates", "ProjectSpanEquivariantDeltas", "EnforceSubadditiveClampUSD"),
        ),
    )
    disp_skill = GraphStructuredSkill(
        skill_id="cogsynth_graphskillevo_zeroshot_v22",
        global_guidance=(
            "CogSynth Phase-I diagnosed zero-inflation thresholds and 1-homogeneous span scaling.",
            "BLG-BF595DAC continuous tariff B >= r*D and Veron k >= 3 subadditive consolidation enforced.",
        ),
        nodes=merged_nodes,
        workflows=merged_wfs,
        code_str=compiled_code,
        origin_op="cogsynth_graph_synthesis",
    )
    sig_h, vec = extract_graph_ast_wl2_profile(disp_skill)
    disp_skill.canonical_sig = sig_h
    disp_skill.graph_wl2_vec = vec
    diags = {rk: best_by_root[rk][2] for rk in root_keys}
    return disp_skill, diags


def evaluate_skill_on_freight_datasets(
    skill: GraphStructuredSkill,
    datasets: Mapping[str, List[Dict[str, float]]],
) -> Tuple[Dict[str, float], List[float], bool]:
    fn = compile_pure_ast_callable(skill.code_str, "freight_quote")
    scores: Dict[str, float] = {}
    delta_trace: List[float] = []
    bounds_and_arb_ok = True

    for d1, d2, kv in ((26.0, 26.0, 1.0), (25.125, 25.125, 3.0), (40.0, 45.0, 1.0), (90.0, 110.0, 3.0)):
        h1 = (60.0 + 1.20 * max(0.0, d1 - 50.0)) * (0.85 if kv >= 3.0 else 1.0)
        h2 = (60.0 + 1.20 * max(0.0, d2 - 50.0)) * (0.85 if kv >= 3.0 else 1.0)
        h12 = (60.0 + 1.20 * max(0.0, d1 + d2 - 50.0)) * (0.85 if kv >= 3.0 else 1.0)
        for ld, ur, vl, im in ((0.35, 0.25, 0.20, 0.25), (0.85, 0.85, 0.70, 0.80)):
            q1 = fn(d1, ld, ur, vl, kv, im, h1 * 0.88, h1 * 1.95)
            q2 = fn(d2, ld, ur, vl, kv, im, h2 * 0.88, h2 * 1.95)
            q12 = fn(d1 + d2, ld, ur, vl, kv, im, h12 * 0.88, h12 * 1.95)
            if q12 > q1 + q2 + 1e-5:
                bounds_and_arb_ok = False

    for k_name, eps in datasets.items():
        errs: List[float] = []
        for idx, ep in enumerate(eps):
            val = fn(ep["d"], ep["l"], ep["u"], ep["v"], ep["k"], ep["imb"], ep["rf"], ep["cc"])
            if not math.isfinite(val) or val < ep["rf"] - 1e-5 or val > ep["cc"] + 1e-5:
                bounds_and_arb_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            ref_v = ep["anch"] + 0.16 * span * (0.50 * ep["l"] + 0.30 * ep["v"] + 0.20 * ep["imb"])
            errs.append(abs(val - ep["eq"]) / span)
            if idx < 6:
                delta_trace.append((val - ref_v) / span)
        sc = max(0.0, 1.0 - 2.5 * (sum(errs) / float(len(errs))))
        if not bounds_and_arb_ok:
            sc *= 0.25
        scores[k_name] = sc

    b_norm = math.sqrt(sum(x * x for x in delta_trace))
    beh_vec = [x / b_norm for x in delta_trace] if b_norm > 1e-9 else [0.0] * len(delta_trace)
    return scores, beh_vec, bounds_and_arb_ok


def select_vendi_complementary_skill_population(
    pool: Sequence[GraphStructuredSkill],
    root_keys: Sequence[str],
    k: int = 4,
    vendi_weight: float = 0.10,
) -> List[GraphStructuredSkill]:
    valid_pool = [s for s in pool if validate_graph_skill_structure(s)[0]]
    if len(valid_pool) <= k:
        return list(valid_pool)

    combos: List[Tuple[str, ...]] = []
    for r_len in range(1, len(root_keys) + 1):
        combos.extend(itertools.combinations(root_keys, r_len))

    def _combo_val(sk: GraphStructuredSkill, cr: Tuple[str, ...]) -> float:
        vals = [sk.root_scores.get(r, 0.0) for r in cr]
        return 0.55 * min(vals) + 0.45 * statistics.mean(vals)

    ranked = sorted(valid_pool, key=lambda s: (max(s.root_scores.values(), default=0.0), s.val_score), reverse=True)
    selected: List[GraphStructuredSkill] = [ranked[0]]
    env = {cr: _combo_val(ranked[0], cr) for cr in combos}
    rem = [x for x in ranked[1:] if x.canonical_sig != ranked[0].canonical_sig]

    while len(selected) < k and rem:
        cur_spec = compute_vendi_spectrum(build_graph_delta_schoenberg_kernel(selected))
        cur_dual = min(cur_spec["vs_0_5"], cur_spec["vs_2"])
        best_s = rem[0]
        best_obj = -1e18
        for cand in rem:
            marg_cov = sum(max(0.0, _combo_val(cand, cr) - env[cr]) for cr in combos) / float(len(combos))
            cand_spec = compute_vendi_spectrum(build_graph_delta_schoenberg_kernel(selected + [cand]))
            cand_dual = min(cand_spec["vs_0_5"], cand_spec["vs_2"])
            vs_gain = max(0.0, cand_dual - cur_dual)
            obj = marg_cov + vendi_weight * vs_gain + 0.04 * cand.val_score
            if obj > best_obj:
                best_obj = obj
                best_s = cand
        selected.append(best_s)
        for cr in combos:
            env[cr] = max(env[cr], _combo_val(best_s, cr))
        rem = [x for x in rem if x.canonical_sig != best_s.canonical_sig]
    return selected
