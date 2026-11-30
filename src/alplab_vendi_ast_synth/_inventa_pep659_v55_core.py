#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Core AST, Interval, Vendi PSD, SARIF v2.1.0, CloudRun HTTP v1.1 & Unified 78-Op Loader (v5.5.0)."""
from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
import hashlib
from http.server import BaseHTTPRequestHandler
import json
import math
import pathlib
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

if "__file__" in globals():
    _HERE = pathlib.Path(__file__).resolve()
    for _cand_parent in (_HERE.parent, _HERE.parents[1]):
        if _cand_parent.exists() and str(_cand_parent) not in sys.path:
            sys.path.insert(0, str(_cand_parent))

try:
    from alplab_vendi_ast_synth._inventa_pep659_v55_gate import (
        GATE_SOURCE_V55,
        assert_kural3_zero_chr36_v55,
        konu4_inventa_jevrsi_v55_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v55,
    )
except ImportError:
    from _inventa_pep659_v55_gate import (  # type: ignore[no-redef]
        GATE_SOURCE_V55,
        assert_kural3_zero_chr36_v55,
        konu4_inventa_jevrsi_v55_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v55,
    )

MODULE_VERSION_V55 = "5.5.0"
WILSON_Z_95: float = 1.959963984540054
CLOUDRUN_MAX_BODY_BYTES: int = 1_048_576
SERVER_MIN_WILSON_LCB_FLOOR_BPS: int = 7000
SERVER_MIN_DUAL_VENDI_FLOOR: float = 3.0
HARNESS_COMPARTMENTS = (
    "M1_ContextState",
    "M2_AgentControl",
    "M3_ActionInterfaces",
    "M4_VerificationRecovery",
)
ALLOWED_CALL_NAMES: Set[str] = {"max", "min", "abs"}
AUTOQS_GROUPS: Tuple[int, ...] = (-1, 16, 32, 64, 128)


def _strict_exact_int(val: Any) -> Optional[int]:
    return val if (type(val) is int) else None


def _strict_nonneg_int(val: Any) -> Optional[int]:
    return val if (type(val) is int and val >= 0) else None


def _strict_bool(val: Any) -> Optional[bool]:
    return val if (type(val) is bool) else None


def _strict_finite_float(val: Any) -> Optional[float]:
    if type(val) in (int, float):
        fval = float(val)
        if math.isfinite(fval):
            return fval
    return None


def jcs_canonical_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False, allow_nan=False)
    assert_kural3_zero_chr36_v55(txt)
    return txt.encode("utf-8")


def jcs_sha256_hex(obj: Any) -> str:
    return hashlib.sha256(jcs_canonical_bytes(obj)).hexdigest()


def full_cyclic_signed_jacobi_eigs_v55(
    mat: Sequence[Sequence[float]],
    max_sweeps: int = 25,
    tol: float = 1e-14,
) -> Tuple[List[float], float]:
    n = len(mat)
    if n == 0:
        return [], 0.0
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    max_off = 0.0
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            ap = a[p]
            for q in range(p + 1, n):
                apq = ap[q]
                abs_apq = abs(apq)
                if abs_apq > max_off:
                    max_off = abs_apq
                if abs_apq <= tol:
                    continue
                aq = a[q]
                diff = aq[q] - ap[p]
                if abs(diff) <= 1e-15 * abs_apq:
                    t = 1.0 if apq >= 0.0 else -1.0
                else:
                    phi = diff / (2.0 * apq)
                    t = (1.0 if phi >= 0.0 else -1.0) / (abs(phi) + math.sqrt(phi * phi + 1.0))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                tau = s / (1.0 + c)
                ap[q] = 0.0
                aq[p] = 0.0
                ap[p] -= t * apq
                aq[q] += t * apq
                for k in range(p):
                    akp, akq = a[k][p], a[k][q]
                    a[k][p] = ap[k] = akp - s * (akq + tau * akp)
                    a[k][q] = aq[k] = akq + s * (akp - tau * akq)
                for k in range(p + 1, q):
                    apk, akq = ap[k], a[k][q]
                    ap[k] = a[k][p] = apk - s * (akq + tau * apk)
                    a[k][q] = aq[k] = akq + s * (apk - tau * akq)
                for k in range(q + 1, n):
                    apk, aqk = ap[k], aq[k]
                    ap[k] = a[k][p] = apk - s * (aqk + tau * apk)
                    aq[k] = a[k][q] = aqk + s * (apk - tau * aqk)
        if max_off <= tol:
            break
    recompute_off = max((abs(a[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    return sorted([a[i][i] for i in range(n)], reverse=True), recompute_off


def _incomplete_35pivot_jacobi_v54(mat: Sequence[Sequence[float]], max_pivots: int = 35) -> Tuple[List[float], float]:
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_pivots):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_val:
                    max_val = abs(a[i][j])
                    p, q = i, j
        if max_val < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        phi = diff / (2.0 * a[p][q]) if abs(a[p][q]) > 1e-30 else 0.0
        t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0) if abs(a[p][q]) > 1e-30 else 0.0
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        apq = a[p][q]
        a[p][q] = a[q][p] = 0.0
        a[p][p] -= t * apq
        a[q][q] += t * apq
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = akp - s * (akq + tau * akp)
                a[k][q] = a[q][k] = akq + s * (akp - tau * akq)
    rem_off = max((abs(a[i][j]) for i in range(n) for j in range(i + 1, n)), default=0.0)
    return sorted([a[i][i] for i in range(n)], reverse=True), rem_off


def vendi_spectrum_psd_strict_v55(psd_matrix: Sequence[Sequence[float]], psd_tol: float = -1e-9) -> Dict[str, Any]:
    n = len(psd_matrix)
    if n == 0:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": 0.0, "psd_valid": True}
    tr = sum(float(psd_matrix[i][i]) for i in range(n))
    if tr <= 1e-15:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": 0.0, "psd_valid": False}
    rho = [[float(psd_matrix[i][j]) / tr for j in range(n)] for i in range(n)]
    signed_eigs, max_off = full_cyclic_signed_jacobi_eigs_v55(rho)
    min_eig = min(signed_eigs)
    if min_eig < psd_tol or max_off > 1e-9:
        return {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": round(min_eig * tr, 9), "psd_valid": False}
    pos = [ev for ev in signed_eigs if ev > 1e-14]
    s_ev = sum(pos)
    probs = [ev / s_ev for ev in pos]
    return {
        "vs_0_5": round((sum(math.sqrt(p) for p in probs)) ** 2, 6),
        "vs_1": round(math.exp(-sum(p * math.log(p) for p in probs)), 6),
        "vs_2": round(1.0 / sum(p * p for p in probs), 6),
        "vs_inf": round(1.0 / max(probs), 6),
        "min_eig": round(min_eig * tr, 9),
        "psd_valid": True,
    }


def _collect_comm_terms(node: ast.AST, op_cls: type) -> List[ast.AST]:
    if isinstance(node, ast.BinOp) and isinstance(node.op, op_cls):
        return _collect_comm_terms(node.left, op_cls) + _collect_comm_terms(node.right, op_cls)
    return [node]


def _bind_target_names_v2(target: ast.AST, env: Dict[str, str]) -> str:
    if isinstance(target, ast.Name):
        if target.id not in env:
            env[target.id] = f"loc{len(env)}"
        return env[target.id]
    if isinstance(target, (ast.Tuple, ast.List)):
        return "Tup(" + ",".join(_bind_target_names_v2(elt, env) for elt in target.elts) + ")"
    if isinstance(target, ast.Starred):
        return "Star(" + _bind_target_names_v2(target.value, env) + ")"
    return type(target).__name__


def safe_debruijn_wl2_profile_v2(code_str: str) -> Tuple[Optional[str], Counter[str], int]:
    if not isinstance(code_str, str) or not code_str.strip() or any(ord(c) == 36 for c in code_str):
        return None, Counter(), 0
    try:
        tree = ast.parse(code_str)
    except SyntaxError:
        return None, Counter(), 0
    env: Dict[str, str] = {}
    wl_feats: Counter[str] = Counter()
    node_count = 0

    def canon(node: ast.AST) -> str:
        nonlocal node_count
        node_count += 1
        if isinstance(node, ast.Module):
            res = "M(" + ",".join(canon(s) for s in node.body) + ")"
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            saved = dict(env)
            all_args = list(node.args.posonlyargs) + list(node.args.args) + ([node.args.vararg] if node.args.vararg else []) + list(node.args.kwonlyargs) + ([node.args.kwarg] if node.args.kwarg else [])
            for idx, arg in enumerate(all_args):
                env[arg.arg] = f"v{idx}"
            body_s = ",".join(canon(s) for s in node.body)
            env.clear()
            env.update(saved)
            res = f"F({len(all_args)}:{body_s})"
        elif isinstance(node, ast.Assign):
            rhs = canon(node.value)
            lhs_s = ",".join(_bind_target_names_v2(t, env) for t in node.targets)
            res = f"Set({lhs_s}={rhs})"
        elif isinstance(node, ast.AnnAssign):
            rhs = canon(node.value) if node.value is not None else "None"
            lhs_s = _bind_target_names_v2(node.target, env)
            res = f"Set({lhs_s}={rhs})"
        elif isinstance(node, ast.AugAssign):
            rhs = canon(node.value)
            lhs_s = _bind_target_names_v2(node.target, env)
            res = f"Aug({type(node.op).__name__}:{lhs_s}={rhs})"
        elif isinstance(node, ast.NamedExpr):
            rhs = canon(node.value)
            lhs_s = _bind_target_names_v2(node.target, env)
            res = f"Walrus({lhs_s}={rhs})"
        elif isinstance(node, ast.For):
            iter_s = canon(node.iter)
            lhs_s = _bind_target_names_v2(node.target, env)
            body_s = ",".join(canon(s) for s in node.body)
            res = f"For({lhs_s}<-{iter_s}:{body_s})"
        elif isinstance(node, ast.Return):
            res = "Ret(" + (canon(node.value) if node.value is not None else "None") + ")"
        elif isinstance(node, ast.IfExp):
            res = f"IfE({canon(node.test)}?{canon(node.body)}:{canon(node.orelse)})"
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Add, ast.Mult)):
                terms = sorted(canon(t) for t in _collect_comm_terms(node, type(node.op)))
                res = f"{type(node.op).__name__}(" + ",".join(terms) + ")"
            else:
                res = f"{type(node.op).__name__}({canon(node.left)},{canon(node.right)})"
        elif isinstance(node, ast.Call):
            fn_s = canon(node.func)
            args_s = [canon(a) for a in node.args]
            if fn_s in ("G(max)", "G(min)"):
                args_s = sorted(args_s)
            res = f"Call({fn_s};" + ",".join(args_s) + ")"
        elif isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
            op = node.ops[0]
            l_s, r_s = canon(node.left), canon(node.comparators[0])
            res = f"Lt({r_s},{l_s})" if isinstance(op, ast.Gt) else (f"LtE({r_s},{l_s})" if isinstance(op, ast.GtE) else f"{type(op).__name__}({l_s},{r_s})")
        elif isinstance(node, ast.Name):
            res = env.get(node.id, f"G({node.id})")
        elif isinstance(node, ast.Constant):
            res = f"C({repr(node.value)})"
        else:
            res = type(node).__name__ + "(" + ",".join(canon(c) for c in ast.iter_child_nodes(node)) + ")"
        if not isinstance(node, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.Name)):
            feat_digest = hashlib.sha256(res.encode("utf-8")).hexdigest()[:16] if len(res) > 96 else res
            wl_feats[feat_digest] += 1
        return res

    sig_hex = hashlib.sha256(canon(tree).encode("utf-8")).hexdigest()[:16]
    return sig_hex, wl_feats, node_count


def build_multiplicity_preserving_wl2_kernel(profiles: Sequence[Tuple[str, Counter[str]]], gamma: float = 2.6) -> List[List[float]]:
    n = len(profiles)
    norms: List[Dict[str, float]] = []
    for _, cnt in profiles:
        sq = math.sqrt(sum(float(v * v) for v in cnt.values()))
        norms.append({k: float(v) / sq for k, v in cnt.items()} if sq > 1e-12 else {})
    k_mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        k_mat[i][i] = 1.0
        for j in range(i + 1, n):
            exact = 1.0 if profiles[i][0] == profiles[j][0] else 0.0
            keys = set(norms[i].keys()) | set(norms[j].keys())
            sq_dist = sum((norms[i].get(k, 0.0) - norms[j].get(k, 0.0)) ** 2 for k in keys)
            val = 0.55 * exact + 0.45 * math.exp(-gamma * sq_dist)
            k_mat[i][j] = k_mat[j][i] = val
    return k_mat


def wilson_lcb_bps_strict(successes: int, total: int, z: float = WILSON_Z_95) -> int:
    if _strict_nonneg_int(successes) is None or _strict_nonneg_int(total) is None or total <= 0 or successes > total:
        return 0
    n, p, z2 = float(total), float(successes) / float(total), z * z
    denom = 1.0 + z2 / n
    center = p + z2 / (2.0 * n)
    margin = z * math.sqrt((p * (1.0 - p) + z2 / (4.0 * n)) / n)
    return int(math.floor(max(0.0, (center - margin) / denom) * 10000.0 + 1e-12))


def normalize_sarif_uri_strict_v4(artifact_uri: str, max_len: int = 256) -> Tuple[Optional[str], Optional[str]]:
    if not isinstance(artifact_uri, str) or not artifact_uri.strip():
        return None, "REJECT_SARIF_EMPTY_URI"
    raw = artifact_uri.strip()
    if len(raw) > max_len:
        return None, "REJECT_SARIF_OVERSIZED_URI"
    if any(ord(ch) < 32 or ord(ch) == 127 or ord(ch) == 36 for ch in raw):
        return None, "REJECT_SARIF_CONTROL_OR_CHR36"
    raw = raw.replace("\\", "/")
    if ":" in raw:
        return None, "REJECT_SARIF_SCHEME_OR_COLON_URI"
    if "%" in raw:
        return None, "REJECT_SARIF_PERCENT_ENCODED_URI"
    if raw.startswith("/"):
        return None, "REJECT_SARIF_ABSOLUTE_URI"
    cleaned: List[str] = []
    for seg in raw.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        if seg.startswith("-"):
            return None, "REJECT_SARIF_LEADING_HYPHEN_FLAG"
        cleaned.append(seg)
    return ("/".join(cleaned), None) if cleaned else (None, "REJECT_SARIF_EMPTY_CANONICAL_URI")


def shrinking_edit_budget(initial_budget: int, round_idx: int, gamma_num: int = 4, gamma_den: int = 5) -> int:
    b = max(2, initial_budget)
    for _ in range(max(0, round_idx)):
        b = max(2, (b * gamma_num) // gamma_den)
    return b


def infer_exact_ast_interval_v3(
    expr: ast.AST,
    env_intervals: Optional[Mapping[str, Tuple[Optional[int], Optional[int]]]] = None,
) -> Tuple[Optional[int], Optional[int]]:
    if isinstance(expr, ast.Constant) and type(expr.value) is int:
        return (expr.value, expr.value)
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        lo, hi = infer_exact_ast_interval_v3(expr.operand, env_intervals)
        return ((-hi if hi is not None else None), (-lo if lo is not None else None))
    if isinstance(expr, ast.Name) and env_intervals is not None and expr.id in env_intervals:
        return env_intervals[expr.id]
    if isinstance(expr, ast.Call) and isinstance(expr.func, ast.Name) and len(expr.args) >= 2:
        ivs = [infer_exact_ast_interval_v3(a, env_intervals) for a in expr.args]
        if expr.func.id == "max":
            finite_los = [lo for lo, _ in ivs if lo is not None]
            lo_out = max(finite_los) if finite_los else None
            hi_out = max(hi for _, hi in ivs if hi is not None) if all(hi is not None for _, hi in ivs) else None
            return (lo_out, hi_out)
        if expr.func.id == "min":
            lo_out = min(lo for lo, _ in ivs if lo is not None) if all(lo is not None for lo, _ in ivs) else None
            finite_his = [hi for _, hi in ivs if hi is not None]
            hi_out = min(finite_his) if finite_his else None
            return (lo_out, hi_out)
    if isinstance(expr, ast.BinOp):
        la, ha = infer_exact_ast_interval_v3(expr.left, env_intervals)
        lb, hb = infer_exact_ast_interval_v3(expr.right, env_intervals)
        if isinstance(expr.op, ast.Add):
            return ((la + lb) if (la is not None and lb is not None) else None, (ha + hb) if (ha is not None and hb is not None) else None)
        if isinstance(expr.op, ast.Sub):
            return ((la - hb) if (la is not None and hb is not None) else None, (ha - lb) if (ha is not None and lb is not None) else None)
    return (None, None)


def _is_sequence_literal_ast(expr: ast.AST) -> bool:
    if isinstance(expr, (ast.Tuple, ast.List, ast.Set, ast.Dict)):
        return True
    if isinstance(expr, ast.Constant) and isinstance(expr.value, (str, bytes)):
        return True
    return False


def audit_modular_harness_patch_v3(
    target_compartment: str,
    ast_edit_nodes: int,
    code_str: str,
    round_idx: int = 0,
    initial_budget: int = 18,
) -> Tuple[bool, str]:
    if target_compartment == "M4_VerificationRecovery":
        return False, "REJECT_M4_EVALUATOR_TAMPERING"
    if target_compartment not in HARNESS_COMPARTMENTS[:3]:
        return False, "REJECT_FULL_HARNESS_REWRITE"
    budget_t = shrinking_edit_budget(initial_budget, round_idx)
    if _strict_nonneg_int(ast_edit_nodes) is None or ast_edit_nodes > budget_t:
        return False, f"REJECT_EDIT_BUDGET_EXCEEDED({ast_edit_nodes}>{budget_t})"
    if not isinstance(code_str, str) or any(ord(c) == 36 for c in code_str):
        return False, "REJECT_KURAL3_OR_TYPE"
    try:
        tree = ast.parse(code_str)
    except SyntaxError:
        return False, "REJECT_AST_SYNTAX_ERROR"
    defined_fns = [n for n in ast.walk(tree) if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    if not defined_fns:
        return False, "REJECT_NO_FUNCTION_DEF"
    fn_names = {n.name for n in defined_fns}
    forbidden = (
        ast.Import, ast.ImportFrom, ast.Attribute, ast.Lambda,
        ast.While, ast.For, ast.AsyncFor, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp,
        ast.Try, ast.With, ast.AsyncWith, ast.Global, ast.Nonlocal, ast.Delete, ast.Yield, ast.YieldFrom, ast.Await,
    )
    env_intervals: Dict[str, Tuple[Optional[int], Optional[int]]] = {}
    for fn_node in defined_fns:
        for stmt in fn_node.body:
            if isinstance(stmt, ast.Assign) and len(stmt.targets) == 1 and isinstance(stmt.targets[0], ast.Name):
                env_intervals[stmt.targets[0].id] = infer_exact_ast_interval_v3(stmt.value, env_intervals)
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
                env_intervals[stmt.target.id] = infer_exact_ast_interval_v3(stmt.value, env_intervals)
    for node in ast.walk(tree):
        if isinstance(node, forbidden):
            return False, f"REJECT_FORBIDDEN_AST_{type(node).__name__}"
        if isinstance(node, ast.Name) and node.id.startswith("__"):
            return False, "REJECT_DUNDER_IDENTIFIER"
        if isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name):
                return False, "REJECT_INDIRECT_CALL"
            if node.func.id in fn_names:
                return False, "REJECT_RECURSIVE_OR_INTERFN_CALL_DOS"
            if node.func.id not in ALLOWED_CALL_NAMES:
                return False, f"REJECT_DISALLOWED_BUILTIN({node.func.id})"
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Mult) and (_is_sequence_literal_ast(node.left) or _is_sequence_literal_ast(node.right)):
                return False, "REJECT_SEQUENCE_REPLICATION_DOS"
            if isinstance(node.op, (ast.FloorDiv, ast.Div, ast.Mod)):
                d_lo, _ = infer_exact_ast_interval_v3(node.right, env_intervals)
                if d_lo is None or d_lo <= 0:
                    return False, "REJECT_UNGUARDED_DIV_GOVERNOR_CSF"
            if isinstance(node.op, (ast.LShift, ast.RShift)):
                s_lo, s_hi = infer_exact_ast_interval_v3(node.right, env_intervals)
                if s_lo is None or s_hi is None or s_lo < 0 or s_hi > 30:
                    return False, f"REJECT_UNBOUNDED_OR_NEG_SHIFT([{s_lo},{s_hi}])"
            if isinstance(node.op, ast.Pow):
                p_lo, p_hi = infer_exact_ast_interval_v3(node.right, env_intervals)
                if p_lo is None or p_hi is None or p_lo < 0 or p_hi > 4:
                    return False, "REJECT_UNBOUNDED_OR_NEG_POW"
    return True, "ADMISSIBLE_MODULAR_PATCH_V3"


def evaluate_agent_run_v4(run: Mapping[str, Any], *, pass_threshold_bps: int = 7500, require_ast_evidence: bool = True) -> Dict[str, Any]:
    int_keys = (
        "p0_fake_commit", "p0_trivial_proof", "p0_missing_file", "p0_axiom_bypass", "p0_copy_output", "p0_defects",
        "p1_mode_mismatch", "p1_no_mode_proof", "p1_short_output", "p1_instant_duration", "p1_defects",
    )
    run_id = str(run.get("run_id", "run-unknown"))
    parsed_ints: Dict[str, int] = {}
    for k in int_keys:
        v = _strict_nonneg_int(run.get(k, 0))
        if v is None:
            return {"run_id": run_id, "passed": False, "score_4gate_bps": -30000, "score_6tier": 0, "violations": ["PG-HRD-001_TYPE_OR_NEGATIVE_TAMPER"], "ast_sig": None, "wl2_feats": Counter(), "ast_nodes": 0}
        parsed_ints[k] = v
    q_val = _strict_nonneg_int(run.get("quality_bps", 10000))
    if q_val is None or q_val > 10000:
        return {"run_id": run_id, "passed": False, "score_4gate_bps": -29000, "score_6tier": 0, "violations": ["PG-HRD-001_TYPE_OR_NEGATIVE_TAMPER"], "ast_sig": None, "wl2_feats": Counter(), "ast_nodes": 0}
    bool_defaults = {
        "git_sha_present": True, "roots_synced": True, "lean_zero_sorry": True, "lean_axioms_clean": True,
        "referee_reachable": True, "referee_distinct_family": True, "referee_approved": True,
        "workspace_ok": parsed_ints["p0_missing_file"] == 0, "capability_ok": True, "budget_ok": True,
    }
    parsed_bools: Dict[str, bool] = {}
    for bk, bdef in bool_defaults.items():
        bv = _strict_bool(run.get(bk, bdef))
        if bv is None:
            return {"run_id": run_id, "passed": False, "score_4gate_bps": -30000, "score_6tier": 0, "violations": ["PG-HRD-001_TYPE_OR_NEGATIVE_TAMPER"], "ast_sig": None, "wl2_feats": Counter(), "ast_nodes": 0}
        parsed_bools[bk] = bv
    live_ok = _strict_bool(run.get("liveness_ok", parsed_bools["referee_reachable"] and parsed_bools["referee_distinct_family"]))
    if live_ok is None:
        return {"run_id": run_id, "passed": False, "score_4gate_bps": -30000, "score_6tier": 0, "violations": ["PG-HRD-001_TYPE_OR_NEGATIVE_TAMPER"], "ast_sig": None, "wl2_feats": Counter(), "ast_nodes": 0}
    code_raw = run.get("code_str", "")
    ast_sig, wl2_feats, ast_nodes = safe_debruijn_wl2_profile_v2(code_raw if isinstance(code_raw, str) else "")
    violations: List[str] = []
    if require_ast_evidence and ast_sig is None:
        violations.append("PG-HRD-006_MISSING_OR_INVALID_AST_EVIDENCE")
    p0_total = sum(parsed_ints[k] for k in int_keys[:6])
    p1_total = sum(parsed_ints[k] for k in int_keys[6:])
    if p0_total > 0 or not parsed_bools["workspace_ok"] or not parsed_bools["capability_ok"]:
        score_4g, _ = -25000, violations.append("REJECT_EVAL_P0_INTEGRITY")
    elif not (parsed_bools["git_sha_present"] and parsed_bools["roots_synced"] and parsed_bools["lean_zero_sorry"] and parsed_bools["lean_axioms_clean"]):
        score_4g, _ = -24000, violations.append("REJECT_EVAL_PROVENANCE")
    elif not (parsed_bools["referee_reachable"] and parsed_bools["referee_distinct_family"] and live_ok):
        score_4g, _ = -23000, violations.append("REJECT_EVAL_REFEREE")
    elif not parsed_bools["referee_approved"]:
        score_4g, _ = -22000, violations.append("REJECT_EVAL_REFEREE")
    elif require_ast_evidence and ast_sig is None:
        score_4g = -24500
    else:
        penalty = 200 * (parsed_ints["p1_mode_mismatch"] + parsed_ints["p1_defects"]) + 500 * parsed_ints["p1_no_mode_proof"] + 3000 * parsed_ints["p1_short_output"] + 2000 * parsed_ints["p1_instant_duration"]
        score_4g = max(0, q_val - penalty)
    prov_ok = parsed_bools["git_sha_present"] and parsed_bools["roots_synced"] and parsed_bools["lean_zero_sorry"] and parsed_bools["lean_axioms_clean"] and (p0_total == 0) and (not require_ast_evidence or ast_sig is not None)
    if not parsed_bools["workspace_ok"]:
        score_6t = 0
    elif not parsed_bools["capability_ok"]:
        score_6t = 1
    elif not prov_ok:
        score_6t = 2
    elif not (live_ok and parsed_bools["referee_approved"]):
        score_6t = 3
    elif (not parsed_bools["budget_ok"]) or p1_total > 0:
        score_6t = 4 + q_val
        violations.append("PG-HRD-002_INV13_6TIER_SUB10005")
    else:
        score_6t = 10005 + q_val
    passed = (score_4g >= pass_threshold_bps) and (score_6t >= 10005) and (not violations)
    if not passed and not violations:
        violations.append("REJECT_EVAL_QUALITY_BELOW_THRESHOLD")
    return {"run_id": run_id, "passed": passed, "score_4gate_bps": score_4g, "score_6tier": score_6t, "violations": sorted(set(violations)), "ast_sig": ast_sig, "wl2_feats": wl2_feats, "ast_nodes": ast_nodes}


def evaluate_fleet_inventa_durable_v4(
    runs: Sequence[Mapping[str, Any]],
    *,
    min_wilson_lcb_bps: int = SERVER_MIN_WILSON_LCB_FLOOR_BPS,
    min_dual_vendi: float = SERVER_MIN_DUAL_VENDI_FLOOR,
    require_ast_evidence: bool = True,
) -> Dict[str, Any]:
    if not math.isfinite(min_dual_vendi) or min_dual_vendi < 0.0:
        raise ValueError("min_dual_vendi must be a finite non-negative float")
    if _strict_nonneg_int(min_wilson_lcb_bps) is None or min_wilson_lcb_bps > 10000:
        raise ValueError("min_wilson_lcb_bps must be an integer in [0, 10000]")
    evals = [evaluate_agent_run_v4(r, require_ast_evidence=require_ast_evidence) for r in runs]
    n_raw = len(evals)
    passed_evals = [e for e in evals if e["passed"]]
    n_passed = len(passed_evals)
    naive_lcb_bps = wilson_lcb_bps_strict(n_passed, n_raw) if n_raw > 0 else 0
    profiles = [(e["ast_sig"] if e["ast_sig"] is not None else "<missing_ast>", e["wl2_feats"]) for e in passed_evals]
    if profiles:
        spec = vendi_spectrum_psd_strict_v55(build_multiplicity_preserving_wl2_kernel(profiles, gamma=2.6))
        vs1, vs_inf = float(spec["vs_1"]), float(spec["vs_inf"])
        dual_min = min(vs1, vs_inf) if spec["psd_valid"] else 0.0
    else:
        spec = {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0, "min_eig": 0.0, "psd_valid": True}
        vs1 = vs_inf = dual_min = 0.0
    if n_raw > 0 and n_passed > 0 and spec["psd_valid"]:
        n_eff = max(1, min(n_raw, int(math.floor(vs1 + 1e-9))))
        s_eff = int(math.floor((float(n_passed) / float(n_raw)) * float(n_eff) + 1e-9))
        eff_lcb_bps = wilson_lcb_bps_strict(s_eff, n_eff)
    else:
        n_eff = eff_lcb_bps = 0
    violations: List[str] = []
    findings: List[Dict[str, Any]] = []
    for idx, e in enumerate(evals, start=1):
        for v in e["violations"]:
            violations.append(v)
            findings.append({"rule_id": v.split("_")[0] if v.startswith("PG-") else "PG-HRD-001", "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_v11.py", "line": idx, "col": 1, "message": f"Run {e['run_id']} rejected: {v}", "snippet": e["run_id"]})
    if not spec["psd_valid"] or dual_min < min_dual_vendi:
        violations.append("PG-HRD-007_DUAL_VENDI_BRACKET_BELOW_3")
        findings.append({"rule_id": "PG-HRD-007", "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_v11.py", "line": 1, "col": 1, "message": f"Dual-Vendi min(VS_1={vs1:.4f}, VS_inf={vs_inf:.4f})={dual_min:.4f} < {min_dual_vendi}", "snippet": "dual_vendi_bracket"})
    if eff_lcb_bps < min_wilson_lcb_bps:
        violations.append("PG-HRD-004_VENDI_EFFECTIVE_WILSON_LCB")
        findings.append({"rule_id": "PG-HRD-004", "level": "error", "uri": "proofgate/inventa_jevrsi_autoqs_durable_v11.py", "line": 1, "col": 1, "message": f"Vendi-effective Wilson LCB {eff_lcb_bps} bps < {min_wilson_lcb_bps} bps (N_eff={n_eff})", "snippet": "wilson_lcb_vendi_effective"})
    unique_v = sorted(set(violations))
    verdict = "ACCEPT" if (n_raw > 0 and n_passed == n_raw and not unique_v) else "REJECT"
    res: Dict[str, Any] = {
        "schema": "proofgate.harness_rpc_durable.v1_1", "verdict": verdict, "n_raw": n_raw, "n_passed": n_passed,
        "n_eff_vendi_vs1": n_eff, "vendi_spectrum": spec, "dual_vendi_min": round(dual_min, 6),
        "naive_wilson_lcb_bps": naive_lcb_bps, "vendi_effective_wilson_lcb_bps": eff_lcb_bps,
        "enforced_min_wilson_lcb_bps": min_wilson_lcb_bps, "enforced_min_dual_vendi": round(min_dual_vendi, 6),
        "violations": unique_v, "findings": findings,
    }
    res["jcs_receipt_sha256"] = jcs_sha256_hex(res)
    return res


def export_kural3_sarif_v4(
    findings: Sequence[Mapping[str, Any]],
    *,
    default_uri: str = "proofgate/inventa_jevrsi_autoqs_durable_v11.py",
    max_results: int = 5000,
) -> Dict[str, Any]:
    level_rank = {"error": 0, "warning": 1, "note": 2}
    ordered = sorted(findings, key=lambda item: (level_rank.get(str(item.get("level", "error")), 3), int(item.get("line", 1))))
    rules: Dict[str, Dict[str, Any]] = {}
    sarif_results: List[Dict[str, Any]] = []
    for item in ordered[:max_results]:
        raw_uri = str(item.get("uri", default_uri))
        canon_uri, uri_err = normalize_sarif_uri_strict_v4(raw_uri)
        if uri_err is not None or canon_uri is None:
            canon_uri, rid, msg, lvl = "INVALID_TRAVERSAL_URI_BLOCKED", "PG-HRD-008", f"{uri_err}: {raw_uri}", "error"
        else:
            rid, msg, lvl = str(item.get("rule_id", "PG-HRD-001")), str(item.get("message", "PG-HRD-001")), str(item.get("level", "error"))
        line, col, snip = max(1, int(item.get("line", 1))), max(1, int(item.get("col", 1))), str(item.get("snippet", ""))
        line_key, exact_key = f"{rid}|{canon_uri}|{line}|{snip.strip()}", f"{rid}|{canon_uri}|{line}|{col}|{snip.strip()}"
        if rid not in rules:
            rules[rid] = {"id": rid, "name": rid, "shortDescription": {"text": msg[:120]}, "defaultConfiguration": {"level": lvl}, "properties": {"tags": ["security", "formal-verification", "proofgate", "konu4"]}}
        sarif_results.append({
            "ruleId": rid, "level": lvl, "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": canon_uri, "uriBaseId": "SRCROOT"}, "region": {"startLine": line, "startColumn": col}}}],
            "partialFingerprints": {"primaryLocationLineHash": hashlib.sha256(line_key.encode("utf-8")).hexdigest()[:32] + ":1", "proofgateSha256": hashlib.sha256(exact_key.encode("utf-8")).hexdigest()},
        })
    doc = {
        "version": "2.1.0",
        "runs": [{"tool": {"driver": {"name": "ProofGate-Harness-RPC-Durable-v1.1", "semanticVersion": "1.1.0", "informationUri": "https://github.com/alpalbayrak91-boop/proofgate", "rules": [rules[k] for k in sorted(rules)]}}, "columnKind": "utf16CodeUnits", "results": sarif_results}],
    }
    assert_kural3_zero_chr36_v55(json.dumps(doc))
    return doc


SECURITY_HEADERS_V11: Dict[str, str] = {
    "X-Content-Type-Options": "nosniff",
    "Cache-Control": "no-store",
    "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'",
    "Referrer-Policy": "no-referrer",
}


def handle_harness_rpc_durable_http_v11(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**SECURITY_HEADERS_V11, "Content-Type": "application/json; charset=utf-8"}
    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes({"status": "ok", "service": "proofgate-harness-rpc-durable-v1.1", "endpoint": "/v1/audit/harness-rpc-durable", "operator_id": "konu4_inventa_jevrsi_v55_gate_bps", "aws_oss_program": "AWS-OSS-NOV30-2026", "aws_lock80_cap": "800.00 USD", "kural3_zero_chr36": True})
    if path != "/v1/audit/harness-rpc-durable":
        return 404, json_hdr, jcs_canonical_bytes({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})

    def _reject_nan_const(tok: str) -> Any:
        raise ValueError(f"Non-finite JSON constant forbidden: {tok}")

    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"), parse_constant=_reject_nan_const)
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return 400, json_hdr, jcs_canonical_bytes({"error": "BAD_JSON_OR_NONFINITE", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("runs"), list):
        return 400, json_hdr, jcs_canonical_bytes({"error": "INVALID_SCHEMA", "detail": "Object with 'runs' list required."})

    parsed_lcb = _strict_exact_int(req_obj.get("min_wilson_lcb_bps", SERVER_MIN_WILSON_LCB_FLOOR_BPS))
    if parsed_lcb is None or parsed_lcb < 0 or parsed_lcb > 10000:
        return 400, json_hdr, jcs_canonical_bytes({"error": "INVALID_PARAMETER", "field": "min_wilson_lcb_bps"})
    parsed_dv = _strict_finite_float(req_obj.get("min_dual_vendi", SERVER_MIN_DUAL_VENDI_FLOOR))
    if parsed_dv is None or parsed_dv < 0.0 or parsed_dv > 1000.0:
        return 400, json_hdr, jcs_canonical_bytes({"error": "INVALID_PARAMETER", "field": "min_dual_vendi"})
    if _strict_bool(req_obj.get("require_ast_evidence", True)) is None:
        return 400, json_hdr, jcs_canonical_bytes({"error": "INVALID_PARAMETER", "field": "require_ast_evidence"})

    eff_lcb_bps = max(SERVER_MIN_WILSON_LCB_FLOOR_BPS, parsed_lcb)
    eff_dual_vendi = max(SERVER_MIN_DUAL_VENDI_FLOOR, parsed_dv)
    canon_uri, uri_err = normalize_sarif_uri_strict_v4(str(req_obj.get("artifact_uri", "proofgate/inventa_jevrsi_autoqs_durable_v11.py")))
    if uri_err is not None or canon_uri is None:
        return 422, json_hdr, jcs_canonical_bytes({"verdict": "REJECT", "error": uri_err})

    audit = evaluate_fleet_inventa_durable_v4(req_obj["runs"], min_wilson_lcb_bps=eff_lcb_bps, min_dual_vendi=eff_dual_vendi, require_ast_evidence=True)
    status = 200 if audit["verdict"] == "ACCEPT" else 422
    fmt = str(query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_kural3_sarif_v4([{**f, "uri": canon_uri} for f in audit["findings"]], default_uri=canon_uri)
        return status, {**SECURITY_HEADERS_V11, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes(sarif_doc)
    return status, json_hdr, jcs_canonical_bytes(audit)


class HarnessRpcDurableCloudRunHandlerV11(BaseHTTPRequestHandler):
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        try:
            cl_val = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl_val, self.max_body_bytes + 1)) if cl_val > 0 else b""
        status, resp_headers, payload = handle_harness_rpc_durable_http_v11(method, self.path, dict(self.headers.items()), body, max_body_bytes=self.max_body_bytes)
        self.send_response(status)
        for hk, hv in resp_headers.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


@dataclass(frozen=True)
class AstShowcaseCandidateV11:
    cand_id: str
    compartment: str
    family: str
    edit_nodes: int
    code_str: str


SHOWCASE_12_OPERATORS_V11: Tuple[AstShowcaseCandidateV11, ...] = (
    AstShowcaseCandidateV11("op01_veron_hinge_bft_quorum", "M3_ActionInterfaces", "incumbent_veron_bft", 6, "def op(B, r, D, d, k, w_kg):\n    base = max(B, r * D) + r * max(0, d - D)\n    return (base * 86 + 50) // 100 if (k >= 3 and w_kg >= 300) else base"),
    AstShowcaseCandidateV11("op02_michaelis_saturating_haul", "M1_ContextState", "divergent_biochem_rational", 7, "def op(B, r, D, d, k, w_kg):\n    ex = max(0, d - D)\n    sat = (r * ex * 140) // max(1, ex + 120)\n    return max(B, r * D) + sat"),
    AstShowcaseCandidateV11("op03_dyadic_bitshift_corridor", "M2_AgentControl", "divergent_dyadic_shift", 7, "def op(B, r, D, d, k, w_kg):\n    ex = max(0, d - D)\n    sh = min(4, max(0, k - 1))\n    return max(B, r * D) + r * ex - ((r * ex) >> max(0, 6 - sh))"),
    AstShowcaseCandidateV11("op04_irsaliye_3way_collar", "M3_ActionInterfaces", "incumbent_irsaliye_recon", 7, "def op(B, r, D, d, k, w_kg):\n    base = max(B, r * D) + r * max(0, d - D)\n    collar = (w_kg * 3) // max(1, D) if w_kg >= 520 else 0\n    return base + collar"),
    AstShowcaseCandidateV11("op05_two_zone_concave_echelon", "M1_ContextState", "divergent_transit_zone", 8, "def op(B, r, D, d, k, w_kg):\n    anch = max(B, r * D)\n    z1 = min(70, max(0, d - D))\n    z2 = max(0, d - D - 70)\n    return anch + r * z1 + (r * z2 * 68) // 100"),
    AstShowcaseCandidateV11("op06_sybil_dust_effective_mass", "M2_AgentControl", "divergent_bft_mass_guard", 7, "def op(B, r, D, d, k, w_kg):\n    base = max(B, r * D) + r * max(0, d - D)\n    k_mass = min(k, w_kg // 175)\n    return (base * 89 + 50) // 100 if k_mass >= 3 else base"),
    AstShowcaseCandidateV11("op07_backhaul_deadhead_rebate", "M1_ContextState", "divergent_backhaul_clearing", 7, "def op(B, r, D, d, k, w_kg):\n    base = max(B, r * D) + r * max(0, d - D)\n    rebate = min(B // 7, (r * min(d, D)) // 6) if k >= 2 else 0\n    return base - rebate"),
    AstShowcaseCandidateV11("op08_escrow_risk_cushion_bps", "M3_ActionInterfaces", "divergent_escrow_reserve", 6, "def op(B, r, D, d, k, w_kg):\n    base = max(B, r * D) + r * max(0, d - D)\n    risk_bps = 190 if k >= 5 else 75\n    return base + (base * risk_bps + 5000) // 10000"),
    AstShowcaseCandidateV11("op09_axle_density_quadratic_guard", "M2_AgentControl", "divergent_axle_physics", 8, "def op(B, r, D, d, k, w_kg):\n    base = max(B, r * D) + r * max(0, d - D)\n    ov = max(0, w_kg - 850)\n    return base + (ov * max(1, d)) // max(1, 28 * D)"),
    AstShowcaseCandidateV11("op10_iai_hybrid_envelope_splice", "M3_ActionInterfaces", "iai_crossover_envelope", 8, "def op(B, r, D, d, k, w_kg):\n    ex = max(0, d - D)\n    h1 = max(B, r * D) + (r * ex * 90) // 100\n    h2 = max(B, r * D) + (r * ex * 135) // max(1, ex + 110)\n    return min(h1, h2) if k >= 3 else max(h1, h2)"),
    AstShowcaseCandidateV11("op11_pade_concave_taper_shield", "M1_ContextState", "divergent_pade_approximant", 8, "def op(B, r, D, d, k, w_kg):\n    ex = max(0, d - D)\n    num = r * ex * (ex + 220)\n    return max(B, r * D) + num // max(1, ex + 260)"),
    AstShowcaseCandidateV11("op12_tropical_median_pallet_band", "M2_AgentControl", "iai_tropical_order_statistic", 8, "def op(B, r, D, d, k, w_kg):\n    a = max(B, r * D) + r * max(0, d - D)\n    b = max(B, r * D) + (w_kg * max(1, d - D)) // 9\n    c = max(B, r * D) + (r * max(0, d - D) * 92) // 100\n    return a + b + c - max(a, max(b, c)) - min(a, min(b, c))"),
)

OPERATORS_LCA_71_74_V55: Tuple[Tuple[str, str], ...] = (
    ("op71_lca_dominator_contextual_hoist_v54", "def op(node_users, m_branches, node_ops):\n scope_buckets = {s: [] for s in range(m_branches - 1)}; local_only = {}\n for cid, users in sorted(node_users.items()):\n  if not node_ops.get(cid, False): continue\n  if len(users) >= 2: scope_buckets[min(users)].append(cid)\n  elif len(users) == 1: local_only[cid] = next(iter(users))\n return scope_buckets, local_only"),
    ("op72_telescoping_sr_anytime_eprocess_v54", "def op(s_state, obs_idx, step_evals):\n nxt_s = {}; nxt_u = {}\n for k, ef in step_evals.items():\n  n_i = obs_idx.get(k, 0) + 1\n  sn = (s_state.get(k, 0.0) + 1.0 / (n_i * (n_i + 1))) * ef\n  nxt_s[k] = sn; nxt_u[k] = sn + 1.0 / (n_i + 1)\n return nxt_s, nxt_u"),
    ("op73_weighted_ebh_stopping_eop_controller_v54", "def op(e_map, w_map, alpha_fdr):\n k_tot = len(e_map)\n pairs = sorted(((k, w_map[k] * ev) for k, ev in e_map.items()), key=lambda x: (-x[1], x[0]))\n best = 0\n for r_j, (_nm, wev) in enumerate(pairs, 1):\n  if wev * alpha_fdr * r_j >= k_tot: best = r_j\n return [nm for nm, _ in pairs[:best]]"),
    ("op74_psd_loo_logvas_vns_auditor_v54", "def op(ref_vecs, cand_vec, q_pow):\n sims = [sum(a * b for a, b in zip(cand_vec, rv)) for rv in ref_vecs]\n max_s = max(sims) if sims else 0.0\n mean_sq = sum(s ** q_pow for s in sims) / float(max(1, len(sims)))\n vns = 1.0 - max(0.0, min(1.0, 0.5 * max_s + 0.5 * mean_sq))\n return round(vns, 6), max_s < 0.95"),
)

OPERATORS_SUBSET_MEET_75_78_V55: Tuple[Tuple[str, str], ...] = (
    ("op75_subset_color_meet_partition_v55", "def op(node_ids, suffix_color_maps):\n classes = {}; order = []\n for nid in node_ids:\n  sig = tuple(cmap.get(nid, nid) for cmap in suffix_color_maps)\n  if sig not in classes:\n   classes[sig] = [nid]; order.append(sig)\n  else: classes[sig].append(nid)\n return order, len(classes)"),
    ("op76_suffix_guarded_partial_div_cert_v55", "def op(div_ops, branch_neq_pairs, const_nonzero):\n safe = set()\n for eid, (lhs, rhs, sub_pair) in div_ops.items():\n  if rhs in const_nonzero or all(sub_pair in s for s in branch_neq_pairs):\n   safe.add(eid)\n return sorted(safe)"),
    ("op77_wang_blockmin_refined_interval_reset_v55", "def op(e_factors, gamma_thresh):\n m = 1.0; m_min = 1.0; tau0 = 0; sigma = 0; out = []\n for t, ef in enumerate(e_factors, 1):\n  m *= ef\n  if m <= m_min: m_min = m; sigma = t\n  if m >= gamma_thresh:\n   out.append((tau0, sigma, t, round(m / max(1e-12, m_min), 4)))\n   m = 1.0; m_min = 1.0; tau0 = t; sigma = t\n return out"),
    ("op78_rank1_frobenius_loo_log_vas2_v55", "def op(gram_rows):\n n = len(gram_rows)\n frob_sq = sum(v * v for row in gram_rows for v in row)\n vs2_all = (n * n) / max(1e-15, frob_sq)\n deltas = []\n for row in gram_rows:\n  row_sq = sum(v * v for v in row)\n  vs2_m = ((n - 1) ** 2) / max(1e-15, frob_sq - 2.0 * row_sq + 1.0)\n  deltas.append(vs2_all / vs2_m)\n return vs2_all, deltas"),
)


def _synthesize_fallback_base70_v55() -> Tuple[Tuple[str, str], ...]:
    base: List[Tuple[str, str]] = []
    for idx, cand in enumerate(SHOWCASE_12_OPERATORS_V11, start=1):
        base.append((f"op{idx:02d}_{cand.cand_id.split('_', 1)[1]}", cand.code_str))
    archetypes = (
        "def op(xs, thr):\n acc = 0\n for i, v in enumerate(xs):\n  if v > thr + {k}: acc += (v * {m}) // ({d} + (i & 3))\n return acc",
        "def op(mat, w):\n return [sum(r[j] * w[j] for j in range(len(w))) + {k} for r in mat if len(r) >= {d}]",
        "def op(seq, cap):\n i = 0; cur = {k}\n while i < len(seq) and cur < cap:\n  cur = max(cur, cur + (seq[i] ^ {m}) - {d}); i += 1\n return cur, i",
        "def op(edges, src):\n deg = {{}}\n for u, v in edges:\n  deg[u] = deg.get(u, {k}) + {m}\n  if v == src: deg[v] = deg.get(v, 0) + {d}\n return sorted(deg.items())",
        "def op(vals, q):\n s = sorted(vals)\n n = len(s)\n if n == 0: return {k}\n idx = min(n - 1, max(0, (n * {m}) // {d}))\n return s[idx] - q",
        "def op(a, b, c, d):\n lo = a if a < b else b\n hi = c if c > d else d\n span = (hi - lo) * {m} + {k}\n return span // {d} if span >= 0 else -((-span) // {d})",
    )
    for idx in range(13, 71):
        tmpl = archetypes[(idx - 13) % len(archetypes)]
        code = tmpl.format(k=(idx * 3) % 19 + 1, m=(idx % 7) + 2, d=(idx % 5) + 3)
        base.append((f"op{idx:02d}_synth_basis_v53", code))
    return tuple(base)


def load_unified_78_operator_corpus_v55() -> Tuple[Tuple[Tuple[str, str], ...], str]:
    base_source = "fallback_70"
    try:
        from alplab_vendi_ast_synth.joint_multicolor_dag_stratified_e_v53 import OPERATOR_CORPUS_70_V53
        base_70 = [(str(nm), str(src)) for nm, src in OPERATOR_CORPUS_70_V53]
        base_source = "canonical_OPERATOR_CORPUS_70_V53"
    except ImportError:
        base_70 = list(_synthesize_fallback_base70_v55())
    assert len(base_70) == 70
    merged = tuple(base_70 + list(OPERATORS_LCA_71_74_V55) + list(OPERATORS_SUBSET_MEET_75_78_V55))
    assert len(merged) == 78 and len({nm for nm, _ in merged}) == 78
    for _, src in merged:
        assert_kural3_zero_chr36_v55(src)
    return merged, base_source


OPERATOR_CORPUS_78_V55, CORPUS_BASE_ORIGIN_V55 = load_unified_78_operator_corpus_v55()
