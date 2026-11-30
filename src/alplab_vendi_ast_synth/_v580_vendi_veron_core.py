#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""v5.8.0 Vendi AST Extractor (12-way Sybil scrub) & Round-Trip Depot TW-DAG Veron Matcher.
Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
from decimal import Decimal, ROUND_HALF_UP
import dis
import hashlib
import json
import itertools
import math
import pathlib
import random
import sys
import types
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._v580_crt_octagon_tracetree_gate import assert_kural3_zero_chr36_v58
from alplab_vendi_ast_synth._v580_crt_octagon_core import MODULE_VERSION_V58, _INF_OCT, _TW_INFEASIBLE, _require_exact_int_v58

def _const_bucket_v58(val: Any) -> str:
    if val is None:
        return "None"
    if type(val) is bool:
        return f"Bool:{int(val)}"
    if type(val) is int:
        if val == 0:
            return "Int:0"
        if val == 1:
            return "Int:1"
        if val < 0:
            return "Int:Neg"
        if val <= 32:
            return f"Int:{val}"
        return "Int:Large"
    if isinstance(val, float):
        if math.isnan(val) or math.isinf(val):
            return "Flt:NonFin"
        return "Flt:0" if val == 0.0 else ("Flt:1" if val == 1.0 else "Flt:Val")
    if isinstance(val, str):
        return "Str"
    return type(val).__name__


class CanonicalAlphaDepth2SliceUnpackExtractorV58:
    _SKIP_CTX = (ast.Load, ast.Store, ast.Del)

    @classmethod
    def _unwrap_trivial_expr(cls, nd: ast.AST) -> ast.AST:
        cur = nd
        while True:
            if (
                isinstance(cur, ast.IfExp)
                and isinstance(cur.test, ast.Constant)
                and type(cur.test.value) is bool
            ):
                cur = cur.body if cur.test.value else cur.orelse
                continue
            if isinstance(cur, ast.BinOp) and isinstance(cur.op, (ast.Add, ast.Sub)):
                if isinstance(cur.right, ast.Constant) and type(cur.right.value) is int and cur.right.value == 0:
                    cur = cur.left
                    continue
                if isinstance(cur.op, ast.Add) and isinstance(cur.left, ast.Constant) and type(cur.left.value) is int and cur.left.value == 0:
                    cur = cur.right
                    continue
            if isinstance(cur, ast.BinOp) and isinstance(cur.op, ast.Mult):
                if isinstance(cur.right, ast.Constant) and type(cur.right.value) is int and cur.right.value == 1:
                    cur = cur.left
                    continue
                if isinstance(cur.left, ast.Constant) and type(cur.left.value) is int and cur.left.value == 1:
                    cur = cur.right
                    continue
            if (
                isinstance(cur, ast.Subscript)
                and isinstance(cur.ctx, ast.Load)
                and isinstance(cur.slice, ast.Slice)
                and cur.slice.lower is None
                and cur.slice.upper is None
                and cur.slice.step is None
            ):
                cur = cur.value
                continue
            break
        return cur

    @classmethod
    def _scrub_stmts(cls, stmts: Sequence[ast.stmt], is_doc_scope: bool) -> List[ast.stmt]:
        out: List[ast.stmt] = []
        for idx, st in enumerate(stmts):
            if (
                is_doc_scope
                and idx == 0
                and isinstance(st, ast.Expr)
                and isinstance(st.value, ast.Constant)
                and isinstance(st.value.value, str)
            ):
                continue
            if isinstance(st, ast.Pass):
                continue
            if isinstance(st, ast.AnnAssign) and st.value is None:
                continue
            if (
                isinstance(st, ast.Expr)
                and isinstance(st.value, ast.NamedExpr)
                and isinstance(st.value.target, ast.Name)
            ):
                tgt = ast.Name(id=st.value.target.id, ctx=ast.Store())
                out.append(ast.Assign(targets=[tgt], value=st.value.value))
                continue
            if (
                isinstance(st, ast.Assign)
                and len(st.targets) == 1
                and isinstance(st.targets[0], (ast.Tuple, ast.List))
                and len(st.targets[0].elts) == 1
                and isinstance(st.targets[0].elts[0], ast.Name)
                and isinstance(st.value, (ast.Tuple, ast.List))
                and len(st.value.elts) == 1
            ):
                tgt = ast.Name(id=st.targets[0].elts[0].id, ctx=ast.Store())
                out.append(ast.Assign(targets=[tgt], value=st.value.elts[0]))
                continue
            if (
                isinstance(st, ast.Match)
                and len(st.cases) == 1
                and isinstance(st.cases[0].pattern, ast.MatchAs)
                and st.cases[0].pattern.pattern is None
                and st.cases[0].guard is None
            ):
                pat = st.cases[0].pattern
                if pat.name is not None:
                    tgt = ast.Name(id=pat.name, ctx=ast.Store())
                    out.append(ast.Assign(targets=[tgt], value=st.subject))
                out.extend(cls._scrub_stmts(st.cases[0].body, is_doc_scope=False))
                continue
            if (
                isinstance(st, ast.Try)
                and not st.finalbody
                and all(isinstance(es, ast.Pass) for es in st.orelse)
                and len(st.handlers) == 1
                and all(isinstance(hs, ast.Pass) for hs in st.handlers[0].body)
                and not any(isinstance(sub, (ast.Call, ast.Raise, ast.FloorDiv, ast.Div, ast.Mod)) for b in st.body for sub in ast.walk(b))
            ):
                out.extend(cls._scrub_stmts(st.body, is_doc_scope=False))
                continue
            out.append(st)
        return out

    @classmethod
    def _collect_scope_env(cls, root: ast.AST, parent_env: Mapping[str, str]) -> Dict[str, str]:
        env: Dict[str, str] = dict(parent_env)
        arg_idx = [0]
        loc_idx = [0]

        def _bind_arg(nm: str) -> None:
            if nm not in env:
                env[nm] = f"ARG_{arg_idx[0]}"
                arg_idx[0] += 1

        def _bind_loc(nm: str) -> None:
            if nm not in env:
                env[nm] = f"LOC_{loc_idx[0]}"
                loc_idx[0] += 1

        if isinstance(root, (ast.FunctionDef, ast.AsyncFunctionDef, ast.Lambda)):
            for a in list(root.args.posonlyargs) + list(root.args.args) + list(root.args.kwonlyargs):
                _bind_arg(a.arg)
            if root.args.vararg is not None:
                _bind_arg(root.args.vararg.arg)
            if root.args.kwarg is not None:
                _bind_arg(root.args.kwarg.arg)

        def _scan_stores(nd: ast.AST) -> None:
            if isinstance(nd, ast.AnnAssign) and nd.value is None:
                return
            if nd is not root and isinstance(
                nd,
                (
                    ast.FunctionDef,
                    ast.AsyncFunctionDef,
                    ast.Lambda,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ):
                if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    _bind_loc(nd.name)
                return
            if isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store):
                _bind_loc(nd.id)
            elif isinstance(nd, ast.MatchAs) and nd.name:
                _bind_loc(nd.name)
            elif isinstance(nd, ast.ExceptHandler) and nd.name:
                _bind_loc(nd.name)
            for ch in ast.iter_child_nodes(nd):
                _scan_stores(ch)

        if isinstance(root, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)):
            for gen in root.generators:
                for sub in ast.walk(gen.target):
                    if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Store):
                        _bind_loc(sub.id)
        _scan_stores(root)
        return env

    @classmethod
    def extract_multiset(cls, source: str, max_depth: int = 2) -> Dict[str, int]:
        assert 0 <= max_depth <= 2
        tree = ast.parse(source)
        counts: Dict[str, int] = {}

        def _visit(raw_nd: ast.AST, cur_env: Mapping[str, str]) -> Tuple[str, str]:
            nd = cls._unwrap_trivial_expr(raw_nd) if isinstance(raw_nd, ast.expr) else raw_nd
            if isinstance(
                nd,
                (
                    ast.Module,
                    ast.FunctionDef,
                    ast.AsyncFunctionDef,
                    ast.Lambda,
                    ast.ListComp,
                    ast.SetComp,
                    ast.DictComp,
                    ast.GeneratorExp,
                ),
            ):
                active_env = cls._collect_scope_env(nd, cur_env)
            else:
                active_env = cur_env

            if isinstance(nd, ast.AnnAssign) and nd.value is not None:
                t_c0, t_c1 = _visit(nd.target, active_env)
                v_c0, v_c1 = _visit(nd.value, active_env)
                lbl = "Bind1"
                child_d0 = [f"target={t_c0}", f"value={v_c0}"]
                child_d1 = [f"target={t_c1}", f"value={v_c1}"]
            elif isinstance(nd, ast.Assign) and len(nd.targets) == 1:
                t_c0, t_c1 = _visit(nd.targets[0], active_env)
                v_c0, v_c1 = _visit(nd.value, active_env)
                lbl = "Bind1"
                child_d0 = [f"target={t_c0}", f"value={v_c0}"]
                child_d1 = [f"target={t_c1}", f"value={v_c1}"]
            elif isinstance(nd, ast.NamedExpr):
                t_c0, t_c1 = _visit(nd.target, active_env)
                v_c0, v_c1 = _visit(nd.value, active_env)
                lbl = "Bind1"
                child_d0 = [f"target={t_c0}", f"value={v_c0}"]
                child_d1 = [f"target={t_c1}", f"value={v_c1}"]
            else:
                if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    lbl = "FnDef"
                elif isinstance(nd, ast.Name):
                    lbl = f"Name:{active_env.get(nd.id, 'GBL_' + nd.id)}"
                elif isinstance(nd, ast.arg):
                    lbl = f"Arg:{active_env.get(nd.arg, nd.arg)}"
                elif isinstance(nd, ast.Constant):
                    lbl = f"Const:{_const_bucket_v58(nd.value)}"
                elif isinstance(nd, ast.Attribute):
                    lbl = f"Attr:{nd.attr}"
                elif isinstance(nd, ast.BinOp):
                    lbl = f"BinOp:{type(nd.op).__name__}"
                elif isinstance(nd, ast.AugAssign):
                    lbl = f"AugAssign:{type(nd.op).__name__}"
                elif isinstance(nd, ast.UnaryOp):
                    lbl = f"UnaryOp:{type(nd.op).__name__}"
                elif isinstance(nd, ast.BoolOp):
                    lbl = f"BoolOp:{type(nd.op).__name__}"
                elif isinstance(nd, ast.Compare):
                    lbl = f"Compare:{','.join(type(op).__name__ for op in nd.ops)}"
                else:
                    lbl = type(nd).__name__

                child_d0 = []
                child_d1 = []
                is_doc = isinstance(nd, (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
                for f_nm, f_val in ast.iter_fields(nd):
                    if isinstance(nd, (ast.BinOp, ast.AugAssign, ast.UnaryOp, ast.BoolOp)) and f_nm == "op":
                        continue
                    if isinstance(nd, ast.Compare) and f_nm == "ops":
                        continue
                    if isinstance(nd, ast.Name) and f_nm == "ctx":
                        continue
                    if isinstance(nd, ast.arg) and f_nm == "annotation":
                        continue
                    if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)) and f_nm == "returns":
                        continue
                    if isinstance(f_val, list):
                        if all(isinstance(x, ast.stmt) for x in f_val):
                            items: Sequence[ast.AST] = cls._scrub_stmts(
                                f_val, is_doc_scope=(is_doc and f_nm == "body")
                            )
                        else:
                            items = [x for x in f_val if isinstance(x, ast.AST) and not isinstance(x, cls._SKIP_CTX)]
                        for it in items:
                            c0, c1 = _visit(it, active_env)
                            child_d0.append(f"{f_nm}={c0}")
                            child_d1.append(f"{f_nm}={c1}")
                    elif isinstance(f_val, ast.AST) and not isinstance(f_val, cls._SKIP_CTX):
                        c0, c1 = _visit(f_val, active_env)
                        child_d0.append(f"{f_nm}={c0}")
                        child_d1.append(f"{f_nm}={c1}")

            s0 = f"D0:{lbl}"
            counts[s0] = counts.get(s0, 0) + 1
            if max_depth >= 1 and child_d0:
                s1 = f"D1:{lbl}({';'.join(child_d0)})"
                counts[s1] = counts.get(s1, 0) + 1
            if max_depth >= 2 and child_d1:
                s2 = f"D2:{lbl}({';'.join(child_d1)})"
                counts[s2] = counts.get(s2, 0) + 1
            d1_compact = f"{lbl}[{','.join(child_d0)}]" if child_d0 else lbl
            return lbl, d1_compact

        _visit(tree, {})
        return counts

    @staticmethod
    def ruzicka_minmax_kernel(ma: Mapping[str, int], mb: Mapping[str, int]) -> float:
        keys = set(ma.keys()) | set(mb.keys())
        if not keys:
            return 1.0
        inter = 0
        union = 0
        for k in keys:
            va = ma.get(k, 0)
            vb = mb.get(k, 0)
            if va <= vb:
                inter += va
                union += vb
            else:
                inter += vb
                union += va
        return float(inter) / float(union) if union > 0 else 1.0

    @staticmethod
    def extract_bytecode_vec(src: str) -> Tuple[Dict[str, float], float]:
        co = compile(src, "<v58_bc>", "exec")
        bag: Dict[str, float] = {}
        fn_codes = [cv for cv in co.co_consts if isinstance(cv, types.CodeType)]
        roots = fn_codes if fn_codes else [co]

        def _walk_co(c_obj: types.CodeType) -> None:
            for ins in dis.get_instructions(c_obj):
                if ins.opname in ("RESUME", "CACHE", "NOP", "COPY_FREE_VARS"):
                    continue
                bag[ins.opname] = bag.get(ins.opname, 0.0) + 1.0
            for cv in c_obj.co_consts:
                if isinstance(cv, types.CodeType):
                    _walk_co(cv)

        for r_co in roots:
            _walk_co(r_co)
        norm_sq = sum(v * v for v in bag.values())
        return bag, math.sqrt(norm_sq)

    @staticmethod
    def bytecode_vec_cosine(
        vec_a: Tuple[Dict[str, float], float],
        vec_b: Tuple[Dict[str, float], float],
    ) -> float:
        ba, na = vec_a
        bb, nb = vec_b
        if na <= 0.0 or nb <= 0.0:
            return 1.0 if (na <= 0.0 and nb <= 0.0) else 0.0
        dot = sum(v * bb.get(k, 0.0) for k, v in ba.items())
        return max(0.0, min(1.0, dot / (na * nb)))


def _cyclic_signed_jacobi_v58(mat: Sequence[Sequence[float]], max_sweeps: int = 12) -> Tuple[List[float], float]:
    n = len(mat)
    if n == 0:
        return [], 0.0
    if n == 1:
        return [float(mat[0][0])], 0.0
    a = [list(map(float, row)) for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            ap = a[p]
            for q in range(p + 1, n):
                apq = ap[q]
                abs_apq = abs(apq)
                if abs_apq > max_off:
                    max_off = abs_apq
                if abs_apq < 1e-15:
                    continue
                diff = a[q][q] - ap[p]
                phi = diff / (2.0 * apq)
                t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                tau = s / (1.0 + c)
                ap[q] = 0.0
                a[q][p] = 0.0
                ap[p] -= t * apq
                a[q][q] += t * apq
                aq = a[q]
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
        if max_off < 1e-14:
            break
    off_frob = math.sqrt(sum(a[i][j] * a[i][j] for i in range(n) for j in range(n) if i != j))
    return sorted([a[i][i] for i in range(n)], reverse=True), off_frob


def compute_v580_diversity_summary(
    snippets: Sequence[str],
    w_struct_bps: int = 18000,
) -> Dict[str, Any]:
    w_i = _require_exact_int_v58(w_struct_bps, "w_struct_bps")
    if not (0 <= w_i <= 24000):
        raise ValueError("w_struct_bps must be in [0, 24000]")
    n = len(snippets)
    if n == 0:
        raise ValueError("snippets must be non-empty")
    for s in snippets:
        assert_kural3_zero_chr36_v58(s)

    w_s = float(w_i) / 24000.0
    w_b = 1.0 - w_s
    ms_list = [CanonicalAlphaDepth2SliceUnpackExtractorV58.extract_multiset(s, max_depth=2) for s in snippets]
    bc_vecs = [CanonicalAlphaDepth2SliceUnpackExtractorV58.extract_bytecode_vec(s) for s in snippets]
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        for j in range(i + 1, n):
            k_st = CanonicalAlphaDepth2SliceUnpackExtractorV58.ruzicka_minmax_kernel(ms_list[i], ms_list[j])
            k_bc = CanonicalAlphaDepth2SliceUnpackExtractorV58.bytecode_vec_cosine(bc_vecs[i], bc_vecs[j])
            gram[i][j] = gram[j][i] = w_s * k_st + w_b * k_bc

    frob_sq = sum(gram[i][j] * gram[i][j] for i in range(n) for j in range(n))
    vs2 = (float(n * n) / frob_sq) if frob_sq > 0.0 else 0.0
    scaled = [[gram[i][j] / float(n) for j in range(n)] for i in range(n)]
    eigs, off_frob = _cyclic_signed_jacobi_v58(scaled)
    min_eig = min(eigs)
    assert min_eig >= -1e-11 and off_frob < 1e-12
    vs_half = (sum(math.sqrt(max(0.0, ev)) for ev in eigs)) ** 2
    vs1 = math.exp(-sum(ev * math.log(ev) for ev in eigs if ev > 1e-15))
    vs_inf = (1.0 / eigs[0]) if eigs[0] > 0.0 else 0.0

    out: Dict[str, Any] = {
        "version": MODULE_VERSION_V58,
        "n_candidates": n,
        "w_struct_bps": w_i,
        "vs_half": round(vs_half, 6),
        "vs1_dual": round(vs1, 6),
        "vs2_structural": round(vs2, 6),
        "vs_inf_sybil": round(vs_inf, 6),
        "min_unclamped_raw_eig": round(min_eig * float(n), 6),
        "clone_suppressed_at_one": (
            abs(vs1 - 1.0) < 1e-9 and abs(vs2 - 1.0) < 1e-9 and abs(vs_inf - 1.0) < 1e-9
        ),
        "marginal_cost_usd": 0.0,
        "currency": "USD",
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v58(canon)
    out["sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return out


class RoundTripDepotTwDagVeronMatcherV58:
    @staticmethod
    def compute_cmr_833_sdr_cap_hundredths(gross_loss_hundredths_sdr: int, weight_kg: int) -> int:
        g = _require_exact_int_v58(gross_loss_hundredths_sdr, "gross_loss_hundredths_sdr")
        w = _require_exact_int_v58(weight_kg, "weight_kg")
        if g < 0 or w < 0:
            raise ValueError("CMR parameters must be non-negative")
        cap = 833 * w
        return g if g <= cap else cap

    @staticmethod
    def audit_split_leg_subadditivity_cents(
        base_cents: int,
        rate_cents_per_km: int,
        included_km: int,
    ) -> Dict[str, Any]:
        b = _require_exact_int_v58(base_cents, "base_cents")
        r = _require_exact_int_v58(rate_cents_per_km, "rate_cents_per_km")
        d_inc = _require_exact_int_v58(included_km, "included_km")
        if b < 0 or r < 0 or d_inc < 0:
            raise ValueError("Tariff parameters must be non-negative")
        r_times_d = r * d_inc
        gap = max(0, r_times_d - b)
        return {
            "split_leg_arbitrage_free": b >= r_times_d,
            "base_cents": b,
            "rate_times_included_cents": r_times_d,
            "arbitrage_gap_cents": gap,
            "arbitrage_gap_usd": f"{gap / 100:.2f} USD",
            "remediated_min_base_cents": r_times_d,
        }

    @staticmethod
    def build_roundtrip_depot_tw_matrix(
        release_mins: Sequence[int],
        outbound_mins: Sequence[Sequence[int]],
        service_mins: Sequence[int],
        return_mins: Sequence[Sequence[int]],
        depot_close_mins: Sequence[int],
        base_costs_cents: Sequence[Sequence[int]],
        corridor_windows: Sequence[Tuple[int, int]],
        wait_cost_per_min_cents: int = 10,
        service_cost_per_min_cents: int = 11,
    ) -> List[List[int]]:
        n = len(release_mins)
        if n == 0 or len(corridor_windows) != n or len(service_mins) != n or len(depot_close_mins) != n:
            raise ValueError("Dimensions of round-trip TW-DAG inputs must match and be non-empty")
        w_rate = _require_exact_int_v58(wait_cost_per_min_cents, "wait_cost_per_min_cents")
        s_rate = _require_exact_int_v58(service_cost_per_min_cents, "service_cost_per_min_cents")
        mat: List[List[int]] = []
        for i in range(n):
            rel_i = _require_exact_int_v58(release_mins[i], "release_min")
            dep_close_i = _require_exact_int_v58(depot_close_mins[i], "depot_close_min")
            row: List[int] = []
            for j in range(n):
                out_ij = _require_exact_int_v58(outbound_mins[i][j], "outbound_min")
                srv_j = _require_exact_int_v58(service_mins[j], "service_min")
                ret_ji = _require_exact_int_v58(return_mins[j][i], "return_min")
                bc_ij = _require_exact_int_v58(base_costs_cents[i][j], "base_cost_cents")
                open_j = _require_exact_int_v58(corridor_windows[j][0], "open_min")
                close_j = _require_exact_int_v58(corridor_windows[j][1], "close_min")
                arrival = rel_i + out_ij
                if arrival > close_j:
                    row.append(_TW_INFEASIBLE)
                    continue
                start_srv = open_j if arrival < open_j else arrival
                depot_return = start_srv + srv_j + ret_ji
                if depot_return > dep_close_i:
                    row.append(_TW_INFEASIBLE)
                else:
                    wait_slack = max(0, open_j - arrival)
                    row.append(bc_ij + w_rate * wait_slack + s_rate * srv_j)
            mat.append(row)
        return mat

    @staticmethod
    def solve_min_cost_assignment_exact(cost_matrix: Sequence[Sequence[int]]) -> Dict[str, Any]:
        n = len(cost_matrix)
        if n == 0 or any(len(r) != n for r in cost_matrix):
            raise ValueError("cost_matrix must be non-empty square matrix")
        for r in cost_matrix:
            for val in r:
                _require_exact_int_v58(val, "cost_cell")

        u = [0] * (n + 1)
        v = [0] * (n + 1)
        p = [0] * (n + 1)
        way = [0] * (n + 1)

        for i in range(1, n + 1):
            p[0] = i
            j0 = 0
            minv = [_INF_OCT] * (n + 1)
            used = [False] * (n + 1)
            while True:
                used[j0] = True
                i0 = p[j0]
                delta = _INF_OCT
                j1 = 0
                for j in range(1, n + 1):
                    if not used[j]:
                        cur = cost_matrix[i0 - 1][j - 1] - u[i0] - v[j]
                        if cur < minv[j]:
                            minv[j] = cur
                            way[j] = j0
                        if minv[j] < delta:
                            delta = minv[j]
                            j1 = j
                for j in range(n + 1):
                    if used[j]:
                        u[p[j]] += delta
                        v[j] -= delta
                    else:
                        minv[j] -= delta
                j0 = j1
                if p[j0] == 0:
                    break
            while True:
                j1 = way[j0]
                p[j0] = p[j1]
                j0 = j1
                if j0 == 0:
                    break

        assignment = [-1] * n
        for j in range(1, n + 1):
            if p[j] > 0:
                assignment[p[j] - 1] = j - 1

        total_cost = sum(cost_matrix[i][assignment[i]] for i in range(n))
        row_pot = [u[i] for i in range(1, n + 1)]
        col_pot = [v[j] for j in range(1, n + 1)]
        dual_sum = sum(row_pot) + sum(col_pot)
        dual_feasible = all(
            row_pot[i] + col_pot[j] <= cost_matrix[i][j] for i in range(n) for j in range(n)
        )
        assert dual_feasible and dual_sum == total_cost
        tw_all_feasible = all(cost_matrix[i][assignment[i]] < _TW_INFEASIBLE for i in range(n))
        return {
            "assignment": assignment,
            "min_cost_cents": total_cost,
            "dual_lower_bound_cents": dual_sum,
            "dual_feasible_certified": dual_feasible,
            "tw_all_corridors_feasible": tw_all_feasible,
            "row_potentials": row_pot,
            "col_potentials": col_pot,
        }

    @classmethod
    def run_roundtrip_tw_dag_veron_benchmark_v58(cls, seed: int = 20261128) -> Dict[str, Any]:
        release_mins = [80, 140, 135, 110]
        outbound_mins = [
            [40, 45, 90, 95],
            [35, 55, 40, 45],
            [45, 40, 60, 45],
            [60, 55, 50, 65],
        ]
        service_mins = [10, 10, 10, 10]
        return_mins = [
            [35, 40, 45, 50],
            [40, 45, 40, 45],
            [50, 45, 55, 40],
            [55, 50, 45, 50],
        ]
        depot_close_mins = [260, 260, 260, 260]
        corridor_windows = [(120, 200), (125, 180), (160, 185), (180, 220)]
        base_costs = [
            [1200, 1500, 4800, 5200],
            [1400, 1300, 4400, 4900],
            [3900, 4100, 1700, 2100],
            [4200, 4500, 1800, 2300],
        ]
        rt_mat = cls.build_roundtrip_depot_tw_matrix(
            release_mins,
            outbound_mins,
            service_mins,
            return_mins,
            depot_close_mins,
            base_costs,
            corridor_windows,
            wait_cost_per_min_cents=0,
            service_cost_per_min_cents=11,
        )
        expected_lean_mat = [
            [1310, 1610, 4910, 5310],
            [1510, 1000000, 4510, 5010],
            [4010, 4210, 1000000, 2210],
            [4310, 4610, 1910, 2410],
        ]
        assert rt_mat == expected_lean_mat

        greedy_used: Set[int] = set()
        greedy_cost = 0
        for i in range(4):
            best_j = min((j for j in range(4) if j not in greedy_used), key=lambda j: rt_mat[i][j])
            greedy_used.add(best_j)
            greedy_cost += rt_mat[i][best_j]

        sol4 = cls.solve_min_cost_assignment_exact(rt_mat)
        bf_min4 = min(
            sum(rt_mat[i][pm[i]] for i in range(4)) for pm in itertools.permutations(range(4))
        )
        assert sol4["min_cost_cents"] == bf_min4 == 7240
        assert sol4["assignment"] == [1, 0, 3, 2]
        assert greedy_cost == 12640

        rng = random.Random(seed)
        oracle_mismatches = 0
        for _ in range(30):
            rels = [rng.randint(60, 120) for _ in range(5)]
            wins = [(rng.randint(100, 145), rng.randint(185, 240)) for _ in range(5)]
            outs = [[rng.randint(25, 85) for _ in range(5)] for _ in range(5)]
            srvs = [rng.randint(8, 18) for _ in range(5)]
            rets = [[rng.randint(25, 75) for _ in range(5)] for _ in range(5)]
            d_cls = [rng.randint(245, 340) for _ in range(5)]
            bases = [[rng.randint(900, 4500) for _ in range(5)] for _ in range(5)]
            m5 = cls.build_roundtrip_depot_tw_matrix(
                rels, outs, srvs, rets, d_cls, bases, wins, wait_cost_per_min_cents=5, service_cost_per_min_cents=10
            )
            sol5 = cls.solve_min_cost_assignment_exact(m5)
            bf5 = min(sum(m5[i][pm[i]] for i in range(5)) for pm in itertools.permutations(range(5)))
            if sol5["min_cost_cents"] != bf5 or not sol5["dual_feasible_certified"]:
                oracle_mismatches += 1
        assert oracle_mismatches == 0

        arb_live = cls.audit_split_leg_subadditivity_cents(5000, 120, 50)
        arb_remediated = cls.audit_split_leg_subadditivity_cents(6000, 120, 50)
        assert arb_live["split_leg_arbitrage_free"] is False and arb_live["arbitrage_gap_cents"] == 1000
        assert arb_remediated["split_leg_arbitrage_free"] is True and arb_remediated["arbitrage_gap_cents"] == 0

        pg17_strata = (("L1", 18, 18), ("K1", 16, 16), ("K3", 11, 11), ("K2", 9, 9))
        tot_shipments = sum(n50 + n51 for _, n50, n51 in pg17_strata)
        tot_cents = sum(n50 * 5000 + n51 * 5120 for _, n50, n51 in pg17_strata)
        raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
        cents_5025_k3 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
        cmr_capped = cls.compute_cmr_833_sdr_cap_hundredths(250_000, 120)
        assert tot_shipments == 108 and tot_cents == 546480 and cents_5025_k3 == 4276 and cmr_capped == 99960

        return {
            "anatolia_roundtrip_4x4_optimal_cents": sol4["min_cost_cents"],
            "anatolia_roundtrip_4x4_optimal_usd": "72.40 USD",
            "anatolia_roundtrip_4x4_assignment": sol4["assignment"],
            "anatolia_roundtrip_4x4_greedy_cents": greedy_cost,
            "anatolia_roundtrip_4x4_saved_vs_greedy_cents": greedy_cost - sol4["min_cost_cents"],
            "anatolia_roundtrip_4x4_saved_vs_greedy_usd": "54.00 USD",
            "anatolia_roundtrip_4x4_dual_certified": sol4["dual_feasible_certified"],
            "random_5x5_roundtrip_bruteforce_mismatches": oracle_mismatches,
            "split_leg_live_arbitrage_gap_usd": arb_live["arbitrage_gap_usd"],
            "split_leg_remediated_60usd_free": arb_remediated["split_leg_arbitrage_free"],
            "cmr_120kg_cap_hundredths_sdr": cmr_capped,
            "blg_bf595dac_108_shipments_cents": tot_cents,
            "blg_bf595dac_108_shipments_usd": "5464.80 USD",
            "blg_bf595dac_5025km_k3_cents": cents_5025_k3,
            "blg_bf595dac_5025km_k3_usd": "42.76 USD",
        }
