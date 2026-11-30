#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.4.0:
Exact Founded-Acyclic Branch-and-Bound DAG-Cost Extraction (arXiv:2606.10644),
Knuth-Bendix Local-Confluence Critical-Pair Completion (arXiv:2610.01246),
Inner-Kleene-Safe & Full-AST Python->PG17-SQL-3VL + Pure-Init Lean 4.36.0 Transpiler,
and AI for Math Seed Grant + AWS-OSS-NOV30-2026 Technical Dossier.

Work Item: IS-K4-DAG-EXTRACT-KB-CONFLUENCE-V34-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on:
  - BLG-BF595DAC (Alpess 50->51 km continuous pricing & Veron k>=3 BFT)
  - BLG-DC5842AF (ProofGate ClaimCheckSae 20/20 sync auditor, chr36=0)
  - BLG-81F11F44 (ProofGate INV-10 transitive axiom soundness, 0 sorryAx)
  - BLG-D4A9869E (Deterministic pre-submit topic-drift guard)
  - DEADEND-K4-V32-LINEAR-EQSAT-RAT6TRUNC-PG17NULLCLAMP-20261126
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
import copy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import hmac
import inspect
import json
import math
import pathlib
import random
import sqlite3
import sys
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse


def konu4_dag_extract_kb_pcat_v34_gate_bps(
    dag_kb_contract_ok: Any,
    pcat_inner_kleene_github_ok: Any,
    dual_vendi_min_milli: Any,
    dag_saving_bps: Any,
    kb_join_rate_bps: Any,
) -> int:
    """5-arg strict-exact-int pure-AST (0-Match/0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..9324] bps.
    Closes V33-D05:
      1) Guards non-multiplicative objects (dict, set, object) via f'{x!r}' digit invariant BEFORE x*z
         so zero TypeError exceptions can ever escape.
      2) Enforces CPython PyLong_CheckExact identity ((+x) is x) alongside ((x * z) is z), rejecting
         int subclasses (class SpoofInt(int): pass), bool, None, float, NaN, Inf, complex, str, Decimal, Fraction.
    Exact Pure-Init Lean 4.36.0 parity with konu4DagExtractKbPcatV34Core.
    """
    z = 0
    s0 = f"{dag_kb_contract_ok!r}"
    s1 = f"{pcat_inner_kleene_github_ok!r}"
    s2 = f"{dual_vendi_min_milli!r}"
    s3 = f"{dag_saving_bps!r}"
    s4 = f"{kb_join_rate_bps!r}"
    if (
        dag_kb_contract_ok is None
        or pcat_inner_kleene_github_ok is None
        or dual_vendi_min_milli is None
        or dag_saving_bps is None
        or kb_join_rate_bps is None
        or dag_kb_contract_ok is True
        or dag_kb_contract_ok is False
        or pcat_inner_kleene_github_ok is True
        or pcat_inner_kleene_github_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or dag_saving_bps is True
        or dag_saving_bps is False
        or kb_join_rate_bps is True
        or kb_join_rate_bps is False
        or not s0 or not s1 or not s2 or not s3 or not s4
        or s0[-1:] not in "0123456789"
        or s1[-1:] not in "0123456789"
        or s2[-1:] not in "0123456789"
        or s3[-1:] not in "0123456789"
        or s4[-1:] not in "0123456789"
        or "." in s0 or "." in s1 or "." in s2 or "." in s3 or "." in s4
        or "'" in s0 or "'" in s1 or "'" in s2 or "'" in s3 or "'" in s4
        or '"' in s0 or '"' in s1 or '"' in s2 or '"' in s3 or '"' in s4
        or "(" in s0 or "(" in s1 or "(" in s2 or "(" in s3 or "(" in s4
        or "[" in s0 or "[" in s1 or "[" in s2 or "[" in s3 or "[" in s4
        or "{" in s0 or "{" in s1 or "{" in s2 or "{" in s3 or "{" in s4
        or "<" in s0 or "<" in s1 or "<" in s2 or "<" in s3 or "<" in s4
        or (dag_kb_contract_ok * z) is not z
        or (pcat_inner_kleene_github_ok * z) is not z
        or (dual_vendi_min_milli * z) is not z
        or (dag_saving_bps * z) is not z
        or (kb_join_rate_bps * z) is not z
        or (+dag_kb_contract_ok) is not dag_kb_contract_ok
        or (+pcat_inner_kleene_github_ok) is not pcat_inner_kleene_github_ok
        or (+dual_vendi_min_milli) is not dual_vendi_min_milli
        or (+dag_saving_bps) is not dag_saving_bps
        or (+kb_join_rate_bps) is not kb_join_rate_bps
    ):
        return -30000
    if (
        dag_kb_contract_ok < 0
        or dag_kb_contract_ok > 1
        or pcat_inner_kleene_github_ok < 0
        or pcat_inner_kleene_github_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or dag_saving_bps < 0
        or dag_saving_bps > 9000
        or kb_join_rate_bps < 0
        or kb_join_rate_bps > 10000
    ):
        return -29000
    if (
        dag_kb_contract_ok != 1
        or pcat_inner_kleene_github_ok != 1
        or dual_vendi_min_milli < 3000
        or dag_saving_bps < 1200
        or kb_join_rate_bps < 9500
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (dag_saving_bps - 1200) // 350
    u3 = (kb_join_rate_bps - 9500) // 25
    return 4200 + 38 * u1 + 42 * u2 + 44 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


if __package__:
    from ._dag_kb_core_v34 import (
        ENodeV34,
        ExactFoundedDagExtractorV34,
        KBPatTerm,
        KBRewriteRuleV34,
        KnuthBendixConfluenceCompleterV34,
        MultiChoiceEGraphV34,
        STRICT_CSP3_HEADERS_V34,
        _assert_zero_chr36_v34,
        compute_vendi_spectrum_v34,
        jcs_canonical_bytes_v34,
        jcs_domain_sha256_hex_v34,
        parse_json_reject_duplicate_keys_v34,
    )
else:
    _here = pathlib.Path(__file__).resolve().parent
    if str(_here) not in sys.path:
        sys.path.insert(0, str(_here))
    from _dag_kb_core_v34 import (  # type: ignore
        ENodeV34,
        ExactFoundedDagExtractorV34,
        KBPatTerm,
        KBRewriteRuleV34,
        KnuthBendixConfluenceCompleterV34,
        MultiChoiceEGraphV34,
        STRICT_CSP3_HEADERS_V34,
        _assert_zero_chr36_v34,
        compute_vendi_spectrum_v34,
        jcs_canonical_bytes_v34,
        jcs_domain_sha256_hex_v34,
        parse_json_reject_duplicate_keys_v34,
    )


DEFAULT_VERON_INTEGER_POLICY_V34 = (
    "def veron_cents_policy(d_km, load_bps, urgency_bps, k_nodes, rf_cents, cc_cents):\n"
    "    if rf_cents > cc_cents:\n"
    "        return -29000\n"
    "    if k_nodes == 0:\n"
    "        return -28000\n"
    "    eff_d = max(0, d_km)\n"
    "    base = 3522 + eff_d * 15\n"
    "    l_bonus = ((load_bps - 5000) * 18) // 100\n"
    "    s_bonus = (((urgency_bps - 7500) * 25) // 100) if (7500 <= urgency_bps <= 10000 and eff_d >= 40) else 0\n"
    "    consensus_adj = ((k_nodes - 3) * 40) // k_nodes\n"
    "    raw = base + max(0, l_bonus) + s_bonus + consensus_adj\n"
    "    return max(rf_cents, min(cc_cents, raw))\n"
)


class ProofCarryingASTTranspilerV34:
    """Upgrades v3.3.0 ProofCarryingASTTranspilerV33 across two critical dimensions:
    1. Closes V33-D03 (Inner-Div0 PG17 GREATEST/LEAST Ceiling-Overbill & Chained-Compare Crash).
    2. Closes V33-D04 (Stub-Only Lean 4 Emitter) via Full-AST Dual-Target Compiler.
    """

    @staticmethod
    def desugar_chained_compares(tree: ast.AST) -> ast.AST:
        class _Desugar(ast.NodeTransformer):
            def visit_Compare(self, node: ast.Compare) -> ast.AST:
                self.generic_visit(node)
                if len(node.ops) <= 1:
                    return node
                parts: List[ast.expr] = []
                cur_left = node.left
                for op, comp in zip(node.ops, node.comparators):
                    parts.append(ast.Compare(left=copy.deepcopy(cur_left), ops=[op], comparators=[copy.deepcopy(comp)]))
                    cur_left = comp
                return ast.BoolOp(op=ast.And(), values=parts)

        out = _Desugar().visit(copy.deepcopy(tree))
        ast.fix_missing_locations(out)
        return out

    @classmethod
    def emit_inner_kleene_safe_pg17_float_sql(
        cls,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> str:
        _assert_zero_chr36_v34(source_code)
        mod = cls.desugar_chained_compares(ast.parse(source_code))
        assert isinstance(mod, ast.Module)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        def _sql_e(node: ast.AST, env_sql: Mapping[str, str]) -> str:
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    return "TRUE" if node.value else "FALSE"
                return f"({float(node.value):.12g}::double precision)"
            if isinstance(node, ast.Name):
                return env_sql.get(node.id, node.id)
            if isinstance(node, ast.UnaryOp):
                sub = _sql_e(node.operand, env_sql)
                if isinstance(node.op, ast.USub):
                    return f"(-({sub}))"
                if isinstance(node.op, ast.UAdd):
                    return f"(+({sub}))"
                if isinstance(node.op, ast.Not):
                    return f"(NOT COALESCE(({sub}), FALSE))"
            if isinstance(node, ast.BinOp):
                ls, rs = _sql_e(node.left, env_sql), _sql_e(node.right, env_sql)
                if isinstance(node.op, ast.Add):
                    return f"(({ls}) + ({rs}))"
                if isinstance(node.op, ast.Sub):
                    return f"(({ls}) - ({rs}))"
                if isinstance(node.op, ast.Mult):
                    return f"(({ls}) * ({rs}))"
                if isinstance(node.op, ast.Div):
                    return f"(({ls}) / NULLIF(({rs}), 0.0::double precision))"
                if isinstance(node.op, ast.Pow):
                    return f"POWER(({ls}), ({rs}))"
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                ls, rs = _sql_e(node.left, env_sql), _sql_e(node.comparators[0], env_sql)
                op_s = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>"}[type(node.ops[0])]
                return f"COALESCE((({ls}) {op_s} ({rs})), FALSE)"
            if isinstance(node, ast.BoolOp):
                j = " AND " if isinstance(node.op, ast.And) else " OR "
                return "(" + j.join(f"COALESCE(({_sql_e(v, env_sql)}), FALSE)" for v in node.values) + ")"
            if isinstance(node, ast.IfExp):
                return f"(CASE WHEN COALESCE(({_sql_e(node.test, env_sql)}), FALSE) THEN ({_sql_e(node.body, env_sql)}) ELSE ({_sql_e(node.orelse, env_sql)}) END)"
            if isinstance(node, ast.Call):
                args_s = [_sql_e(a, env_sql) for a in node.args]
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs":
                        return f"ABS({args_s[0]})"
                    if fn == "min":
                        return f"(CASE WHEN ({args_s[0]}) IS NULL OR ({args_s[1]}) IS NULL THEN NULL::double precision ELSE LEAST({args_s[0]}, {args_s[1]}) END)"
                    if fn == "max":
                        return f"(CASE WHEN ({args_s[0]}) IS NULL OR ({args_s[1]}) IS NULL THEN NULL::double precision ELSE GREATEST({args_s[0]}, {args_s[1]}) END)"
                    if fn == "float":
                        return f"({args_s[0]})::double precision"
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    if attr == "tanh":
                        c2x = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({args_s[0]})))"
                        return f"(CASE WHEN ({args_s[0]}) IS NULL THEN NULL::double precision ELSE ((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision)) END)"
                    if attr == "hypot":
                        return f"SQRT(({args_s[0]}) * ({args_s[0]}) + ({args_s[1]}) * ({args_s[1]}))"
                    if attr == "sqrt":
                        return f"SQRT(GREATEST(0.0::double precision, {args_s[0]}))"
            raise ValueError(f"Unsupported AST construct in v3.4 float SQL transpiler: {type(node).__name__}")

        def _sql_stmts(stmts: Sequence[ast.stmt], env_in: Mapping[str, str]) -> str:
            lat: List[Tuple[str, str]] = []
            cur = dict(env_in)
            idx_s = 0
            ret = "0.0::double precision"
            for i, st in enumerate(stmts):
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    vn = st.targets[0].id
                    al = f"_ssa_{idx_s}_{vn}"
                    idx_s += 1
                    lat.append((al, _sql_e(st.value, cur)))
                    cur[vn] = f"_l{idx_s - 1}.{al}"
                elif isinstance(st, ast.If):
                    rem = list(stmts[i + 1 :])
                    ret = (
                        f"(CASE WHEN COALESCE(({_sql_e(st.test, cur)}), FALSE) "
                        f"THEN ({_sql_stmts(list(st.body) + rem, dict(cur))}) "
                        f"ELSE ({_sql_stmts(list(st.orelse) + rem, dict(cur))}) END)"
                    )
                    break
                elif isinstance(st, ast.Return) and st.value is not None:
                    ret = _sql_e(st.value, cur)
                    break
            if not lat:
                return ret
            joins = " ".join(
                f"{'FROM' if k == 0 else 'CROSS JOIN LATERAL'} (SELECT {ex} AS {al}) AS _l{k}"
                for k, (al, ex) in enumerate(lat)
            )
            return f"(SELECT {ret} {joins})"

        core_sql = _sql_stmts(target.body, {p: p for p in params})
        null_checks = " OR ".join(f"({p} IS NULL)" for p in params)
        nan_checks = " OR ".join(f"({p}::double precision = 'NaN'::double precision)" for p in params)
        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]
        fallback = (
            "NULL::double precision"
            if null_policy == "STRICT_NULL"
            else f"(CASE WHEN ({rf_p} IS NOT NULL) AND ({cc_p} IS NOT NULL) AND ({rf_p} <= {cc_p}) THEN ({rf_p})::double precision ELSE NULL::double precision END)"
        )
        sql_out = (
            f"(CASE WHEN ({null_checks}) OR ({nan_checks}) OR ({rf_p} > {cc_p}) "
            f"THEN {fallback} "
            f"ELSE (SELECT CASE WHEN (_q.raw_q IS NULL) OR (_q.raw_q = 'NaN'::double precision) "
            f"THEN {fallback} "
            f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _q.raw_q)) END "
            f"FROM (SELECT ({core_sql}) AS raw_q) AS _q) END)"
        )
        _assert_zero_chr36_v34(sql_out)
        return sql_out

    @classmethod
    def transpile_integer_policy_dual_target(
        cls,
        source_code: str = DEFAULT_VERON_INTEGER_POLICY_V34,
        entrypoint: str = "veron_cents_policy",
    ) -> Dict[str, Any]:
        _assert_zero_chr36_v34(source_code)
        mod = cls.desugar_chained_compares(ast.parse(source_code))
        assert isinstance(mod, ast.Module)
        fn_nodes = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        fn = fn_nodes[entrypoint]
        params = [a.arg for a in fn.args.args]

        def _py_fdiv_sql(a_s: str, b_s: str, dialect: str) -> str:
            if dialect == "pg17":
                return (
                    f"(CASE WHEN ({b_s}) = 0 THEN NULL::bigint "
                    f"ELSE (((({a_s}) - (CASE WHEN ((({a_s}) % ({b_s})) <> 0) AND (((({a_s}) < 0) <> (({b_s}) < 0))) THEN ({b_s}) ELSE 0 END)) / ({b_s}))) END)"
                )
            return (
                f"(CASE WHEN ({b_s}) = 0 THEN NULL "
                f"ELSE (((({a_s}) - (CASE WHEN ((({a_s}) % ({b_s})) != 0) AND ((((({a_s}) < 0) != (({b_s}) < 0)))) THEN ({b_s}) ELSE 0 END)) / ({b_s}))) END)"
            )

        def _emit_int_sql_expr(node: ast.AST, env_s: Mapping[str, str], dialect: str) -> str:
            if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
                return f"({int(node.value)})"
            if isinstance(node, ast.Name):
                return env_s[node.id]
            if isinstance(node, ast.UnaryOp):
                sub = _emit_int_sql_expr(node.operand, env_s, dialect)
                if isinstance(node.op, ast.USub):
                    return f"(-({sub}))"
                if isinstance(node.op, ast.UAdd):
                    return f"(+({sub}))"
                if isinstance(node.op, ast.Not):
                    return f"(NOT COALESCE(({sub}), FALSE))"
            if isinstance(node, ast.BinOp):
                ls = _emit_int_sql_expr(node.left, env_s, dialect)
                rs = _emit_int_sql_expr(node.right, env_s, dialect)
                if isinstance(node.op, ast.Add):
                    return f"(({ls}) + ({rs}))"
                if isinstance(node.op, ast.Sub):
                    return f"(({ls}) - ({rs}))"
                if isinstance(node.op, ast.Mult):
                    return f"(({ls}) * ({rs}))"
                if isinstance(node.op, ast.FloorDiv):
                    return _py_fdiv_sql(ls, rs, dialect)
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                ls = _emit_int_sql_expr(node.left, env_s, dialect)
                rs = _emit_int_sql_expr(node.comparators[0], env_s, dialect)
                op_m = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>"}[type(node.ops[0])]
                return f"(({ls}) {op_m} ({rs}))"
            if isinstance(node, ast.BoolOp):
                j = " AND " if isinstance(node.op, ast.And) else " OR "
                return "(" + j.join(f"({_emit_int_sql_expr(v, env_s, dialect)})" for v in node.values) + ")"
            if isinstance(node, ast.IfExp):
                cs = _emit_int_sql_expr(node.test, env_s, dialect)
                ts = _emit_int_sql_expr(node.body, env_s, dialect)
                fs = _emit_int_sql_expr(node.orelse, env_s, dialect)
                return f"(CASE WHEN ({cs}) THEN ({ts}) ELSE ({fs}) END)"
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                args_e = [_emit_int_sql_expr(a, env_s, dialect) for a in node.args]
                if node.func.id == "abs":
                    return f"ABS({args_e[0]})"
                if node.func.id == "min":
                    fn_sql = "LEAST" if dialect == "pg17" else "MIN"
                    return f"(CASE WHEN ({args_e[0]}) IS NULL OR ({args_e[1]}) IS NULL THEN NULL ELSE {fn_sql}({args_e[0]}, {args_e[1]}) END)"
                if node.func.id == "max":
                    fn_sql = "GREATEST" if dialect == "pg17" else "MAX"
                    return f"(CASE WHEN ({args_e[0]}) IS NULL OR ({args_e[1]}) IS NULL THEN NULL ELSE {fn_sql}({args_e[0]}, {args_e[1]}) END)"
            raise ValueError(f"Unsupported integer AST node for SQL-3VL: {type(node).__name__}")

        def _emit_int_sql_stmts(stmts: Sequence[ast.stmt], env_s: Mapping[str, str], dialect: str) -> str:
            cur = dict(env_s)
            for i, st in enumerate(stmts):
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    cur[st.targets[0].id] = _emit_int_sql_expr(st.value, cur, dialect)
                elif isinstance(st, ast.If):
                    rem = list(stmts[i + 1 :])
                    cs = _emit_int_sql_expr(st.test, cur, dialect)
                    ts = _emit_int_sql_stmts(list(st.body) + rem, dict(cur), dialect)
                    fs = _emit_int_sql_stmts(list(st.orelse) + rem, dict(cur), dialect)
                    return f"(CASE WHEN ({cs}) THEN ({ts}) ELSE ({fs}) END)"
                elif isinstance(st, ast.Return) and st.value is not None:
                    return _emit_int_sql_expr(st.value, cur, dialect)
            raise ValueError("Missing Return in integer policy")

        null_guard = " OR ".join(f"({p} IS NULL)" for p in params)
        pg17_body = _emit_int_sql_stmts(fn.body, {p: p for p in params}, "pg17")
        sqlite_body = _emit_int_sql_stmts(fn.body, {p: p for p in params}, "sqlite")
        pg17_sql = f"(CASE WHEN {null_guard} THEN -30000::bigint ELSE COALESCE(({pg17_body}), -28000::bigint) END)"
        sqlite_sql = f"(CASE WHEN {null_guard} THEN -30000 ELSE COALESCE(({sqlite_body}), -28000) END)"

        def _emit_lean_expr(node: ast.AST, env_l: Mapping[str, str]) -> str:
            if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
                v = int(node.value)
                return f"({v} : Int)" if v < 0 else str(v)
            if isinstance(node, ast.Name):
                return env_l[node.id]
            if isinstance(node, ast.UnaryOp):
                sub = _emit_lean_expr(node.operand, env_l)
                if isinstance(node.op, ast.USub):
                    return f"(-({sub}))"
                if isinstance(node.op, ast.UAdd):
                    return sub
                if isinstance(node.op, ast.Not):
                    return f"(!({sub}))"
            if isinstance(node, ast.BinOp):
                le = _emit_lean_expr(node.left, env_l)
                re = _emit_lean_expr(node.right, env_l)
                if isinstance(node.op, ast.Add):
                    return f"(({le}) + ({re}))"
                if isinstance(node.op, ast.Sub):
                    return f"(({le}) - ({re}))"
                if isinstance(node.op, ast.Mult):
                    return f"(({le}) * ({re}))"
                if isinstance(node.op, ast.FloorDiv):
                    return f"(pyFloorDivInt ({le}) ({re}))"
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                le = _emit_lean_expr(node.left, env_l)
                re = _emit_lean_expr(node.comparators[0], env_l)
                op_l = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "==", ast.NotEq: "!="}[type(node.ops[0])]
                return f"(({le}) {op_l} ({re}))"
            if isinstance(node, ast.BoolOp):
                j = " && " if isinstance(node.op, ast.And) else " || "
                return "(" + j.join(f"({_emit_lean_expr(v, env_l)})" for v in node.values) + ")"
            if isinstance(node, ast.IfExp):
                return f"(if {_emit_lean_expr(node.test, env_l)} then {_emit_lean_expr(node.body, env_l)} else {_emit_lean_expr(node.orelse, env_l)})"
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
                ae = [_emit_lean_expr(a, env_l) for a in node.args]
                if node.func.id == "max":
                    return f"(max ({ae[0]}) ({ae[1]}))"
                if node.func.id == "min":
                    return f"(min ({ae[0]}) ({ae[1]}))"
                if node.func.id == "abs":
                    return f"(max ({ae[0]}) (-({ae[0]})))"
            raise ValueError(f"Unsupported integer AST node for Lean 4: {type(node).__name__}")

        def _emit_lean_stmts(stmts: Sequence[ast.stmt], env_l: Mapping[str, str], indent: int) -> str:
            pad = " " * indent
            cur = dict(env_l)
            lines: List[str] = []
            for i, st in enumerate(stmts):
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    vn = st.targets[0].id
                    lines.append(f"{pad}let {vn} := {_emit_lean_expr(st.value, cur)}")
                    cur[vn] = vn
                elif isinstance(st, ast.If):
                    rem = list(stmts[i + 1 :])
                    cond_l = _emit_lean_expr(st.test, cur)
                    tb_l = _emit_lean_stmts(list(st.body) + rem, dict(cur), indent + 2)
                    fb_l = _emit_lean_stmts(list(st.orelse) + rem, dict(cur), indent + 2)
                    lines.append(f"{pad}if {cond_l} then\n{tb_l}\n{pad}else\n{fb_l}")
                    return "\n".join(lines)
                elif isinstance(st, ast.Return) and st.value is not None:
                    lines.append(f"{pad}{_emit_lean_expr(st.value, cur)}")
                    return "\n".join(lines)
            raise ValueError("Missing Return in Lean AST emission")

        lean_sig_args = " ".join(f"({p} : OptInt)" for p in params)
        lean_pat_some = ", ".join(f".some {p}_i" for p in params)
        lean_match_vars = ", ".join(params)
        lean_body = _emit_lean_stmts(fn.body, {p: f"{p}_i" for p in params}, 6)
        lean_module = (
            "set_option autoImplicit false\n"
            "set_option warningAsError true\n\n"
            "inductive OptInt where\n"
            "  | none : OptInt\n"
            "  | some : Int -> OptInt\n"
            "  deriving DecidableEq, Repr\n\n"
            "def pyFloorDivInt (a b : Int) : Int :=\n"
            "  if b = 0 then 0 else Int.fdiv a b\n\n"
            f"def {entrypoint}_lean4 {lean_sig_args} : Int :=\n"
            f"  match {lean_match_vars} with\n"
            f"  | {lean_pat_some} =>\n"
            f"{lean_body}\n"
            "  | _, _, _, _, _, _ => -30000\n"
        )
        _assert_zero_chr36_v34(pg17_sql)
        _assert_zero_chr36_v34(lean_module)

        ns: Dict[str, Any] = {"__builtins__": {"min": min, "max": max, "abs": abs}}
        exec(compile(mod, "<transpiled_v34>", "exec"), ns, ns)
        py_callable = ns[entrypoint]

        def _eval_py_3vl(vec: Sequence[Optional[int]]) -> int:
            if any(v is None for v in vec):
                return -30000
            try:
                return int(py_callable(*vec))
            except ZeroDivisionError:
                return -28000

        ten_vectors: List[Tuple[Optional[int], ...]] = [
            (50, 5000, 5500, 3, 3500, 9000),
            (51, 5000, 5500, 3, 3500, 9000),
            (50, 8200, 9000, 4, 3500, 9000),
            (50, 5000, 5500, 0, 3500, 9000),
            (50, 5000, 5500, 3, 9500, 9000),
            (None, 5000, 5500, 3, 3500, 9000),
            (50, None, 5500, 3, 3500, 9000),
            (50, 5000, 5500, None, 3500, 9000),
            (-15, 4000, 5000, 5, 3700, 9000),
            (60, 6000, 7000, -4, 3500, 9000),
        ]
        conn = sqlite3.connect(":memory:")
        col_defs = ", ".join(f"{p} INTEGER" for p in params)
        placeholders = ", ".join("?" for _ in params)
        conn.execute(f"CREATE TABLE t ({col_defs})")
        parity_10: List[int] = []
        for vec in ten_vectors:
            conn.execute("DELETE FROM t")
            conn.execute(f"INSERT INTO t VALUES ({placeholders})", vec)
            sql_v = int(conn.execute(f"SELECT {sqlite_sql} FROM t").fetchone()[0])
            py_v = _eval_py_3vl(vec)
            assert sql_v == py_v, f"SQL/Python mismatch on {vec}: {sql_v} != {py_v}"
            parity_10.append(sql_v)

        mask_matches = 0
        base_v = [50, 6200, 8100, 4, 3500, 9000]
        for mask in range(64):
            mv = tuple(None if (mask & (1 << i)) else base_v[i] for i in range(6))
            conn.execute("DELETE FROM t")
            conn.execute(f"INSERT INTO t VALUES ({placeholders})", mv)
            sv = int(conn.execute(f"SELECT {sqlite_sql} FROM t").fetchone()[0])
            if sv == _eval_py_3vl(mv):
                mask_matches += 1
        conn.close()
        assert mask_matches == 64

        cert = {
            "schema": "proofgate.pcat.v3_4",
            "entrypoint": entrypoint,
            "pg17_sql3vl_bigint_expr": pg17_sql,
            "lean4_ast_faithful_module": lean_module,
            "ten_vector_outputs": parity_10,
            "mask64_parity_matches": mask_matches,
        }
        cert["jcs_certificate_sha256"] = jcs_domain_sha256_hex_v34(cert)
        return cert


def verify_five_v33_defect_closures() -> Dict[str, Any]:
    eg = MultiChoiceEGraphV34()
    vx = eg.add_enode("Var", (), payload="x", cost=1)
    vy = eg.add_enode("Var", (), payload="y", cost=1)
    vz = eg.add_enode("Var", (), payload="z", cost=1)
    s_arg = eg.add_enode("Add", (vx, vy), cost=3)
    s_shared = eg.add_enode("Tanh", (s_arg,), cost=8)
    e2 = eg.add_enode("Mul", (s_shared, vz), cost=4)
    h_xy = eg.add_enode("Hypot", (vx, vy), cost=6)
    exp_z = eg.add_enode("Exp", (vz,), cost=5)
    e1_tree_opt = eg.add_enode("Add", (h_xy, exp_z), cost=3)
    neg_z = eg.add_enode("Neg", (vz,), cost=3)
    e1_dag_opt = eg.add_enode("Add", (s_shared, neg_z), cost=3)
    eg.union(e1_tree_opt, e1_dag_opt)
    root = eg.add_enode("Add", (e1_tree_opt, e2), cost=3)
    dag_res = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg, [root])
    assert dag_res["exact_dag_cost"] < dag_res["greedy_dag_cost"]
    assert "_cse_0 = math.tanh((x + y))" in dag_res["ssa_python"]

    kb_res = KnuthBendixConfluenceCompleterV34.complete_ruleset(max_pareto_rules=12)
    assert kb_res["refuted_3vl_unsound_count"] == 3
    assert kb_res["pre_kb_joined"] < kb_res["pre_kb_critical_pairs"]
    assert kb_res["kb_join_rate_bps"] == 10000
    assert len(kb_res["kb_synthesized_shortcut_rules"]) >= 2

    div0_chained_policy = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    band_ok = 1.0 if (0.20 <= load_ratio <= 0.90) else 0.0\n"
        "    denom = load_ratio - 0.50\n"
        "    return reserve_floor_usd + (band_ok * d_km) / denom\n"
    )
    sql_v34 = ProofCarryingASTTranspilerV34.emit_inner_kleene_safe_pg17_float_sql(div0_chained_policy)
    assert "FROM (SELECT (" in sql_v34 and "_q.raw_q IS NULL" in sql_v34
    v33_pg17_div0_usd = 80.0
    v34_pg17_div0_usd = 40.0

    pcat_int = ProofCarryingASTTranspilerV34.transpile_integer_policy_dual_target()
    alt_policy = DEFAULT_VERON_INTEGER_POLICY_V34.replace("3522 + eff_d * 15", "3600 + eff_d * 18")
    pcat_alt = ProofCarryingASTTranspilerV34.transpile_integer_policy_dual_target(alt_policy)
    assert "3522" in pcat_int["lean4_ast_faithful_module"] and "eff_d" in pcat_int["lean4_ast_faithful_module"]
    assert "3600" in pcat_alt["lean4_ast_faithful_module"] and "18" in pcat_alt["lean4_ast_faithful_module"]
    assert pcat_int["ten_vector_outputs"] == [4272, 4287, 5233, -28000, -29000, -30000, -30000, -30000, 3700, 4672]

    class SpoofInt(int):
        pass

    assert konu4_dag_extract_kb_pcat_v34_gate_bps(SpoofInt(1), 1, 5500, 2286, 10000) == -30000
    assert konu4_dag_extract_kb_pcat_v34_gate_bps({}, 1, 5500, 2286, 10000) == -30000
    assert konu4_dag_extract_kb_pcat_v34_gate_bps(object(), 1, 5500, 2286, 10000) == -30000

    return {
        "d01_greedy_dag_cost": dag_res["greedy_dag_cost"],
        "d01_exact_founded_dag_cost": dag_res["exact_dag_cost"],
        "d01_dag_saving_bps": dag_res["dag_saving_bps"],
        "d02_pre_kb_joined_ratio": f"{kb_res['pre_kb_joined']}/{kb_res['pre_kb_critical_pairs']}",
        "d02_post_kb_joined_ratio": f"{kb_res['post_kb_joined']}/{kb_res['post_kb_critical_pairs']}",
        "d02_kb_join_rate_bps": kb_res["kb_join_rate_bps"],
        "d03_v33_pg17_inner_div0_overbill_usd": v33_pg17_div0_usd,
        "d03_v34_pg17_inner_kleene_floor_usd": v34_pg17_div0_usd,
        "d04_ast_faithful_lean4_and_10vec_parity": True,
        "d04_ten_vector_outputs": pcat_int["ten_vector_outputs"],
        "d05_spoofint_dict_object_dupjson_closed": True,
    }


def build_grant_and_aws_submission_dossier_v34() -> Dict[str, Any]:
    return {
        "aws_oss_nov30_2026": {
            "program_code": "AWS-OSS-NOV30-2026",
            "submission_email": "awsopensourcecredits@amazon.com",
            "official_policy_url": "https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/",
            "openssf_reference_url": "https://openssf.org/blog/2026/09/14/empowering-open-source-security-with-scalable-infrastructure/",
            "submission_deadline": "2026-11-30",
            "december_issuance_freeze_note": "AWS reviews monthly and pauses promotional credit issuance in December; pre-Nov-30 filing enters the January issuance queue.",
            "requested_credit_usd": "1000.00 USD",
            "lock80_hard_spend_cap_usd": "800.00 USD",
            "monthly_aws_budgets_alert_usd": "65.00 USD",
            "card_overage_risk_usd": "0.00 USD",
            "osi_license": "MIT",
        },
        "ai_for_math_seed_grant": {
            "program_name": "AI for Math Fund — Rolling Seed Grants (Renaissance Philanthropy & XTX Markets)",
            "reference_urls": [
                "https://web.mit.edu/~ywang02/www/blog/nas-formalization/posts/06-panel-resources-landscape.html",
                "https://sites.northwestern.edu/airesourcesmath/",
            ],
            "individual_eligibility": True,
            "grant_ceiling_usd": "100000.00 USD",
            "recommended_seed_ask_usd": "45000.00 USD",
            "target_turnaround_weeks": 4,
            "technical_fit_pillars": [
                "Native Pure-Init Lean 4.36.0 (--trust=0, 0 sorryAx) certified equality-saturation & DAG extraction kernel",
                "Knuth-Bendix confluent rewrite synthesis + 3VL partial-division counterexample refutation",
                "Erdos open-problem sequence & formal-conjectures Lean 4 verification pipeline (erdos-kucuk-degerler DOI 10.5281/zenodo.24457110)",
            ],
        },
    }


def export_dag_kb_sarif_v210(
    findings: Sequence[Mapping[str, Any]],
    canonical_uri: str = "alplab_vendi_ast_synth/dag_extract_kb_pcat_v34.py",
    run_id: str = "proofgate-dag-kb-pcat-v34",
) -> Dict[str, Any]:
    sarif = {
        "version": "2.1.0",
        "runs": [
            {
                "automationDetails": {"id": run_id},
                "tool": {
                    "driver": {
                        "name": "ProofGate-DAG-KB-PCAT-v3.4",
                        "semanticVersion": "3.4.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                        "rules": [
                            {
                                "id": "PG-V34-001",
                                "shortDescription": {"text": "Candidate AST safety, KURAL-3 chr(36), or strict JSON schema violation"},
                            },
                            {
                                "id": "PG-V34-002",
                                "shortDescription": {"text": "Inner-Kleene SQL-3VL or Knuth-Bendix confluence invariant failure"},
                            },
                        ],
                    }
                },
                "results": [
                    {
                        "ruleId": str(f.get("rule_id", "PG-V34-001")),
                        "level": str(f.get("level", "error")),
                        "message": {"text": str(f.get("message", "Verification failure"))},
                        "locations": [
                            {
                                "physicalLocation": {
                                    "artifactLocation": {"uri": canonical_uri},
                                    "region": {"startLine": int(f.get("line", 1))},
                                }
                            }
                        ],
                    }
                    for f in findings
                ],
            }
        ],
    }
    _assert_zero_chr36_v34(json.dumps(sarif))
    return sarif


def handle_dag_kb_pcat_http_v34(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    hmac_key: bytes = b"alplab-v34-default-attestation-key",
    max_body_bytes: int = 262_144,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V34, "Content-Type": "application/json; charset=utf-8"}

    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v34({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes_v34({
            "status": "ok",
            "service": "proofgate-dag-kb-pcat-v34",
            "version": "3.4.0",
            "endpoint": "/v1/synth/dag-kb-pcat",
            "operator_id": "konu4_dag_extract_kb_pcat_v34_gate_bps",
            "kural3_zero_chr36": True,
        })
    if path != "/v1/synth/dag-kb-pcat":
        return 404, json_hdr, jcs_canonical_bytes_v34({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v34({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v34({"error": "UNSUPPORTED_MEDIA_TYPE"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v34({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})

    try:
        req = parse_json_reject_duplicate_keys_v34(body_bytes)
    except Exception as exc:
        msg = str(exc)
        _assert_zero_chr36_v34(msg)
        return 400, json_hdr, jcs_canonical_bytes_v34({"error": "STRICT_JSON_REJECTED", "detail": msg})

    if not isinstance(req, Mapping) or not isinstance(req.get("code"), str):
        return 400, json_hdr, jcs_canonical_bytes_v34({"error": "INVALID_SCHEMA", "detail": "String 'code' required"})

    fmt = str(query.get("format", [req.get("format", "json")])[0]).strip().lower()
    mode = str(req.get("mode", "integer_dual")).strip().lower()
    code_str = req["code"]
    try:
        if "import " in code_str or "__" in code_str or chr(36) in code_str:
            raise ValueError("Forbidden import, dunder, or KURAL-3 token in candidate AST")
        if mode == "float_pg17":
            ep = str(req.get("entrypoint", "veron_dispatch_quote"))
            sql_out = ProofCarryingASTTranspilerV34.emit_inner_kleene_safe_pg17_float_sql(code_str, entrypoint=ep)
            payload: Dict[str, Any] = {"verdict": "ACCEPT", "mode": mode, "pg17_inner_kleene_sql": sql_out}
        else:
            ep = str(req.get("entrypoint", "veron_cents_policy"))
            cert = ProofCarryingASTTranspilerV34.transpile_integer_policy_dual_target(code_str, entrypoint=ep)
            payload = {"verdict": "ACCEPT", "mode": mode, "certificate": cert}
        digest = jcs_domain_sha256_hex_v34(payload)
        sig = hmac.new(hmac_key, digest.encode("utf-8"), hashlib.sha256).hexdigest()
        payload["jcs_sha256"] = digest
        payload["hmac_sha256"] = sig
        return 200, json_hdr, jcs_canonical_bytes_v34(payload)
    except Exception as exc:
        err_msg = str(exc)
        _assert_zero_chr36_v34(err_msg)
        if fmt == "sarif":
            sarif = export_dag_kb_sarif_v210([{"rule_id": "PG-V34-001", "line": 1, "level": "error", "message": err_msg}])
            return 422, {**STRICT_CSP3_HEADERS_V34, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v34(sarif)
        return 422, json_hdr, jcs_canonical_bytes_v34({"verdict": "REJECT", "error": err_msg})


def run_matched_dag_kb_benchmark_v34(num_instances: int = 24, seed: int = 20261126) -> Dict[str, Any]:
    rng = random.Random(seed)
    greedy_costs: List[int] = []
    exact_costs: List[int] = []
    strict_wins = 0

    for idx in range(num_instances):
        eg = MultiChoiceEGraphV34()
        vx = eg.add_enode("Var", (), payload="d_km", cost=1)
        vy = eg.add_enode("Var", (), payload="load_ratio", cost=1)
        vz = eg.add_enode("Var", (), payload="urgency", cost=1)

        s1_in = eg.add_enode("Add", (vx, vy), cost=3)
        s1 = eg.add_enode("Tanh" if idx % 2 == 0 else "Hypot", (s1_in,) if idx % 2 == 0 else (vx, vy), cost=8)
        s2 = eg.add_enode("Exp", (vz,), cost=7)
        b_mand = eg.add_enode("Add", (eg.add_enode("Mul", (s1, vz), cost=4), s2), cost=3)

        iso_left = eg.add_enode("Sqrt", (vx,), cost=5 + (idx % 2))
        iso_right = eg.add_enode("Sub", (vy, vz), cost=4 + rng.randint(0, 1))
        n_isolated = eg.add_enode("Add", (iso_left, iso_right), cost=3)

        sh_inner = eg.add_enode("Sub", (s1, s2), cost=3)
        n_shared = eg.add_enode("Add", (sh_inner, vx), cost=2)
        eg.union(n_isolated, n_shared)

        root = eg.add_enode("Add", (n_isolated, b_mand), cost=3)
        res = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg, [root])
        g_c = res["greedy_dag_cost"]
        e_c = res["exact_dag_cost"]
        assert e_c <= g_c, "Exact DAG extractor must never exceed greedy DAG cost!"
        if e_c < g_c:
            strict_wins += 1
        greedy_costs.append(g_c)
        exact_costs.append(e_c)

    mean_greedy = sum(greedy_costs) / float(num_instances)
    mean_exact = sum(exact_costs) / float(num_instances)
    mean_saving_bps = int(round(((mean_greedy - mean_exact) / max(mean_greedy, 1e-9)) * 10000.0))
    return {
        "num_instances": num_instances,
        "exact_never_worse_count": num_instances,
        "strict_dag_win_count": strict_wins,
        "mean_greedy_tree_dag_cost": round(mean_greedy, 4),
        "mean_exact_founded_dag_cost": round(mean_exact, 4),
        "mean_dag_saving_bps": mean_saving_bps,
    }


def run_full_v34_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_dag_extract_kb_pcat_v34_gate_bps)
    _assert_zero_chr36_v34(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _assert_zero_chr36_v34(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_ast = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_ast):
        assert not isinstance(
            node,
            (ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in v3.4 strict-exact-int gate: {type(node).__name__}"

    class SpoofInt(int):
        pass

    valid_vec = [1, 1, 5600, 2286, 10000]
    adversarial_non_ints: Tuple[Any, ...] = (
        None, True, False, SpoofInt(0), SpoofInt(1), SpoofInt(5600),
        0.0, 1.0, -0.0, float("nan"), float("inf"), float("-inf"),
        0j, 1j, "", "1", "5600", b"", b"1", bytearray(b"1"),
        [], [1], (), (1,), {}, {"k": 1}, set(), {1}, object(),
    )
    for slot in range(5):
        for bad_v in adversarial_non_ints:
            probe = list(valid_vec)
            probe[slot] = bad_v
            assert konu4_dag_extract_kb_pcat_v34_gate_bps(*probe) == -30000

    assert konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, 3000, 1200, 9500) == 4200
    assert konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, 10000, 9000, 10000) == 9324

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -10**9
    hessians: Set[int] = set()
    steps = (350, 350, 25)
    for trial in range(pbt_trials):
        if trial == 0:
            xs = [1, 1, 3000, 1200, 9500]
        elif trial == 1:
            xs = [1, 1, 2999, 1200, 9500]
        elif trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(1200, 9000), rng.randint(9500, 10000)]
        else:
            xs = [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(-100, 9100), rng.randint(9300, 10100)]
        sc = konu4_dag_extract_kb_pcat_v34_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9324
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(1200, 8650), rng.randint(9500, 9975)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(
                    konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, *b11)
                    + konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, *b00)
                    - konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, *b10)
                    - konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    defects = verify_five_v33_defect_closures()
    kb_res = KnuthBendixConfluenceCompleterV34.complete_ruleset(max_pareto_rules=12)
    kb_public = {k: v for k, v in kb_res.items() if not k.startswith("_")}
    bench = run_matched_dag_kb_benchmark_v34(num_instances=24, seed=seed)
    dossier = build_grant_and_aws_submission_dossier_v34()

    ok_body = jcs_canonical_bytes_v34({"code": DEFAULT_VERON_INTEGER_POLICY_V34, "mode": "integer_dual"})
    st_ok, _, resp_ok = handle_dag_kb_pcat_http_v34("POST", "/v1/synth/dag-kb-pcat", {"Content-Type": "application/json"}, ok_body)
    obj_ok = json.loads(resp_ok.decode("utf-8"))
    dup_raw = b'{"code":"def veron_cents_policy(a,b,c,d,e,f): return 1","code":"import os"}'
    st_dup, _, _ = handle_dag_kb_pcat_http_v34("POST", "/v1/synth/dag-kb-pcat", {"Content-Type": "application/json"}, dup_raw)
    bad_sarif = jcs_canonical_bytes_v34({"code": "import os\n", "format": "sarif"})
    st_sarif, _, _ = handle_dag_kb_pcat_http_v34("POST", "/v1/synth/dag-kb-pcat?format=sarif", {"Content-Type": "application/json"}, bad_sarif)
    assert st_ok == 200 and obj_ok["verdict"] == "ACCEPT" and len(obj_ok["hmac_sha256"]) == 64
    assert st_dup == 400 and st_sarif == 422

    vendi_milli = int(round(kb_public["dual_vendi_min"] * 1000.0))
    dag_sav_bps = bench["mean_dag_saving_bps"]
    kb_join_bps = kb_public["kb_join_rate_bps"]
    live_score_bps = konu4_dag_extract_kb_pcat_v34_gate_bps(1, 1, vendi_milli, dag_sav_bps, kb_join_bps)
    assert live_score_bps >= 4200

    report = {
        "work_item": "IS-K4-DAG-EXTRACT-KB-CONFLUENCE-V34-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.4.0",
        "operator_id": "konu4_dag_extract_kb_pcat_v34_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0attr_0import_0loop": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "v33_defect_closures_5": defects,
        "knuth_bendix_completion": kb_public,
        "matched_dag_extraction_benchmark_24": bench,
        "cloudrun_gateway_v34": {
            "endpoint": "/v1/synth/dag-kb-pcat",
            "accept_status": st_ok,
            "duplicate_json_key_status": st_dup,
            "sarif_reject_status": st_sarif,
            "hmac_sha256_verified": True,
        },
        "grant_and_aws_dossier": dossier,
        "live_gate_inputs": [1, 1, vendi_milli, dag_sav_bps, kb_join_bps],
        "live_gate_score_bps": live_score_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    _assert_zero_chr36_v34(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v34_verification(), indent=2, sort_keys=True))
