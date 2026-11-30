#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
from __future__ import annotations

"""TVPI + Open/Closed Endpoint Abstract Interpreter and PG17 SQL-3VL Transpiler (v3.7.0)."""
import ast
from fractions import Fraction
import pathlib
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

if __package__:
    from .tvpi_abstract_domain_v37 import (
        AffineTvpiFormV37,
        OVERFLOW_SAFE_CAP_Q,
        OpenClosedRatIntervalV37,
        TvpiExactRatDomainV37,
        assert_zero_chr36_v37,
    )
else:
    _D = str(pathlib.Path(__file__).resolve().parent)
    if _D not in sys.path:
        sys.path.insert(0, _D)
    from tvpi_abstract_domain_v37 import (  # type: ignore[no-redef]
        AffineTvpiFormV37,
        OVERFLOW_SAFE_CAP_Q,
        OpenClosedRatIntervalV37,
        TvpiExactRatDomainV37,
        assert_zero_chr36_v37,
    )

DEFAULT_ALPESS_BFT_PARAM_INTERVALS_V37: Dict[str, OpenClosedRatIntervalV37] = {
    "d_km": OpenClosedRatIntervalV37(Fraction(0), Fraction(5000)),
    "dahil_km": OpenClosedRatIntervalV37(Fraction(0), Fraction(500)),
    "taban_fiyat_usd": OpenClosedRatIntervalV37(Fraction(50), Fraction(5000)),
    "agirlik_kg": OpenClosedRatIntervalV37(Fraction(1), Fraction(50000)),
    "kaset_sayisi_k": OpenClosedRatIntervalV37(Fraction(1), Fraction(32)),
    "n_replicas": OpenClosedRatIntervalV37(Fraction(4), Fraction(64)),
    "f_faults": OpenClosedRatIntervalV37(Fraction(0), Fraction(20)),
    "load_ratio": OpenClosedRatIntervalV37(Fraction(0), Fraction(1)),
    "urgency": OpenClosedRatIntervalV37(Fraction(0), Fraction(1)),
    "volatility": OpenClosedRatIntervalV37(Fraction(-5), Fraction(5)),
    "reserve_floor_usd": OpenClosedRatIntervalV37(Fraction(10), Fraction(4000)),
    "ceiling_cap_usd": OpenClosedRatIntervalV37(Fraction(35), Fraction(10000)),
}

DEFAULT_ALPESS_BFT_INT_VARS_V37: Tuple[str, ...] = ("kaset_sayisi_k", "n_replicas", "f_faults")

DEFAULT_ALPESS_BFT_TVPI_INVARIANTS_V37: Tuple[Tuple[Fraction, str, Fraction, str, Fraction], ...] = (
    (Fraction(1), "ceiling_cap_usd", Fraction(-1), "reserve_floor_usd", Fraction(10)),
    (Fraction(1), "ceiling_cap_usd", Fraction(-2), "reserve_floor_usd", Fraction(15)),
    (Fraction(1), "d_km", Fraction(-1), "dahil_km", Fraction(0)),
    (Fraction(5), "taban_fiyat_usd", Fraction(-4), "dahil_km", Fraction(50)),
    (Fraction(1), "n_replicas", Fraction(-3), "f_faults", Fraction(1)),
)

CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37 = (
    "def veron_tvpi_bft_dispatch_quote(\n"
    "    d_km, dahil_km, taban_fiyat_usd, agirlik_kg, kaset_sayisi_k,\n"
    "    n_replicas, f_faults, load_ratio, urgency, volatility,\n"
    "    reserve_floor_usd, ceiling_cap_usd\n"
    "):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    excess_km = d_km - dahil_km\n"
    "    weighted_margin = ceiling_cap_usd - 2.0 * reserve_floor_usd\n"
    "    arb_corridor = 5.0 * taban_fiyat_usd - 4.0 * dahil_km\n"
    "    bft_quorum = n_replicas - 3.0 * f_faults\n"
    "    corridor_unit = (1.20 * excess_km) / span\n"
    "    cushion_root = math.sqrt(span) * 0.01 + math.sqrt(excess_km) * 0.005\n"
    "    surge = 0.5 * (1.0 + math.tanh(excess_km * 0.083333333333))\n"
    "    vol_damped = load_ratio / (1.0 + volatility * volatility)\n"
    "    weight_share = (agirlik_kg / 24000.0) * (urgency / (1.0 + kaset_sayisi_k))\n"
    "    tvpi_tier = excess_km / weighted_margin\n"
    "    arb_bonus = math.sqrt(arb_corridor) * 0.01 + load_ratio / arb_corridor\n"
    "    bft_bonus = urgency / bft_quorum\n"
    "    raw_q = reserve_floor_usd + span * (\n"
    "        0.22 * corridor_unit + 0.12 * cushion_root + 0.18 * surge\n"
    "        + 0.16 * vol_damped + 0.10 * weight_share + 0.08 * tvpi_tier\n"
    "        + 0.07 * arb_bonus + 0.07 * bft_bonus\n"
    "    )\n"
    "    guarded_q = (d_km / (ceiling_cap_usd - reserve_floor_usd)) if (ceiling_cap_usd - reserve_floor_usd < 10.0) else raw_q\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, guarded_q))\n"
)


class UnsupportedAstConstructError(ValueError):
    def __init__(self, node_name: str, line: int) -> None:
        super().__init__(f"Unsupported AST construct '{node_name}' at line {line}")
        self.node_name = node_name
        self.line = line


class RelationalTvpiOpenIvSql3vlTranspilerV37:
    """TVPI + Open/Closed Interval Abstract Interpreter and PostgreSQL 17 SQL-3VL Transpiler."""

    @staticmethod
    def _frac_from_const(v: Any) -> Fraction:
        if isinstance(v, bool):
            return Fraction(1 if v else 0)
        if isinstance(v, int):
            return Fraction(v, 1)
        if isinstance(v, float):
            return Fraction(str(v))
        raise ValueError(f"Unsupported numeric constant: {v!r}")

    @staticmethod
    def add_iv(a: OpenClosedRatIntervalV37, b: OpenClosedRatIntervalV37) -> OpenClosedRatIntervalV37:
        return OpenClosedRatIntervalV37(
            a.lo + b.lo, a.hi + b.hi, a.lo_strict or b.lo_strict, a.hi_strict or b.hi_strict, a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite
        )

    @staticmethod
    def sub_iv(a: OpenClosedRatIntervalV37, b: OpenClosedRatIntervalV37, *, same_expr: bool = False) -> OpenClosedRatIntervalV37:
        if same_expr and not a.may_null and not a.may_nonfinite:
            return OpenClosedRatIntervalV37(Fraction(0), Fraction(0), False, False, False, False)
        return OpenClosedRatIntervalV37(
            a.lo - b.hi, a.hi - b.lo, a.lo_strict or b.hi_strict, a.hi_strict or b.lo_strict, a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite
        )

    @staticmethod
    def mul_iv(a: OpenClosedRatIntervalV37, b: OpenClosedRatIntervalV37, *, same_expr: bool = False) -> OpenClosedRatIntervalV37:
        mn, mf = a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite
        if same_expr:
            c1 = (a.lo * a.lo, a.lo_strict and a.lo != 0)
            c2 = (a.hi * a.hi, a.hi_strict and a.hi != 0)
            mx_v, mx_s = (c1 if c1[0] > c2[0] else (c2 if c2[0] > c1[0] else (c1[0], c1[1] and c2[1])))
            if not a.excludes_zero():
                return OpenClosedRatIntervalV37(Fraction(0), mx_v, False, mx_s, mn, mf)
            mn_v, mn_s = (c1 if c1[0] < c2[0] else (c2 if c2[0] < c1[0] else (c1[0], c1[1] and c2[1])))
            return OpenClosedRatIntervalV37(mn_v, mx_v, mn_s, mx_s, mn, mf)
        corners = [
            (a.lo * b.lo, (a.lo_strict and b.lo != 0) or (b.lo_strict and a.lo != 0)),
            (a.lo * b.hi, (a.lo_strict and b.hi != 0) or (b.hi_strict and a.lo != 0)),
            (a.hi * b.lo, (a.hi_strict and b.lo != 0) or (b.lo_strict and a.hi != 0)),
            (a.hi * b.hi, (a.hi_strict and b.hi != 0) or (b.hi_strict and a.hi != 0)),
        ]
        min_v, max_v = min(c[0] for c in corners), max(c[0] for c in corners)
        min_s = all(c[1] for c in corners if c[0] == min_v)
        max_s = all(c[1] for c in corners if c[0] == max_v)
        if min_v == max_v and (min_s or max_s):
            min_s = max_s = False
        return OpenClosedRatIntervalV37(min_v, max_v, min_s, max_s, mn, mf)

    @classmethod
    def div_iv(cls, num: OpenClosedRatIntervalV37, den: OpenClosedRatIntervalV37) -> Tuple[OpenClosedRatIntervalV37, str]:
        if den.is_definite_zero():
            return OpenClosedRatIntervalV37(Fraction(-10**12), Fraction(10**12), False, False, True, True), "DEFINITE_DIV0_HAZARD"
        if not den.excludes_zero():
            return (
                OpenClosedRatIntervalV37(Fraction(-10**12), Fraction(10**12), False, False, True, den.may_nonfinite or num.may_nonfinite),
                "POTENTIAL_ZERO_GUARDED",
            )
        if den.lo == 0 and den.lo_strict:
            inv_lo = Fraction(1, 1) / den.hi
            return OpenClosedRatIntervalV37(min(Fraction(0), inv_lo), Fraction(10**121), False, False, den.may_null, True), "OPEN_ZERO_UNBOUNDED_GUARDED"
        if den.hi == 0 and den.hi_strict:
            inv_hi = Fraction(1, 1) / den.lo
            return OpenClosedRatIntervalV37(Fraction(-(10**121)), max(Fraction(0), inv_hi), False, False, den.may_null, True), "OPEN_ZERO_UNBOUNDED_GUARDED"
        inv_a, inv_b = Fraction(1, 1) / den.hi, Fraction(1, 1) / den.lo
        inv = (
            OpenClosedRatIntervalV37(inv_a, inv_b, den.hi_strict, den.lo_strict, den.may_null, den.may_nonfinite)
            if inv_a <= inv_b
            else OpenClosedRatIntervalV37(inv_b, inv_a, den.lo_strict, den.hi_strict, den.may_null, den.may_nonfinite)
        )
        q = cls.mul_iv(num, inv)
        return q, ("PROVED_NONZERO_OVERFLOW_FREE" if q.is_overflow_free() else "OVERFLOW_GUARDED")

    @staticmethod
    def sqrt_iv(rad: OpenClosedRatIntervalV37) -> Tuple[OpenClosedRatIntervalV37, str]:
        if rad.is_definite_negative():
            return OpenClosedRatIntervalV37(Fraction(0), Fraction(10**6), False, False, True, True), "DEFINITE_NEG_SQRT_HAZARD"
        if not rad.proves_nonnegative():
            return OpenClosedRatIntervalV37(Fraction(0), Fraction(10**6), False, False, True, rad.may_nonfinite), "POTENTIAL_NEG_SQRT_GUARDED"
        hi_bound = Fraction(0) if rad.hi == 0 else min(OVERFLOW_SAFE_CAP_Q, Fraction(1) + rad.hi)
        lo_pos = Fraction(1, 10**6) if (rad.lo > 0 and rad.lo < 1) else (Fraction(1) if rad.lo >= 1 else Fraction(0))
        return OpenClosedRatIntervalV37(lo_pos, max(lo_pos, hi_bound), False, False, rad.may_null, rad.may_nonfinite), "PROVED_NONNEG_RADICAND"

    @staticmethod
    def abs_iv(a: OpenClosedRatIntervalV37) -> OpenClosedRatIntervalV37:
        if not a.excludes_zero():
            return OpenClosedRatIntervalV37(Fraction(0), max(-a.lo, a.hi), False, False, a.may_null, a.may_nonfinite)
        return OpenClosedRatIntervalV37(min(abs(a.lo), abs(a.hi)), max(abs(a.lo), abs(a.hi)), False, False, a.may_null, a.may_nonfinite)

    @classmethod
    def analyze_and_emit_pg17_sql3vl(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_tvpi_bft_dispatch_quote",
        domain_mode: str = "TVPI",
        param_intervals: Optional[Mapping[str, OpenClosedRatIntervalV37]] = None,
        tvpi_invariants: Sequence[Tuple[Fraction, str, Fraction, str, Fraction]] = DEFAULT_ALPESS_BFT_TVPI_INVARIANTS_V37,
        int_vars: Sequence[str] = DEFAULT_ALPESS_BFT_INT_VARS_V37,
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        if domain_mode not in ("BOX", "OCTAGON", "TVPI"):
            raise ValueError(f"Unsupported domain_mode: {domain_mode}")
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        assert_zero_chr36_v37(source_code)
        p_bounds = dict(DEFAULT_ALPESS_BFT_PARAM_INTERVALS_V37)
        if param_intervals:
            p_bounds.update(param_intervals)
        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        if entrypoint not in fn_map:
            if not fn_map:
                raise ValueError("No function definition found in source_code")
            target = next(iter(fn_map.values()))
            entrypoint = target.name
        else:
            target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        tvpi_dom = TvpiExactRatDomainV37(params, int_vars)
        for p in params:
            iv_p = p_bounds.get(p, OpenClosedRatIntervalV37(Fraction(-10**4), Fraction(10**4)))
            tvpi_dom.add_interval_bound(p, iv_p.lo, iv_p.hi, lo_strict=iv_p.lo_strict, hi_strict=iv_p.hi_strict)
        if domain_mode in ("OCTAGON", "TVPI"):
            for a_c, x_v, b_c, y_v, min_rhs in tvpi_invariants:
                if x_v in tvpi_dom.bounds and y_v in tvpi_dom.bounds:
                    if domain_mode == "OCTAGON" and abs(a_c) != abs(b_c):
                        continue
                    tvpi_dom.add_tvpi_ge(a_c, x_v, b_c, y_v, min_rhs)
        if not tvpi_dom.closure():
            raise ValueError("Unsatisfiable initial TVPI abstract domain (bottom)!")

        division_ledger: List[Dict[str, Any]] = []
        sqrt_ledger: List[Dict[str, Any]] = []
        pruned_dead_branches = 0

        def _is_nonfinite_sql(expr_sql: str) -> str:
            return f"(({expr_sql}) IS NULL OR ({expr_sql})::double precision IN ('NaN'::double precision, 'Infinity'::double precision, '-Infinity'::double precision))"

        def _refine_iv(box_iv: OpenClosedRatIntervalV37, af: Optional[AffineTvpiFormV37], active_dom: TvpiExactRatDomainV37) -> OpenClosedRatIntervalV37:
            if domain_mode == "BOX" or af is None or box_iv.may_null or box_iv.may_nonfinite:
                return box_iv
            rel_iv = active_dom.project_affine(af)
            if rel_iv is None:
                return box_iv
            merged = box_iv.intersect(rel_iv)
            return merged if merged is not None else rel_iv

        def _eval_and_emit(
            node: ast.AST,
            env_iv: Mapping[str, OpenClosedRatIntervalV37],
            env_af: Mapping[str, Optional[AffineTvpiFormV37]],
            env_sql: Mapping[str, str],
            env_ak: Mapping[str, str],
            active_dom: TvpiExactRatDomainV37,
        ) -> Tuple[OpenClosedRatIntervalV37, Optional[AffineTvpiFormV37], str, str]:
            nonlocal pruned_dead_branches
            lineno = getattr(node, "lineno", 1)
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    q = Fraction(1 if node.value else 0)
                    return OpenClosedRatIntervalV37(q, q), AffineTvpiFormV37.const(q), ("TRUE" if node.value else "FALSE"), repr(node.value)
                q = cls._frac_from_const(node.value)
                return OpenClosedRatIntervalV37(q, q), AffineTvpiFormV37.const(q), f"({float(node.value):.12g}::double precision)", f"C:{q}"
            if isinstance(node, ast.Name):
                iv = env_iv.get(node.id, OpenClosedRatIntervalV37(Fraction(-10**6), Fraction(10**6)))
                af = env_af.get(node.id)
                if af is None and node.id in active_dom.bounds:
                    af = AffineTvpiFormV37.var(node.id)
                return _refine_iv(iv, af, active_dom), af, env_sql.get(node.id, node.id), env_ak.get(node.id, f"V:{node.id}")
            if isinstance(node, ast.UnaryOp):
                iv0, af0, sq0, ak0 = _eval_and_emit(node.operand, env_iv, env_af, env_sql, env_ak, active_dom)
                if isinstance(node.op, ast.USub):
                    af_neg = af0.negate() if af0 is not None else None
                    iv_neg = _refine_iv(
                        OpenClosedRatIntervalV37(-iv0.hi, -iv0.lo, iv0.hi_strict, iv0.lo_strict, iv0.may_null, iv0.may_nonfinite), af_neg, active_dom
                    )
                    return iv_neg, af_neg, f"(-({sq0}))", f"Neg({ak0})"
                if isinstance(node.op, ast.UAdd):
                    return iv0, af0, f"(+({sq0}))", ak0
                if isinstance(node.op, ast.Not):
                    return OpenClosedRatIntervalV37(Fraction(0), Fraction(1), False, False, iv0.may_null, iv0.may_nonfinite), None, f"(NOT ({sq0}))", f"Not({ak0})"
                raise UnsupportedAstConstructError(type(node.op).__name__, lineno)
            if isinstance(node, ast.BinOp):
                if not isinstance(node.op, (ast.Add, ast.Sub, ast.Mult, ast.Div)):
                    raise UnsupportedAstConstructError(type(node.op).__name__, lineno)
                iv_l, af_l, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_af, env_sql, env_ak, active_dom)
                iv_r, af_r, sq_r, ak_r = _eval_and_emit(node.right, env_iv, env_af, env_sql, env_ak, active_dom)
                same_syn = ak_l == ak_r
                if isinstance(node.op, ast.Add):
                    af_sum = af_l.add(af_r) if (af_l is not None and af_r is not None) else None
                    return _refine_iv(cls.add_iv(iv_l, iv_r), af_sum, active_dom), af_sum, f"(({sq_l}) + ({sq_r}))", f"Add({ak_l},{ak_r})"
                if isinstance(node.op, ast.Sub):
                    af_dif = af_l.sub(af_r) if (af_l is not None and af_r is not None) else None
                    return _refine_iv(cls.sub_iv(iv_l, iv_r, same_expr=same_syn), af_dif, active_dom), af_dif, f"(({sq_l}) - ({sq_r}))", f"Sub({ak_l},{ak_r})"
                if isinstance(node.op, ast.Mult):
                    af_mul: Optional[AffineTvpiFormV37] = None
                    if af_l is not None and len(af_l.normalized_map()) == 0 and af_r is not None:
                        af_mul = af_r.scale(af_l.offset)
                    elif af_r is not None and len(af_r.normalized_map()) == 0 and af_l is not None:
                        af_mul = af_l.scale(af_r.offset)
                    return _refine_iv(cls.mul_iv(iv_l, iv_r, same_expr=same_syn), af_mul, active_dom), af_mul, f"(({sq_l}) * ({sq_r}))", f"Mul({ak_l},{ak_r})"
                if isinstance(node.op, ast.Div):
                    af_div: Optional[AffineTvpiFormV37] = None
                    if af_r is not None and len(af_r.normalized_map()) == 0 and af_r.offset != 0 and af_l is not None:
                        af_div = af_l.scale(Fraction(1, 1) / af_r.offset)
                    q_iv, status = cls.div_iv(iv_l, iv_r)
                    q_iv = _refine_iv(q_iv, af_div, active_dom)
                    den_src = ast.unparse(node.right) if hasattr(ast, "unparse") else ak_r
                    if status == "PROVED_NONZERO_OVERFLOW_FREE":
                        div_sql, nullif_elim = f"(({sq_l}) / ({sq_r}))", True
                    else:
                        div_sql, nullif_elim = f"(({sq_l}) / NULLIF(({sq_r}), 0.0::double precision))", False
                    division_ledger.append({
                        "line": lineno,
                        "denominator_expr": den_src,
                        "denominator_interval": iv_r.to_summary(),
                        "quotient_interval": q_iv.to_summary(),
                        "classification": status,
                        "nullif_eliminated": nullif_elim,
                    })
                    return q_iv, af_div, div_sql, f"Div({ak_l},{ak_r})"
            if isinstance(node, ast.Compare) and len(node.ops) == 1 and type(node.ops[0]) in (ast.Lt, ast.LtE, ast.Gt, ast.GtE, ast.Eq, ast.NotEq):
                iv_l, _, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_af, env_sql, env_ak, active_dom)
                iv_r, _, sq_r, ak_r = _eval_and_emit(node.comparators[0], env_iv, env_af, env_sql, env_ak, active_dom)
                op_s = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>"}[type(node.ops[0])]
                c_sql = f"(CASE WHEN ({sq_l}) IS NULL OR ({sq_r}) IS NULL THEN NULL::boolean ELSE (({sq_l}) {op_s} ({sq_r})) END)"
                return OpenClosedRatIntervalV37(Fraction(0), Fraction(1), False, False, iv_l.may_null or iv_r.may_null, False), None, c_sql, f"Cmp({op_s},{ak_l},{ak_r})"
            if isinstance(node, ast.IfExp):
                iv_c, _, sq_c, ak_c = _eval_and_emit(node.test, env_iv, env_af, env_sql, env_ak, active_dom)
                then_dom, else_dom = active_dom.clone(), active_dom.clone()
                allow_tvpi = domain_mode == "TVPI"
                if domain_mode in ("OCTAGON", "TVPI") and isinstance(node.test, ast.Compare) and len(node.test.ops) == 1:
                    _, af_tl, _, _ = _eval_and_emit(node.test.left, env_iv, env_af, env_sql, env_ak, active_dom)
                    _, af_tr, _, _ = _eval_and_emit(node.test.comparators[0], env_iv, env_af, env_sql, env_ak, active_dom)
                    if af_tl is not None and af_tr is not None:
                        diff_af = af_tl.sub(af_tr)
                        op_t = node.test.ops[0]
                        if isinstance(op_t, ast.GtE):
                            then_dom = active_dom.refine_affine_cmp_zero(diff_af, ">=", allow_nonunit_tvpi=allow_tvpi)
                            else_dom = active_dom.refine_affine_cmp_zero(diff_af, "<", allow_nonunit_tvpi=allow_tvpi)
                        elif isinstance(op_t, ast.Gt):
                            then_dom = active_dom.refine_affine_cmp_zero(diff_af, ">", allow_nonunit_tvpi=allow_tvpi)
                            else_dom = active_dom.refine_affine_cmp_zero(diff_af, "<=", allow_nonunit_tvpi=allow_tvpi)
                        elif isinstance(op_t, ast.LtE):
                            then_dom = active_dom.refine_affine_cmp_zero(diff_af, "<=", allow_nonunit_tvpi=allow_tvpi)
                            else_dom = active_dom.refine_affine_cmp_zero(diff_af, ">", allow_nonunit_tvpi=allow_tvpi)
                        elif isinstance(op_t, ast.Lt):
                            then_dom = active_dom.refine_affine_cmp_zero(diff_af, "<", allow_nonunit_tvpi=allow_tvpi)
                            else_dom = active_dom.refine_affine_cmp_zero(diff_af, ">=", allow_nonunit_tvpi=allow_tvpi)
                then_bot = (domain_mode in ("OCTAGON", "TVPI")) and then_dom.is_bottom()
                else_bot = (domain_mode in ("OCTAGON", "TVPI")) and else_dom.is_bottom()
                if then_bot and not else_bot:
                    pruned_dead_branches += 1
                    env_iv_else = {k: (else_dom.project_var(k) or v) if k in else_dom.bounds else v for k, v in env_iv.items()}
                    return _eval_and_emit(node.orelse, env_iv_else, env_af, env_sql, env_ak, else_dom)
                if else_bot and not then_bot:
                    pruned_dead_branches += 1
                    env_iv_then = {k: (then_dom.project_var(k) or v) if k in then_dom.bounds else v for k, v in env_iv.items()}
                    return _eval_and_emit(node.body, env_iv_then, env_af, env_sql, env_ak, then_dom)
                env_iv_t = {k: (then_dom.project_var(k) or v) if (domain_mode != "BOX" and k in then_dom.bounds) else v for k, v in env_iv.items()}
                env_iv_f = {k: (else_dom.project_var(k) or v) if (domain_mode != "BOX" and k in else_dom.bounds) else v for k, v in env_iv.items()}
                iv_t, _, sq_t, ak_t = _eval_and_emit(node.body, env_iv_t, env_af, env_sql, env_ak, then_dom)
                iv_f, _, sq_f, ak_f = _eval_and_emit(node.orelse, env_iv_f, env_af, env_sql, env_ak, else_dom)
                j_lo, j_hi = min(iv_t.lo, iv_f.lo), max(iv_t.hi, iv_f.hi)
                j_ls = iv_t.lo_strict if iv_t.lo < iv_f.lo else (iv_f.lo_strict if iv_f.lo < iv_t.lo else (iv_t.lo_strict and iv_f.lo_strict))
                j_hs = iv_t.hi_strict if iv_t.hi > iv_f.hi else (iv_f.hi_strict if iv_f.hi > iv_t.hi else (iv_t.hi_strict and iv_f.hi_strict))
                joined = OpenClosedRatIntervalV37(j_lo, j_hi, j_ls, j_hs, iv_c.may_null or iv_t.may_null or iv_f.may_null, iv_t.may_nonfinite or iv_f.may_nonfinite)
                ie_sql = f"(CASE WHEN ({sq_c}) IS TRUE THEN ({sq_t}) WHEN ({sq_c}) IS FALSE THEN ({sq_f}) ELSE NULL::double precision END)"
                return joined, None, ie_sql, f"If({ak_c},{ak_t},{ak_f})"
            if isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name) and node.func.id in ("abs", "min", "max"):
                    evaled = [_eval_and_emit(a, env_iv, env_af, env_sql, env_ak, active_dom) for a in node.args]
                    ivs, sqs, aks = [t[0] for t in evaled], [t[2] for t in evaled], [t[3] for t in evaled]
                    fn = node.func.id
                    if fn == "abs" and len(ivs) == 1:
                        return cls.abs_iv(ivs[0]), None, f"ABS({sqs[0]})", f"Abs({aks[0]})"
                    if fn == "min" and len(ivs) == 2:
                        mn_iv = OpenClosedRatIntervalV37(
                            min(ivs[0].lo, ivs[1].lo), min(ivs[0].hi, ivs[1].hi), False, False, ivs[0].may_null or ivs[1].may_null, ivs[0].may_nonfinite or ivs[1].may_nonfinite
                        )
                        sq_m = f"LEAST({sqs[0]}, {sqs[1]})" if not mn_iv.may_null else f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE LEAST({sqs[0]}, {sqs[1]}) END)"
                        return mn_iv, None, sq_m, f"Min({aks[0]},{aks[1]})"
                    if fn == "max" and len(ivs) == 2:
                        mx_iv = OpenClosedRatIntervalV37(
                            max(ivs[0].lo, ivs[1].lo), max(ivs[0].hi, ivs[1].hi), False, False, ivs[0].may_null or ivs[1].may_null, ivs[0].may_nonfinite or ivs[1].may_nonfinite
                        )
                        sq_x = f"GREATEST({sqs[0]}, {sqs[1]})" if not mx_iv.may_null else f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE GREATEST({sqs[0]}, {sqs[1]}) END)"
                        return mx_iv, None, sq_x, f"Max({aks[0]},{aks[1]})"
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    if attr in ("sqrt", "tanh", "hypot"):
                        evaled = [_eval_and_emit(a, env_iv, env_af, env_sql, env_ak, active_dom) for a in node.args]
                        ivs, sqs, aks = [t[0] for t in evaled], [t[2] for t in evaled], [t[3] for t in evaled]
                        a_iv, a_sq, a_ak = ivs[0], sqs[0], aks[0]
                        if attr == "sqrt" and len(ivs) == 1:
                            rt_iv, rt_status = cls.sqrt_iv(a_iv)
                            rad_src = ast.unparse(node.args[0]) if hasattr(ast, "unparse") else a_ak
                            if rt_status == "PROVED_NONNEG_RADICAND":
                                sq_expr, sqrt_elim = f"SQRT({a_sq})", True
                            else:
                                sq_expr = f"(CASE WHEN ({a_sq}) IS NULL OR ({a_sq}) < 0.0::double precision THEN NULL::double precision ELSE SQRT({a_sq}) END)"
                                sqrt_elim = False
                            sqrt_ledger.append({
                                "line": lineno,
                                "radicand_expr": rad_src,
                                "radicand_interval": a_iv.to_summary(),
                                "sqrt_interval": rt_iv.to_summary(),
                                "classification": rt_status,
                                "sqrt_guard_eliminated": sqrt_elim,
                            })
                            return rt_iv, None, sq_expr, f"Sqrt({a_ak})"
                        if attr == "tanh" and len(ivs) == 1:
                            c2x = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({a_sq})))"
                            th_iv = OpenClosedRatIntervalV37(Fraction(-1), Fraction(1), False, False, a_iv.may_null, a_iv.may_nonfinite)
                            division_ledger.append({
                                "line": lineno,
                                "denominator_expr": "EXP(clamped_2x) + 1.0",
                                "denominator_interval": OpenClosedRatIntervalV37(Fraction(1), Fraction(3 * 10**17)).to_summary(),
                                "quotient_interval": th_iv.to_summary(),
                                "classification": "PROVED_NONZERO_OVERFLOW_FREE",
                                "nullif_eliminated": True,
                            })
                            if not a_iv.may_null and not a_iv.may_nonfinite:
                                return th_iv, None, f"((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision))", f"Tanh({a_ak})"
                            return th_iv, None, f"(CASE WHEN ({a_sq}) IS NULL THEN NULL::double precision ELSE ((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision)) END)", f"Tanh({a_ak})"
                        if attr == "hypot" and len(ivs) == 2:
                            b_iv, b_sq, b_ak = ivs[1], sqs[1], aks[1]
                            ax, bx = cls.abs_iv(a_iv), cls.abs_iv(b_iv)
                            hy_iv = OpenClosedRatIntervalV37(max(ax.lo, bx.lo), ax.hi + bx.hi, False, False, a_iv.may_null or b_iv.may_null, a_iv.may_nonfinite or b_iv.may_nonfinite)
                            return hy_iv, None, f"SQRT(({a_sq}) * ({a_sq}) + ({b_sq}) * ({b_sq}))", f"Hypot({a_ak},{b_ak})"
                raise UnsupportedAstConstructError("Call", lineno)
            raise UnsupportedAstConstructError(type(node).__name__, lineno)

        env_iv_cur: Dict[str, OpenClosedRatIntervalV37] = {
            p: (tvpi_dom.project_var(p) or p_bounds.get(p, OpenClosedRatIntervalV37(Fraction(-10**4), Fraction(10**4)))) for p in params
        }
        env_af_cur: Dict[str, Optional[AffineTvpiFormV37]] = {p: AffineTvpiFormV37.var(p) for p in params}
        env_sql_cur: Dict[str, str] = {p: p for p in params}
        env_ak_cur: Dict[str, str] = {p: f"V:{p}" for p in params}
        lateral_steps: List[Tuple[str, str]] = []
        ret_iv = OpenClosedRatIntervalV37(Fraction(0), Fraction(0))
        ret_sql = "0.0::double precision"
        step_idx = 0

        for st in target.body:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                vname = st.targets[0].id
                rhs_iv, rhs_af, rhs_sql, rhs_ak = _eval_and_emit(st.value, env_iv_cur, env_af_cur, env_sql_cur, env_ak_cur, tvpi_dom)
                alias = f"_tvpi_{step_idx}_{vname}"
                step_idx += 1
                lateral_steps.append((alias, rhs_sql))
                env_iv_cur[vname], env_af_cur[vname] = rhs_iv, rhs_af
                env_sql_cur[vname], env_ak_cur[vname] = f"_l{step_idx - 1}.{alias}", rhs_ak
            elif isinstance(st, ast.Return) and st.value is not None:
                ret_iv, _, ret_sql, _ = _eval_and_emit(st.value, env_iv_cur, env_af_cur, env_sql_cur, env_ak_cur, tvpi_dom)
                break
            else:
                raise UnsupportedAstConstructError(type(st).__name__, getattr(st, "lineno", 1))

        core_body_sql = (
            f"(SELECT {ret_sql} " + " ".join(f"{'FROM' if i == 0 else 'CROSS JOIN LATERAL'} (SELECT {expr} AS {al}) AS _l{i}" for i, (al, expr) in enumerate(lateral_steps)) + ")"
            if lateral_steps
            else ret_sql
        )
        nonfinite_inputs = " OR ".join(_is_nonfinite_sql(p) for p in params)
        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]
        rel_guard_clauses: List[str] = [f"(({rf_p})::double precision > ({cc_p})::double precision)"]
        if domain_mode in ("OCTAGON", "TVPI"):
            for a_c, x_v, b_c, y_v, min_rhs in tvpi_invariants:
                if x_v in params and y_v in params:
                    if domain_mode == "OCTAGON" and abs(a_c) != abs(b_c):
                        continue
                    rel_guard_clauses.append(
                        f"((({float(a_c):.12g}::double precision) * ({x_v})::double precision + ({float(b_c):.12g}::double precision) * ({y_v})::double precision) < ({float(min_rhs):.12g}::double precision))"
                    )
        domain_violation_sql = " OR ".join(rel_guard_clauses)
        valid_bounds = f"(NOT {_is_nonfinite_sql(rf_p)}) AND (NOT {_is_nonfinite_sql(cc_p)}) AND (({rf_p})::double precision <= ({cc_p})::double precision)"
        fallback_sql = "NULL::double precision" if null_policy == "STRICT_NULL" else f"(CASE WHEN {valid_bounds} THEN ({rf_p})::double precision ELSE NULL::double precision END)"
        all_divs_proved = all(d["nullif_eliminated"] for d in division_ledger)
        all_sqrts_proved = all(s["sqrt_guard_eliminated"] for s in sqrt_ledger)
        fully_certified = all_divs_proved and all_sqrts_proved and ret_iv.is_overflow_free() and (not ret_iv.may_null)
        if fully_certified:
            sql_out = f"(CASE WHEN ({nonfinite_inputs}) OR ({domain_violation_sql}) THEN {fallback_sql} ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, ({core_body_sql})::double precision)) END)"
        else:
            sql_out = (
                f"(CASE WHEN ({nonfinite_inputs}) OR ({domain_violation_sql}) THEN {fallback_sql} "
                f"ELSE (SELECT CASE WHEN {_is_nonfinite_sql('_core_eval._raw_q')} THEN {fallback_sql} "
                f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _core_eval._raw_q)) END "
                f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _core_eval) END)"
            )
        assert_zero_chr36_v37(sql_out)
        total_ops = len(division_ledger) + len(sqrt_ledger)
        elim_ops = sum(1 for d in division_ledger if d["nullif_eliminated"]) + sum(1 for s in sqrt_ledger if s["sqrt_guard_eliminated"])
        elim_bps = 10000 if total_ops == 0 else int(round((elim_ops / float(total_ops)) * 10000.0))
        return {
            "entrypoint": entrypoint,
            "domain_mode": domain_mode,
            "null_policy": null_policy,
            "pruned_dead_branches": pruned_dead_branches,
            "total_divisions_analyzed": len(division_ledger),
            "nullif_eliminated_count": sum(1 for d in division_ledger if d["nullif_eliminated"]),
            "total_sqrts_analyzed": len(sqrt_ledger),
            "sqrt_guard_eliminated_count": sum(1 for s in sqrt_ledger if s["sqrt_guard_eliminated"]),
            "total_ops_analyzed": total_ops,
            "combined_guard_elimination_bps": elim_bps,
            "all_hazards_compile_time_certified": fully_certified,
            "nullif_substring_count_in_sql": sql_out.count("NULLIF"),
            "output_interval": ret_iv.to_summary(),
            "division_proof_ledger": division_ledger,
            "sqrt_proof_ledger": sqrt_ledger,
            "pg17_sql3vl_expr": sql_out,
        }
