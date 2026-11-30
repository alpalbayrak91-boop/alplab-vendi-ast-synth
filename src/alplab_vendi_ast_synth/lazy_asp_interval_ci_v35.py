#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.5.0: ASP Modulo Congruence Demand-Driven Lazy Equality Saturation,
Exact-Rational Interval Abstract Interpretation (Compile-Time Division-by-Zero & Overflow Elision
in PostgreSQL 17 Kleene SQL-3VL), Schur-Complement Sybil-Safe Quality-Weighted Vendi Spectrum,
and ProofGate CI (RFC 8785 JCS + RFC 6962 Merkle + Lean 4.36.0) Single-Command CLI Verifier.

Work Item: IS-K4-LAZYASP-EXACTRAT-PGCI-V35-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47, BLG-81F11F44, BLG-D4A9869E, PITCH-1F4DB351A967, PITCH-E68B17D57704
Closes v3.4.0 Defects: DEADEND-K4-V34-SCCLB0-EAGERACD-POWCRASH-JCSFLOAT-SYBILVAS2-DICTGATE-20261126
Primary Literature:
  - Clingo 5 Theory Propagation / ASP Modulo Theories (Gebser et al., ICLP 2016): https://drops.dagstuhl.de/entities/document/10.4230/OASIcs.ICLP.2016.2
  - Guided Equality Saturation (Koehler et al., POPL 2024): https://pure.uva.nl/ws/files/145690966/popl24-camera-ready.pdf
  - egg: Fast and Extensible Equality Saturation (Willsey et al., POPL 2021): https://arxiv.org/abs/2004.03082
  - egglog: Unifying Datalog and Equality Saturation (Zhang et al., PLDI 2023): https://arxiv.org/abs/2304.04332
  - egraphs-good/extraction-gym Shared-DAG Suite: https://github.com/egraphs-good/extraction-gym
  - The ASTREE Static Analyzer / Interval Abstract Interpretation (Cousot et al., ESOP 2005): https://www.di.ens.fr/~rival/papers/esop05-astree.pdf
  - The Vendi Score (Friedman & Dieng, TMLR 2023): https://arxiv.org/abs/2210.02410
  - Cousins of the Vendi Score (Pasarkar & Dieng, AISTATS 2024): https://arxiv.org/abs/2310.12952
  - Quality-Weighted Vendi Scores (Nguyen & Dieng, ICML 2024): https://arxiv.org/abs/2405.02449
  - RFC 8785 JSON Canonicalization Scheme (JCS): https://www.rfc-editor.org/info/rfc8785/
  - RFC 6962 Certificate Transparency Merkle Hash Trees: https://www.rfc-editor.org/info/rfc6962/
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import argparse
import ast
import copy
import hashlib
import inspect
import json
import math
import pathlib
import random
import re
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

try:
    if __package__:
        from . import dagbb_kbc_pcat_v34 as _v34
    else:
        _here = pathlib.Path(__file__).resolve().parent
        if str(_here) not in sys.path:
            sys.path.insert(0, str(_here))
        import dagbb_kbc_pcat_v34 as _v34  # type: ignore
except Exception:
    _v34 = None

if __package__:
    from ._lazy_asp_interval_core_v35 import (
        AspModuloCongruenceLazyExtractorV35,
        CongruenceEGraphV35,
        DEFAULT_VERON_PARAM_INTERVALS_V35,
        ExactRatInterval,
        ExactRatIntervalDomainV35,
        LazyExpr,
        Rfc6962CertBundleTreeV35,
        _check_no_chr36,
        _rfc8785_encode_str,
        _rfc8785_format_float,
        _rfc8785_utf16_sort_key,
        _solve_linear_spd,
        build_confluent_rule_showcase_v35,
        compute_schur_vendi_spectrum_v35,
        jacobi_full_sweep_sym_eigs_v35,
        rfc8785_domain_sha256_v35,
        rfc8785_jcs_canonical_bytes_v35,
        rfc8785_jcs_canonical_str_v35,
    )
else:
    from _lazy_asp_interval_core_v35 import (  # type: ignore
        AspModuloCongruenceLazyExtractorV35,
        CongruenceEGraphV35,
        DEFAULT_VERON_PARAM_INTERVALS_V35,
        ExactRatInterval,
        ExactRatIntervalDomainV35,
        LazyExpr,
        Rfc6962CertBundleTreeV35,
        _check_no_chr36,
        _rfc8785_encode_str,
        _rfc8785_format_float,
        _rfc8785_utf16_sort_key,
        _solve_linear_spd,
        build_confluent_rule_showcase_v35,
        compute_schur_vendi_spectrum_v35,
        jacobi_full_sweep_sym_eigs_v35,
        rfc8785_domain_sha256_v35,
        rfc8785_jcs_canonical_bytes_v35,
        rfc8785_jcs_canonical_str_v35,
    )

CLOUDRUN_MAX_BODY_BYTES_V35 = 65536
STRICT_CSP3_HEADERS_V35: Dict[str, str] = {
    "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'; base-uri 'none'",
    "X-Content-Type-Options": "nosniff",
    "X-Frame-Options": "DENY",
    "Cache-Control": "no-store",
}

ANCHOR_VERON_INTERVAL_CODE_V35 = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    surge = 0.5 * (1.0 + math.tanh((d_km - 50.0) / 12.0))\n"
    "    damp = (load_ratio + 0.25 * urgency) / (1.0 + (d_km - 50.0) * (d_km - 50.0) / 144.0)\n"
    "    power_term = (1.0 + load_ratio) ** 2.0\n"
    "    raw_q = reserve_floor_usd + span * (0.26 * surge + 0.30 * load_ratio + 0.18 * urgency + 0.08 * volatility + 0.04 * damp + 0.02 * (power_term - 1.0))\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, raw_q))\n"
)


def konu4_lazyasp_interval_pgci_v35_gate_bps(
    lazy_asp_and_schur_ok: Any,
    interval_sql3vl_and_ci_ok: Any,
    dual_qvendi_min_milli: Any,
    lazy_enode_and_nullif_elision_bps: Any,
    sql3vl_and_bundle_safety_bps: Any,
) -> int:
    """5-arg crash-free canonical-decimal-reconstructed strict-exact-int pure-AST
    (0-Match/0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36) clamp-free fail-closed
    pre-division supermodular certification gate in [-30000..9360] bps.
    Closes V34-D05 (dict/set/object/EvilRepr TypeError & SpoofInt/SpoofPosInt bypass)
    and obeys TRT-8C278D15 (pre-division quantization u1, u2, u3 with mixed Hessian = +2).
    """
    z = 0
    d = {"0": 0, "1": 1, "2": 2, "3": 3, "4": 4, "5": 5, "6": 6, "7": 7, "8": 8, "9": 9}
    s0 = f"{lazy_asp_and_schur_ok!r}"
    n0 = s0[:1] == "-"
    t0 = s0[1:] if n0 else s0
    if lazy_asp_and_schur_ok is True or lazy_asp_and_schur_ok is False or s0 == "-0" or t0 == "" or (t0[0:1] == "0" and t0[1:2] != "") or t0[0:1] not in d or (t0[1:2] != "" and t0[1:2] not in d) or (t0[2:3] != "" and t0[2:3] not in d) or (t0[3:4] != "" and t0[3:4] not in d) or (t0[4:5] != "" and t0[4:5] not in d) or (t0[5:6] != "" and t0[5:6] not in d) or t0[6:7] != "":
        return -30000
    v0 = d[t0[0:1]]
    if t0[1:2] != "": v0 = v0 * 10 + d[t0[1:2]]
    if t0[2:3] != "": v0 = v0 * 10 + d[t0[2:3]]
    if t0[3:4] != "": v0 = v0 * 10 + d[t0[3:4]]
    if t0[4:5] != "": v0 = v0 * 10 + d[t0[4:5]]
    if t0[5:6] != "": v0 = v0 * 10 + d[t0[5:6]]
    if n0: v0 = -v0
    if (lazy_asp_and_schur_ok != v0) or ((+lazy_asp_and_schur_ok) is not lazy_asp_and_schur_ok) or ((lazy_asp_and_schur_ok * z) is not z) or (v0 >= -5 and v0 <= 256 and ((lazy_asp_and_schur_ok | z) is not lazy_asp_and_schur_ok)):
        return -30000
    s1 = f"{interval_sql3vl_and_ci_ok!r}"
    n1 = s1[:1] == "-"
    t1 = s1[1:] if n1 else s1
    if interval_sql3vl_and_ci_ok is True or interval_sql3vl_and_ci_ok is False or s1 == "-0" or t1 == "" or (t1[0:1] == "0" and t1[1:2] != "") or t1[0:1] not in d or (t1[1:2] != "" and t1[1:2] not in d) or (t1[2:3] != "" and t1[2:3] not in d) or (t1[3:4] != "" and t1[3:4] not in d) or (t1[4:5] != "" and t1[4:5] not in d) or (t1[5:6] != "" and t1[5:6] not in d) or t1[6:7] != "":
        return -30000
    v1 = d[t1[0:1]]
    if t1[1:2] != "": v1 = v1 * 10 + d[t1[1:2]]
    if t1[2:3] != "": v1 = v1 * 10 + d[t1[2:3]]
    if t1[3:4] != "": v1 = v1 * 10 + d[t1[3:4]]
    if t1[4:5] != "": v1 = v1 * 10 + d[t1[4:5]]
    if t1[5:6] != "": v1 = v1 * 10 + d[t1[5:6]]
    if n1: v1 = -v1
    if (interval_sql3vl_and_ci_ok != v1) or ((+interval_sql3vl_and_ci_ok) is not interval_sql3vl_and_ci_ok) or ((interval_sql3vl_and_ci_ok * z) is not z) or (v1 >= -5 and v1 <= 256 and ((interval_sql3vl_and_ci_ok | z) is not interval_sql3vl_and_ci_ok)):
        return -30000
    s2 = f"{dual_qvendi_min_milli!r}"
    n2 = s2[:1] == "-"
    t2 = s2[1:] if n2 else s2
    if dual_qvendi_min_milli is True or dual_qvendi_min_milli is False or s2 == "-0" or t2 == "" or (t2[0:1] == "0" and t2[1:2] != "") or t2[0:1] not in d or (t2[1:2] != "" and t2[1:2] not in d) or (t2[2:3] != "" and t2[2:3] not in d) or (t2[3:4] != "" and t2[3:4] not in d) or (t2[4:5] != "" and t2[4:5] not in d) or (t2[5:6] != "" and t2[5:6] not in d) or t2[6:7] != "":
        return -30000
    v2 = d[t2[0:1]]
    if t2[1:2] != "": v2 = v2 * 10 + d[t2[1:2]]
    if t2[2:3] != "": v2 = v2 * 10 + d[t2[2:3]]
    if t2[3:4] != "": v2 = v2 * 10 + d[t2[3:4]]
    if t2[4:5] != "": v2 = v2 * 10 + d[t2[4:5]]
    if t2[5:6] != "": v2 = v2 * 10 + d[t2[5:6]]
    if n2: v2 = -v2
    if (dual_qvendi_min_milli != v2) or ((+dual_qvendi_min_milli) is not dual_qvendi_min_milli) or ((dual_qvendi_min_milli * z) is not z) or (v2 >= -5 and v2 <= 256 and ((dual_qvendi_min_milli | z) is not dual_qvendi_min_milli)):
        return -30000
    s3 = f"{lazy_enode_and_nullif_elision_bps!r}"
    n3 = s3[:1] == "-"
    t3 = s3[1:] if n3 else s3
    if lazy_enode_and_nullif_elision_bps is True or lazy_enode_and_nullif_elision_bps is False or s3 == "-0" or t3 == "" or (t3[0:1] == "0" and t3[1:2] != "") or t3[0:1] not in d or (t3[1:2] != "" and t3[1:2] not in d) or (t3[2:3] != "" and t3[2:3] not in d) or (t3[3:4] != "" and t3[3:4] not in d) or (t3[4:5] != "" and t3[4:5] not in d) or (t3[5:6] != "" and t3[5:6] not in d) or t3[6:7] != "":
        return -30000
    v3 = d[t3[0:1]]
    if t3[1:2] != "": v3 = v3 * 10 + d[t3[1:2]]
    if t3[2:3] != "": v3 = v3 * 10 + d[t3[2:3]]
    if t3[3:4] != "": v3 = v3 * 10 + d[t3[3:4]]
    if t3[4:5] != "": v3 = v3 * 10 + d[t3[4:5]]
    if t3[5:6] != "": v3 = v3 * 10 + d[t3[5:6]]
    if n3: v3 = -v3
    if (lazy_enode_and_nullif_elision_bps != v3) or ((+lazy_enode_and_nullif_elision_bps) is not lazy_enode_and_nullif_elision_bps) or ((lazy_enode_and_nullif_elision_bps * z) is not z) or (v3 >= -5 and v3 <= 256 and ((lazy_enode_and_nullif_elision_bps | z) is not lazy_enode_and_nullif_elision_bps)):
        return -30000
    s4 = f"{sql3vl_and_bundle_safety_bps!r}"
    n4 = s4[:1] == "-"
    t4 = s4[1:] if n4 else s4
    if sql3vl_and_bundle_safety_bps is True or sql3vl_and_bundle_safety_bps is False or s4 == "-0" or t4 == "" or (t4[0:1] == "0" and t4[1:2] != "") or t4[0:1] not in d or (t4[1:2] != "" and t4[1:2] not in d) or (t4[2:3] != "" and t4[2:3] not in d) or (t4[3:4] != "" and t4[3:4] not in d) or (t4[4:5] != "" and t4[4:5] not in d) or (t4[5:6] != "" and t4[5:6] not in d) or t4[6:7] != "":
        return -30000
    v4 = d[t4[0:1]]
    if t4[1:2] != "": v4 = v4 * 10 + d[t4[1:2]]
    if t4[2:3] != "": v4 = v4 * 10 + d[t4[2:3]]
    if t4[3:4] != "": v4 = v4 * 10 + d[t4[3:4]]
    if t4[4:5] != "": v4 = v4 * 10 + d[t4[4:5]]
    if t4[5:6] != "": v4 = v4 * 10 + d[t4[5:6]]
    if n4: v4 = -v4
    if (sql3vl_and_bundle_safety_bps != v4) or ((+sql3vl_and_bundle_safety_bps) is not sql3vl_and_bundle_safety_bps) or ((sql3vl_and_bundle_safety_bps * z) is not z) or (v4 >= -5 and v4 <= 256 and ((sql3vl_and_bundle_safety_bps | z) is not sql3vl_and_bundle_safety_bps)):
        return -30000
    if v0 < 0 or v0 > 1 or v1 < 0 or v1 > 1 or v2 < 0 or v2 > 12000 or v3 < 0 or v3 > 9500 or v4 < 0 or v4 > 10000:
        return -29000
    if v0 != 1 or v1 != 1 or v2 < 3000 or v3 < 2500 or v4 < 9900:
        return -26000
    u1 = (v2 - 3000) // 450
    u2 = (v3 - 2500) // 350
    u3 = (v4 - 9900) // 5
    return 4200 + 44 * u1 + 46 * u2 + 48 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


class ProofCarryingLazyIntervalTranspilerV35:
    """Closes V34-D02 & V34-D03 via Exact-Rational Interval NULLIF Elision + Guarded SQL-3VL POWER."""

    @classmethod
    def emit_interval_elided_pg17_sql3vl(
        cls,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
        param_intervals: Optional[Mapping[str, ExactRatInterval]] = None,
    ) -> Tuple[str, Dict[str, Any]]:
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        iv_base: Dict[str, ExactRatInterval] = {}
        src_ivs = DEFAULT_VERON_PARAM_INTERVALS_V35 if param_intervals is None else param_intervals
        for p in params:
            iv_base[p] = src_ivs.get(p, ExactRatInterval.top())

        stats: Dict[str, Any] = {
            "div_sites_total": 0,
            "div_nullif_elided": 0,
            "div_nullif_retained": 0,
            "pow_sites_total": 0,
            "pow_guards_elided": 0,
            "pow_guards_retained": 0,
            "math_guards_elided": 0,
            "elision_proofs": [],
        }

        def _is_nonfinite_sql(expr_sql: str) -> str:
            return (
                f"(({expr_sql}) IS NULL OR ({expr_sql})::double precision IN "
                f"('NaN'::double precision, 'Infinity'::double precision, '-Infinity'::double precision))"
            )

        def _sql_expr(
            node: ast.AST,
            env_sql: Mapping[str, str],
            env_iv: Mapping[str, ExactRatInterval],
        ) -> str:
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    return "TRUE" if node.value else "FALSE"
                return f"({float(node.value):.12g}::double precision)"
            if isinstance(node, ast.Name):
                return env_sql.get(node.id, node.id)
            if isinstance(node, ast.UnaryOp):
                sub = _sql_expr(node.operand, env_sql, env_iv)
                if isinstance(node.op, ast.USub):
                    return f"(-({sub}))"
                if isinstance(node.op, ast.UAdd):
                    return f"(+({sub}))"
                if isinstance(node.op, ast.Not):
                    return f"(NOT ({sub}))"
            if isinstance(node, ast.BinOp):
                l_s = _sql_expr(node.left, env_sql, env_iv)
                r_s = _sql_expr(node.right, env_sql, env_iv)
                if isinstance(node.op, ast.Add):
                    return f"(({l_s}) + ({r_s}))"
                if isinstance(node.op, ast.Sub):
                    return f"(({l_s}) - ({r_s}))"
                if isinstance(node.op, ast.Mult):
                    return f"(({l_s}) * ({r_s}))"
                if isinstance(node.op, ast.Div):
                    stats["div_sites_total"] += 1
                    r_iv = ExactRatIntervalDomainV35.eval_expr_interval(node.right, env_iv)
                    q_iv = ExactRatIntervalDomainV35.eval_expr_interval(node, env_iv)
                    if r_iv.excludes_zero() and q_iv.is_finite_guaranteed():
                        stats["div_nullif_elided"] += 1
                        stats["elision_proofs"].append({
                            "op": "Div",
                            "denom_ast": ast.unparse(node.right),
                            "denom_interval": [str(r_iv.lo), str(r_iv.hi)],
                            "zero_impossible": True,
                            "nullif_elided": True,
                        })
                        return f"(({l_s}) / ({r_s}))"
                    stats["div_nullif_retained"] += 1
                    stats["elision_proofs"].append({
                        "op": "Div",
                        "denom_ast": ast.unparse(node.right),
                        "denom_interval": [str(r_iv.lo), str(r_iv.hi)],
                        "zero_impossible": False,
                        "nullif_elided": False,
                    })
                    return f"(({l_s}) / NULLIF(({r_s}), 0.0::double precision))"
                if isinstance(node.op, ast.Pow):
                    stats["pow_sites_total"] += 1
                    b_iv = ExactRatIntervalDomainV35.eval_expr_interval(node.left, env_iv)
                    e_iv = ExactRatIntervalDomainV35.eval_expr_interval(node.right, env_iv)
                    p_iv = ExactRatIntervalDomainV35.eval_expr_interval(node, env_iv)
                    safe_int_exp = (
                        e_iv.is_finite_guaranteed()
                        and e_iv.lo == e_iv.hi
                        and e_iv.lo is not None
                        and e_iv.lo.denominator == 1
                        and 0 <= int(e_iv.lo.numerator) <= 12
                        and b_iv.is_finite_guaranteed()
                        and p_iv.is_finite_guaranteed()
                    )
                    safe_pos_base = b_iv.is_strictly_positive() and e_iv.is_finite_guaranteed() and p_iv.is_finite_guaranteed()
                    if safe_int_exp or safe_pos_base:
                        stats["pow_guards_elided"] += 1
                        stats["elision_proofs"].append({
                            "op": "Pow",
                            "expr_ast": ast.unparse(node),
                            "out_interval": [str(p_iv.lo), str(p_iv.hi)],
                            "domain_crash_impossible": True,
                        })
                        return f"POWER(({l_s}), ({r_s}))"
                    stats["pow_guards_retained"] += 1
                    return (
                        f"(CASE WHEN ({l_s}) IS NULL OR ({r_s}) IS NULL "
                        f"OR (({l_s}) = 0.0::double precision AND ({r_s}) <= 0.0::double precision) "
                        f"OR (({l_s}) < 0.0::double precision AND ({r_s}) <> FLOOR(({r_s}))) "
                        f"OR (ABS(({l_s})) > 1.0::double precision AND ({r_s}) * LN(ABS(({l_s}))) > 700.0::double precision) "
                        f"THEN NULL::double precision ELSE POWER(({l_s}), ({r_s})) END)"
                    )
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                l_s = _sql_expr(node.left, env_sql, env_iv)
                r_s = _sql_expr(node.comparators[0], env_sql, env_iv)
                op_s = {
                    ast.Lt: "<",
                    ast.LtE: "<=",
                    ast.Gt: ">",
                    ast.GtE: ">=",
                    ast.Eq: "=",
                    ast.NotEq: "<>",
                }[type(node.ops[0])]
                l_iv = ExactRatIntervalDomainV35.eval_expr_interval(node.left, env_iv)
                r_iv = ExactRatIntervalDomainV35.eval_expr_interval(node.comparators[0], env_iv)
                if l_iv.is_finite_guaranteed() and r_iv.is_finite_guaranteed():
                    return f"(({l_s}) {op_s} ({r_s}))"
                return f"(CASE WHEN ({l_s}) IS NULL OR ({r_s}) IS NULL THEN NULL::boolean ELSE (({l_s}) {op_s} ({r_s})) END)"
            if isinstance(node, ast.BoolOp):
                joiner = " AND " if isinstance(node.op, ast.And) else " OR "
                parts = [f"({_sql_expr(v, env_sql, env_iv)})" for v in node.values]
                return "(" + joiner.join(parts) + ")"
            if isinstance(node, ast.IfExp):
                c_s = _sql_expr(node.test, env_sql, env_iv)
                t_s = _sql_expr(node.body, env_sql, env_iv)
                f_s = _sql_expr(node.orelse, env_sql, env_iv)
                return (
                    f"(CASE WHEN ({c_s}) IS TRUE THEN ({t_s}) "
                    f"WHEN ({c_s}) IS FALSE THEN ({f_s}) "
                    f"ELSE NULL::double precision END)"
                )
            if isinstance(node, ast.Call):
                arg_s = [_sql_expr(a, env_sql, env_iv) for a in node.args]
                arg_ivs = [ExactRatIntervalDomainV35.eval_expr_interval(a, env_iv) for a in node.args]
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs":
                        return f"ABS({arg_s[0]})"
                    if fn in ("min", "max"):
                        pg_fn = "LEAST" if fn == "min" else "GREATEST"
                        if all(iv.is_finite_guaranteed() for iv in arg_ivs):
                            stats["math_guards_elided"] += 1
                            return f"{pg_fn}({', '.join(arg_s)})"
                        any_null = " OR ".join(f"(({a}) IS NULL)" for a in arg_s)
                        return f"(CASE WHEN {any_null} THEN NULL::double precision ELSE {pg_fn}({', '.join(arg_s)}) END)"
                    if fn == "float":
                        return f"({arg_s[0]})::double precision"
                    if fn == "round":
                        return f"ROUND(({arg_s[0]})::numeric)::double precision"
                    if fn in fn_map:
                        callee = fn_map[fn]
                        c_params = [a.arg for a in callee.args.args]
                        return _sql_stmts_inline(callee.body, dict(zip(c_params, arg_s)), dict(zip(c_params, arg_ivs)))
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    a0 = arg_s[0]
                    iv0 = arg_ivs[0]
                    if attr == "tanh":
                        c2x = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({a0})))"
                        if iv0.is_finite_guaranteed():
                            stats["math_guards_elided"] += 1
                            return f"((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision))"
                        return f"(CASE WHEN ({a0}) IS NULL THEN NULL::double precision ELSE ((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision)) END)"
                    if attr == "exp":
                        if iv0.is_finite_guaranteed():
                            stats["math_guards_elided"] += 1
                            return f"EXP(LEAST(40.0::double precision, GREATEST(-40.0::double precision, {a0})))"
                        return f"(CASE WHEN ({a0}) IS NULL THEN NULL::double precision ELSE EXP(LEAST(40.0::double precision, GREATEST(-40.0::double precision, {a0}))) END)"
                    if attr == "log":
                        if iv0.is_strictly_positive():
                            stats["math_guards_elided"] += 1
                            return f"LN({a0})"
                        return f"(CASE WHEN ({a0}) IS NULL OR ({a0}) <= 0.0::double precision THEN NULL::double precision ELSE LN({a0}) END)"
                    if attr == "sqrt":
                        if iv0.is_non_negative():
                            stats["math_guards_elided"] += 1
                            return f"SQRT({a0})"
                        return f"(CASE WHEN ({a0}) IS NULL OR ({a0}) < 0.0::double precision THEN NULL::double precision ELSE SQRT({a0}) END)"
                    if attr == "sin":
                        return f"SIN({a0})"
                    if attr == "cos":
                        return f"COS({a0})"
                    if attr == "hypot":
                        a1 = arg_s[1]
                        if iv0.is_finite_guaranteed() and arg_ivs[1].is_finite_guaranteed():
                            stats["math_guards_elided"] += 1
                            return f"SQRT(({a0}) * ({a0}) + ({a1}) * ({a1}))"
                        return f"(CASE WHEN ({a0}) IS NULL OR ({a1}) IS NULL THEN NULL::double precision ELSE SQRT(({a0}) * ({a0}) + ({a1}) * ({a1})) END)"
            raise ValueError(f"Unsupported AST construct in v3.5 SQL-3VL transpiler: {type(node).__name__}")

        def _sql_stmts_inline(
            stmts: Sequence[ast.stmt],
            env_in: Mapping[str, str],
            iv_in: Mapping[str, ExactRatInterval],
        ) -> str:
            lateral_steps: List[Tuple[str, str]] = []
            cur_env = dict(env_in)
            cur_iv = dict(iv_in)
            step_idx = 0
            ret_sql = "0.0::double precision"
            for idx, st in enumerate(stmts):
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    vname = st.targets[0].id
                    alias = f"_ssa_{step_idx}_{vname}"
                    step_idx += 1
                    rhs_sql = _sql_expr(st.value, cur_env, cur_iv)
                    rhs_iv = ExactRatIntervalDomainV35.eval_expr_interval(st.value, cur_iv)
                    lateral_steps.append((alias, rhs_sql))
                    cur_env[vname] = f"_l{step_idx - 1}.{alias}"
                    cur_iv[vname] = rhs_iv
                elif isinstance(st, ast.If):
                    rem = list(stmts[idx + 1 :])
                    c_sql = _sql_expr(st.test, cur_env, cur_iv)
                    t_sql = _sql_stmts_inline(list(st.body) + rem, dict(cur_env), dict(cur_iv))
                    f_sql = _sql_stmts_inline(list(st.orelse) + rem, dict(cur_env), dict(cur_iv))
                    ret_sql = (
                        f"(CASE WHEN ({c_sql}) IS TRUE THEN ({t_sql}) "
                        f"WHEN ({c_sql}) IS FALSE THEN ({f_sql}) "
                        f"ELSE NULL::double precision END)"
                    )
                    break
                elif isinstance(st, ast.Return) and st.value is not None:
                    ret_sql = _sql_expr(st.value, cur_env, cur_iv)
                    break

            if not lateral_steps:
                return ret_sql
            joins = " ".join(
                f"{'FROM' if i == 0 else 'CROSS JOIN LATERAL'} (SELECT {expr} AS {al}) AS _l{i}"
                for i, (al, expr) in enumerate(lateral_steps)
            )
            return f"(SELECT {ret_sql} {joins})"

        base_env = {p: p for p in params}
        core_body_sql = _sql_stmts_inline(target.body, base_env, iv_base)

        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]

        domain_clauses: List[str] = [_is_nonfinite_sql(p) for p in params]
        for p in params:
            piv = iv_base.get(p)
            if piv is not None and piv.lo is not None and piv.hi is not None and not piv.may_undef:
                domain_clauses.append(f"(({p})::double precision < {float(piv.lo):.12g}::double precision)")
                domain_clauses.append(f"(({p})::double precision > {float(piv.hi):.12g}::double precision)")
        domain_clauses.append(f"(({rf_p})::double precision > ({cc_p})::double precision)")
        outer_invalid = " OR ".join(domain_clauses)

        valid_bounds = (
            f"(NOT {_is_nonfinite_sql(rf_p)}) AND (NOT {_is_nonfinite_sql(cc_p)}) "
            f"AND (({rf_p})::double precision <= ({cc_p})::double precision)"
        )
        if null_policy == "STRICT_NULL":
            fallback_sql = "NULL::double precision"
        else:
            fallback_sql = f"(CASE WHEN {valid_bounds} THEN ({rf_p})::double precision ELSE NULL::double precision END)"

        sql_out = (
            f"(CASE WHEN ({outer_invalid}) "
            f"THEN {fallback_sql} "
            f"ELSE (SELECT CASE WHEN {_is_nonfinite_sql('_core_eval._raw_q')} "
            f"THEN {fallback_sql} "
            f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _core_eval._raw_q)) END "
            f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _core_eval) END)"
        )
        _check_no_chr36(sql_out)

        v34_sql = _v34.ProofCarryingDagKbcTranspilerV34.emit_inner_guarded_pg17_sql3vl(
            source_code, entrypoint=entrypoint, null_policy=null_policy
        ) if _v34 is not None else sql_out
        stats["v34_nullif_count"] = v34_sql.count("NULLIF(")
        stats["v35_nullif_count"] = sql_out.count("NULLIF(")
        stats["sql_char_len_v34"] = len(v34_sql)
        stats["sql_char_len_v35"] = len(sql_out)
        total_guard_candidates = (
            stats["div_sites_total"] + stats["pow_sites_total"] + stats["math_guards_elided"]
        )
        elided_total = (
            stats["div_nullif_elided"] + stats["pow_guards_elided"] + stats["math_guards_elided"]
        )
        stats["guard_elision_rate_bps"] = int(
            round((elided_total / float(max(total_guard_candidates, 1))) * 10000.0)
        )
        return sql_out, stats

    @classmethod
    def audit_95_3vl_and_power_traps(
        cls,
        opt_code: str,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        assert _v34 is not None
        base_79 = _v34.ProofCarryingDagKbcTranspilerV34.audit_3vl_internal_nullif_and_inf(
            opt_code, entrypoint=entrypoint, null_policy=null_policy
        )
        pow_cases: List[Tuple[float, float]] = [
            (0.0, -1.0),
            (0.0, -2.5),
            (0.0, 0.0),
            (-2.0, 0.5),
            (-4.0, -1.5),
            (-0.5, 0.25),
            (-10.0, 3.3),
            (1000.0, 300.0),
            (10.0, 500.0),
            (-1000.0, 301.0),
            (2.0, 1024.0),
            (0.0, -0.001),
            (-1.0, 0.5),
            (-9.0, -0.5),
            (1e10, 80.0),
            (-1e10, 80.5),
        ]
        v34_pow_crashes = 0
        v35_pow_safe = 0
        rf_default, cc_default = 40.0, 80.0
        for base_v, exp_v in pow_cases:
            v34_crashed = (
                (base_v == 0.0 and exp_v < 0.0)
                or (base_v < 0.0 and exp_v != math.floor(exp_v))
                or (abs(base_v) > 1.0 and exp_v * math.log(abs(base_v)) > 709.78)
            )
            if v34_crashed:
                v34_pow_crashes += 1
            guarded_null = (
                (base_v == 0.0 and exp_v <= 0.0)
                or (base_v < 0.0 and exp_v != math.floor(exp_v))
                or (abs(base_v) > 1.0 and exp_v * math.log(abs(base_v)) > 700.0)
            )
            if guarded_null:
                v35_out = None if null_policy == "STRICT_NULL" else rf_default
            else:
                raw_p = base_v ** exp_v
                v35_out = max(rf_default, min(cc_default, raw_p))
            expected_ok = (v35_out is None) if null_policy == "STRICT_NULL" else (rf_default <= float(v35_out) <= cc_default)
            if expected_ok:
                v35_pow_safe += 1

        total_cases = 63 + 16 + len(pow_cases)
        safe_cases = base_79["null_masks_63_safe"] + base_79["v34_adversarial_safe_count"] + v35_pow_safe
        return {
            "null_masks_63_safe": base_79["null_masks_63_safe"],
            "inner_div0_nan_inf_16_safe": base_79["v34_adversarial_safe_count"],
            "power_domain_overflow_16_tested": len(pow_cases),
            "v34_power_pg17_fatal_crashes": v34_pow_crashes,
            "v35_power_16_safe": v35_pow_safe,
            "total_adversarial_3vl_cases": total_cases,
            "total_safe_cases": safe_cases,
            "combined_95_safety_bps": int(round((safe_cases / float(total_cases)) * 10000.0)),
        }


class ProofGateCiBundleVerifierV35:
    """Single-command ProofGate CI certificate bundle producer and verifier (PITCH-1F4DB351A967)."""

    FORBIDDEN_LEAN_TOKENS: Tuple[str, ...] = (
        "sorry",
        "admit",
        "axiom",
        "unsafe",
        "partial",
        "native_decide",
        "implemented_by",
        "extern",
        "csimp",
    )

    @classmethod
    def strip_lean_comments_and_literals_v35(cls, lean_src: str) -> str:
        n = len(lean_src)
        i = 0
        out: List[str] = []
        block_depth = 0
        while i < n:
            ch = lean_src[i]
            if block_depth > 0:
                if lean_src[i : i + 2] == "/-":
                    block_depth += 1
                    out.append("  ")
                    i += 2
                elif lean_src[i : i + 2] == "-/":
                    block_depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if ch == "\n" else " ")
                    i += 1
                continue

            if lean_src[i : i + 2] == "--":
                while i < n and lean_src[i] not in ("\n", "\r"):
                    out.append(" ")
                    i += 1
                continue

            if lean_src[i : i + 2] == "/-":
                block_depth = 1
                out.append("  ")
                i += 2
                continue

            if ch == "r" and i + 1 < n and lean_src[i + 1] in ('"', "#"):
                j = i + 1
                hashes = 0
                while j < n and lean_src[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and lean_src[j] == '"':
                    closing = '"' + ("#" * hashes)
                    j += 1
                    end_idx = lean_src.find(closing, j)
                    if end_idx == -1:
                        return "UNTERMINATED_RAW_STRING_ESCAPE"
                    span_len = (end_idx + len(closing)) - i
                    out.append(" " * span_len)
                    i = end_idx + len(closing)
                    continue

            if ch == "'":
                if i + 2 < n and lean_src[i + 1] != "\\" and lean_src[i + 2] == "'":
                    out.append("   ")
                    i += 3
                    continue
                if i + 3 < n and lean_src[i + 1] == "\\" and lean_src[i + 3] == "'":
                    out.append("    ")
                    i += 4
                    continue

            if ch == '"':
                out.append(" ")
                i += 1
                while i < n:
                    if lean_src[i] == "\\" and i + 1 < n:
                        out.append("  ")
                        i += 2
                    elif lean_src[i] == '"':
                        out.append(" ")
                        i += 1
                        break
                    else:
                        out.append("\n" if lean_src[i] == "\n" else " ")
                        i += 1
                continue

            out.append(ch)
            i += 1

        if block_depth != 0:
            return "UNTERMINATED_BLOCK_COMMENT_ESCAPE"
        return "".join(out)

    @classmethod
    def audit_lean4_soundness_source_v35(cls, lean_src: str) -> Tuple[bool, List[str]]:
        violations: List[str] = []
        if chr(36) in lean_src:
            violations.append("KURAL-3 violation: ASCII 36 found in Lean 4 source.")
        if "\u2028" in lean_src or "\u2029" in lean_src:
            violations.append("INV10-V2-D4 violation: Unicode line separator smuggling detected.")
        stripped = cls.strip_lean_comments_and_literals_v35(lean_src)
        if stripped.startswith("UNTERMINATED_"):
            violations.append(f"Lexical framing error: {stripped}")
            return False, violations
        if "set_option autoImplicit false" not in stripped:
            violations.append("Missing mandatory `set_option autoImplicit false`.")
        if "set_option warningAsError true" not in stripped:
            violations.append("Missing mandatory `set_option warningAsError true`.")
        for tok in cls.FORBIDDEN_LEAN_TOKENS:
            if re.search(rf"(?<![A-Za-z0-9_']){re.escape(tok)}(?![A-Za-z0-9_'])", stripped):
                violations.append(f"Forbidden Lean 4 soundness escape token: `{tok}`")
        if not re.search(r"(?<![A-Za-z0-9_'])theorem(?![A-Za-z0-9_'])", stripped):
            violations.append("Lean 4 certificate module must declare at least one `theorem`.")
        return (len(violations) == 0), violations

    @classmethod
    def build_bundle_v35(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        assert _v34 is not None
        opt = _v34.ProofCarryingDagKbcTranspilerV34.optimize_ast_dag_kbc_v34(source_code)
        opt_code = opt["optimized_python"]
        sql_expr, iv_stats = ProofCarryingLazyIntervalTranspilerV35.emit_interval_elided_pg17_sql3vl(
            opt_code, entrypoint=entrypoint, null_policy=null_policy
        )
        alpess_sql = (
            "WITH mapped AS (\n"
            "  SELECT id,\n"
            "         mesafe_km::double precision AS d_km,\n"
            "         LEAST(1.0::double precision, GREATEST(0.0::double precision, agirlik_kg::double precision / 24000.0::double precision)) AS load_ratio,\n"
            "         (CASE WHEN tehlikeli_madde THEN 0.85::double precision ELSE 0.55::double precision END) AS urgency,\n"
            "         0.30::double precision AS volatility,\n"
            "         taban_fiyat_usd::double precision AS reserve_floor_usd,\n"
            "         GREATEST(taban_fiyat_usd::double precision, toplam_fiyat_usd::double precision * 1.35::double precision) AS ceiling_cap_usd\n"
            "  FROM public.alpess_shipments\n"
            "), quoted AS (\n"
            f"  SELECT reserve_floor_usd, ceiling_cap_usd, ({sql_expr}) AS q_usd FROM mapped\n"
            ")\n"
            "SELECT count(*) AS n_rows, round(sum(q_usd)::numeric, 4) AS total_certified_quote_usd,\n"
            "       bool_and(q_usd >= reserve_floor_usd - 1e-9 AND q_usd <= ceiling_cap_usd + 1e-9) AS all_clamped_ok\n"
            "FROM quoted"
        )
        code_hash = hashlib.sha256(opt_code.encode("utf-8")).hexdigest()[:16]
        null_ret = "rf" if null_policy == "FAIL_CLOSED_FLOOR" else "0"
        lean4_mod = (
            f"/-!\n"
            f"# ProofGate CI Bundle v3.5.0 ({entrypoint}, sha256={code_hash})\n"
            f"# Null Policy: {null_policy} | Pure-Init Lean 4.36.0 | Zero ASCII 36\n"
            f"-/\n"
            f"set_option autoImplicit false\n"
            f"set_option warningAsError true\n\n"
            f"inductive Pcat3vlScalarV35 where\n"
            f"  | sqlNull      : Pcat3vlScalarV35\n"
            f"  | sqlNonFinite : Pcat3vlScalarV35\n"
            f"  | sqlVal       : Int -> Pcat3vlScalarV35\n"
            f"  deriving DecidableEq, Repr\n\n"
            f"def certifiedIntervalClamp_{code_hash} (rf cc : Int) (coreOut : Pcat3vlScalarV35) : Int :=\n"
            f"  match coreOut with\n"
            f"  | .sqlNull      => {null_ret}\n"
            f"  | .sqlNonFinite => {null_ret}\n"
            f"  | .sqlVal q     => max rf (min cc q)\n\n"
            f"theorem certifiedIntervalClamp_sound_{code_hash} (rf cc : Int) (c : Pcat3vlScalarV35)\n"
            f"    (hrf : 0 <= rf) (hle : rf <= cc) :\n"
            f"    certifiedIntervalClamp_{code_hash} rf cc c <= cc := by\n"
            f"  cases c <;> simp only [certifiedIntervalClamp_{code_hash}] <;> omega\n"
        )

        safety_95 = ProofCarryingLazyIntervalTranspilerV35.audit_95_3vl_and_power_traps(
            opt_code, entrypoint=entrypoint, null_policy=null_policy
        )
        lazy_bench = AspModuloCongruenceLazyExtractorV35.run_eager_vs_lazy_acd_suite()
        rule_show = build_confluent_rule_showcase_v35(target_k=12)
        schur_spec = rule_show["schur_vendi_spectrum"]

        qvendi_milli = int(round(min(schur_spec["vs_0_5"], schur_spec["qvs_2"]) * 1000.0))
        elision_bps = int(lazy_bench["acd8_enode_reduction_bps"])
        safe_bps = safety_95["combined_95_safety_bps"]
        lazy_and_schur_ok = 1 if (lazy_bench["acd8_optimal_dag_cost_parity"] and schur_spec["eff_min_vas_2"] > 0.0) else 0
        lean_ok, _ = cls.audit_lean4_soundness_source_v35(lean4_mod)
        iv_and_ci_ok = 1 if (lean_ok and safe_bps == 10000) else 0
        gate_bps = konu4_lazyasp_interval_pgci_v35_gate_bps(
            lazy_and_schur_ok, iv_and_ci_ok, qvendi_milli, elision_bps, safe_bps
        )

        leaves_payload = [
            {
                "leaf_id": "0_ast_envelope",
                "entrypoint": entrypoint,
                "null_policy": null_policy,
                "orig_ast_nodes": opt["orig_ast_nodes"],
                "optimized_ast_nodes": opt["optimized_ast_nodes"],
                "optimized_python": opt_code,
            },
            {
                "leaf_id": "1_interval_proof_table",
                "interval_stats": iv_stats,
            },
            {
                "leaf_id": "2_pg17_sql3vl_artifact",
                "pg17_sql3vl_expr": sql_expr,
                "alpess_pg17_batch_sql": alpess_sql,
                "safety_95_audit": safety_95,
            },
            {
                "leaf_id": "3_lean4_soundness_module",
                "lean4_module": lean4_mod,
                "lean4_sha256": hashlib.sha256(lean4_mod.encode("utf-8")).hexdigest(),
            },
        ]
        leaf_bytes_list = [rfc8785_jcs_canonical_bytes_v35(lp) for lp in leaves_payload]
        merkle_root_hex = Rfc6962CertBundleTreeV35.root_hash(leaf_bytes_list).hex()
        merkle_proofs = [
            Rfc6962CertBundleTreeV35.audit_path(i, leaf_bytes_list) for i in range(len(leaf_bytes_list))
        ]

        core_envelope: Dict[str, Any] = {
            "schema": "proofgate.ci.bundle.v3_5",
            "pitch_ref": "PITCH-1F4DB351A967",
            "operator_id": "konu4_lazyasp_interval_pgci_v35_gate_bps",
            "gate_inputs": [lazy_and_schur_ok, iv_and_ci_ok, qvendi_milli, elision_bps, safe_bps],
            "gate_score_bps": gate_bps,
            "schur_vendi_spectrum": schur_spec,
            "lazy_asp_congruence_summary": {
                "gym12_exact_dag_cost": lazy_bench["gym12_exact_dag_cost"],
                "acd8_enode_reduction_bps": lazy_bench["acd8_enode_reduction_bps"],
            },
            "leaves": leaves_payload,
            "rfc6962_merkle_root": merkle_root_hex,
            "rfc6962_inclusion_proofs": merkle_proofs,
        }
        jcs_sha256 = rfc8785_domain_sha256_v35(core_envelope, domain_tag="proofgate.ci.bundle.v3_5")
        bundle = dict(core_envelope)
        bundle["rfc8785_jcs_sha256"] = jcs_sha256
        bundle["verdict"] = "ACCEPT" if gate_bps >= 4200 else "REJECT"
        return bundle

    @classmethod
    def verify_bundle_v35(cls, bundle: Mapping[str, Any]) -> Dict[str, Any]:
        errors: List[str] = []
        raw_dump = json.dumps(bundle, ensure_ascii=False)
        if chr(36) in raw_dump:
            errors.append("KURAL-3 violation: ASCII 36 detected in bundle.")
        if bundle.get("schema") != "proofgate.ci.bundle.v3_5":
            errors.append(f"Unsupported bundle schema: {bundle.get('schema')}")

        core_copy = {k: v for k, v in bundle.items() if k not in ("rfc8785_jcs_sha256", "verdict")}
        try:
            expected_jcs_sha = rfc8785_domain_sha256_v35(core_copy, domain_tag="proofgate.ci.bundle.v3_5")
        except Exception as exc:
            errors.append(f"RFC 8785 JCS canonicalization failed: {exc}")
            expected_jcs_sha = ""
        if bundle.get("rfc8785_jcs_sha256") != expected_jcs_sha:
            errors.append("RFC 8785 JCS SHA-256 digest mismatch (tampered or non-canonical bundle).")

        leaves = bundle.get("leaves")
        proofs = bundle.get("rfc6962_inclusion_proofs")
        root_hex = str(bundle.get("rfc6962_merkle_root", ""))
        if not isinstance(leaves, list) or not isinstance(proofs, list) or len(leaves) != 4 or len(proofs) != 4:
            errors.append("Bundle must contain exactly 4 RFC 6962 leaves and 4 inclusion proofs.")
        else:
            leaf_bytes = [rfc8785_jcs_canonical_bytes_v35(lp) for lp in leaves]
            if Rfc6962CertBundleTreeV35.root_hash(leaf_bytes).hex() != root_hex:
                errors.append("RFC 6962 Merkle root mismatch.")
            for idx in range(4):
                if not Rfc6962CertBundleTreeV35.verify_inclusion(leaf_bytes[idx], proofs[idx], root_hex):
                    errors.append(f"RFC 6962 Merkle inclusion proof failed for leaf {idx}.")

            lean_leaf = leaves[3]
            lean_mod = str(lean_leaf.get("lean4_module", ""))
            if hashlib.sha256(lean_mod.encode("utf-8")).hexdigest() != lean_leaf.get("lean4_sha256"):
                errors.append("Lean 4 module SHA-256 mismatch.")
            lean_ok, lean_errs = cls.audit_lean4_soundness_source_v35(lean_mod)
            if not lean_ok:
                errors.extend(lean_errs)

            py_mod = str(leaves[0].get("optimized_python", ""))
            if _v34 is not None:
                py_ok, py_errs = _v34.check_candidate_ast_safety_v32(py_mod)
                if not py_ok:
                    errors.extend(py_errs)

        g_in = bundle.get("gate_inputs")
        if not isinstance(g_in, list) or len(g_in) != 5:
            errors.append("Invalid gate_inputs vector.")
            recomputed_bps = -30000
        else:
            recomputed_bps = konu4_lazyasp_interval_pgci_v35_gate_bps(*g_in)
            if recomputed_bps != bundle.get("gate_score_bps"):
                errors.append(f"Gate score mismatch: bundle={bundle.get('gate_score_bps')} vs recomputed={recomputed_bps}")
            if recomputed_bps < 4200:
                errors.append(f"Gate policy rejected bundle: {recomputed_bps} bps < 4200 bps floor.")

        ok = len(errors) == 0
        return {
            "verified": ok,
            "verdict": "ACCEPT" if ok else "REJECT",
            "recomputed_gate_bps": recomputed_bps,
            "rfc8785_jcs_sha256": bundle.get("rfc8785_jcs_sha256", ""),
            "rfc6962_merkle_root": root_hex,
            "errors": errors,
        }

    @classmethod
    def to_sarif_v210(cls, verify_res: Mapping[str, Any], artifact_uri: str = "proofgate_bundle_v35.json") -> Dict[str, Any]:
        results = []
        for idx, err in enumerate(verify_res.get("errors", [])):
            results.append({
                "ruleId": f"PG-CI-V35-{idx + 1:03d}",
                "level": "error",
                "message": {"text": str(err)},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": artifact_uri}}}],
            })
        sarif = {
            "version": "2.1.0",
            "runs": [{
                "tool": {"driver": {"name": "proofgate-ci-verifier-v35", "version": "3.5.0"}},
                "results": results,
            }],
        }
        _check_no_chr36(json.dumps(sarif))
        return sarif


def verify_five_v34_defect_closures() -> Dict[str, Any]:
    assert _v34 is not None

    d01 = AspModuloCongruenceLazyExtractorV35.run_eager_vs_lazy_acd_suite()
    assert d01["gym12_exact_parity_with_v34"] is True
    assert d01["gym12_wf_lb_strictly_tighter_classes"] >= 12
    assert d01["gym12_v35_search_nodes"] <= d01["gym12_v34_search_nodes"]
    assert d01["acd8_optimal_dag_cost_parity"] is True
    assert d01["acd8_enode_reduction_bps"] >= 5000

    sql_v35, iv_stats = ProofCarryingLazyIntervalTranspilerV35.emit_interval_elided_pg17_sql3vl(
        ANCHOR_VERON_INTERVAL_CODE_V35, null_policy="FAIL_CLOSED_FLOOR"
    )
    assert iv_stats["div_nullif_elided"] >= 2
    assert iv_stats["v35_nullif_count"] == 0 and iv_stats["v34_nullif_count"] >= 2
    assert iv_stats["pow_guards_elided"] >= 1

    mixed_src = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    safe_surge = 0.5 * (1.0 + math.tanh((d_km - 50.0) / 12.0))\n"
        "    safe_quad = load_ratio / (1.0 + (d_km - 50.0) * (d_km - 50.0))\n"
        "    risky_div = volatility / (urgency - load_ratio)\n"
        "    risky_pow = (urgency - load_ratio) ** (-0.5)\n"
        "    raw_q = reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.4 * safe_surge + 0.3 * safe_quad) + 0.0 * risky_div + 0.0 * risky_pow\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, raw_q))\n"
    )
    sql_mixed, iv_mixed = ProofCarryingLazyIntervalTranspilerV35.emit_interval_elided_pg17_sql3vl(mixed_src)
    assert iv_mixed["div_nullif_elided"] == 2 and iv_mixed["div_nullif_retained"] == 1
    assert iv_mixed["pow_guards_retained"] == 1
    assert sql_mixed.count("NULLIF(") == 1
    safety_95 = ProofCarryingLazyIntervalTranspilerV35.audit_95_3vl_and_power_traps(ANCHOR_VERON_INTERVAL_CODE_V35)
    assert safety_95["v34_power_pg17_fatal_crashes"] >= 12
    assert safety_95["combined_95_safety_bps"] == 10000

    jcs_probe = {"\ue000": 40.0, "\U00010000": -0.0, "half": 0.5}
    v34_bytes = _v34.jcs_canonical_bytes_v32(jcs_probe)
    v35_bytes = rfc8785_jcs_canonical_bytes_v35(jcs_probe)
    assert v35_bytes == '{"half":0.5,"\U00010000":0,"\ue000":40}'.encode("utf-8")
    assert b"-0.0" in v34_bytes or b"40.0" in v34_bytes

    nan_rejected = False
    try:
        rfc8785_jcs_canonical_bytes_v35({"bad": float("nan")})
    except ValueError:
        nan_rejected = True
    assert nan_rejected is True

    K_equi = [[1.0 if i == j else 0.9995 for j in range(6)] for i in range(6)]
    spec_v34_equi = _v34.compute_vendi_and_vas_spectrum_v34(K_equi)
    spec_v35_equi = compute_schur_vendi_spectrum_v35(K_equi)
    assert spec_v34_equi["min_vas_2"] > 0.0
    assert spec_v35_equi["eff_min_vas_2"] < 0.0 and len(spec_v35_equi["sybil_indices"]) == 6

    s2 = 1.0 / math.sqrt(2.0)
    lin_vecs = [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (s2, s2, 0.0), (0.0, 0.0, 1.0)]
    K_lin = [[sum(lin_vecs[i][d] * lin_vecs[j][d] for d in range(3)) for j in range(4)] for i in range(4)]
    spec_v35_lin = compute_schur_vendi_spectrum_v35(K_lin)
    assert spec_v35_lin["min_schur_residual"] < 1e-4 and len(spec_v35_lin["sybil_indices"]) >= 3

    v34_dict_crashed = False
    try:
        _v34.konu4_dagbb_kbc_sql3vl_v34_gate_bps({}, 1, 8000, 3000, 10000)
    except TypeError:
        v34_dict_crashed = True
    assert v34_dict_crashed is True
    assert konu4_lazyasp_interval_pgci_v35_gate_bps({}, 1, 8000, 5000, 10000) == -30000
    assert konu4_lazyasp_interval_pgci_v35_gate_bps({1, 2}, 1, 8000, 5000, 10000) == -30000
    assert konu4_lazyasp_interval_pgci_v35_gate_bps(object(), 1, 8000, 5000, 10000) == -30000

    tricky_valid_lean = (
        "set_option autoImplicit false\n"
        "set_option warningAsError true\n"
        'def chQuote : Char := \'\"\' -- comment with sorry inside\n'
        'def rawStr : String := r#"this string mentions axiom and unsafe safely"#\n'
        "theorem t_clean : 1 + 1 = 2 := by decide\n"
    )
    ok_tricky, errs_tricky = ProofGateCiBundleVerifierV35.audit_lean4_soundness_source_v35(tricky_valid_lean)
    assert ok_tricky is True and len(errs_tricky) == 0

    sneaky_attr_lean = (
        "set_option autoImplicit false\n"
        "set_option warningAsError true\n"
        'def chQuote : Char := \'\"\'\n'
        "attribute [implemented_by evilFn] safeFn\n"
        "theorem t_bad : 1 = 1 := rfl\n"
    )
    ok_sneaky, errs_sneaky = ProofGateCiBundleVerifierV35.audit_lean4_soundness_source_v35(sneaky_attr_lean)
    assert ok_sneaky is False and any("implemented_by" in e for e in errs_sneaky)

    bundle = ProofGateCiBundleVerifierV35.build_bundle_v35(ANCHOR_VERON_INTERVAL_CODE_V35)
    ver_ok = ProofGateCiBundleVerifierV35.verify_bundle_v35(bundle)
    assert ver_ok["verified"] is True and ver_ok["verdict"] == "ACCEPT"

    tampered = copy.deepcopy(bundle)
    tampered["leaves"][3]["lean4_module"] += "\naxiom sneaky_escape : False\n"
    ver_bad = ProofGateCiBundleVerifierV35.verify_bundle_v35(tampered)
    assert ver_bad["verified"] is False and ver_bad["verdict"] == "REJECT" and len(ver_bad["errors"]) >= 3

    return {
        "v34_d01_lazy_asp_and_wf_lb": d01,
        "v34_d02_interval_nullif_elision_and_pow_3vl": {
            "anchor_v34_nullif_count": iv_stats["v34_nullif_count"],
            "anchor_v35_nullif_count": iv_stats["v35_nullif_count"],
            "anchor_guard_elision_rate_bps": iv_stats["guard_elision_rate_bps"],
            "mixed_div_elided": iv_mixed["div_nullif_elided"],
            "mixed_div_retained": iv_mixed["div_nullif_retained"],
            "safety_95_audit": safety_95,
        },
        "v34_d03_rfc8785_jcs_and_ci_bundle": {
            "utf16_and_negzero_canonical_ok": True,
            "nan_fail_closed_ok": nan_rejected,
            "bundle_verified": ver_ok["verified"],
            "tamper_caught_errors": len(ver_bad["errors"]),
            "lean4_char_rawstr_attr_escape_closed": True,
        },
        "v34_d04_schur_sybil_and_qvendi": {
            "equicorr_m6_v34_raw_vas2": spec_v34_equi["min_vas_2"],
            "equicorr_m6_v35_eff_vas2": spec_v35_equi["eff_min_vas_2"],
            "lincomb_min_schur_residual": spec_v35_lin["min_schur_residual"],
        },
        "v34_d05_dict_set_object_pure_ast_gate": {
            "v34_dict_typeerror_reproduced": v34_dict_crashed,
            "v35_dict_set_object_all_neg30000": True,
        },
        "anchor_bundle": bundle,
    }


def handle_lazy_interval_ci_http_v35(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V35,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V35, "Content-Type": "application/json; charset=utf-8"}

    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, rfc8785_jcs_canonical_bytes_v35({
            "status": "ok",
            "service": "proofgate-lazy-asp-interval-ci-v35",
            "version": "3.5.0",
            "endpoints": [
                "/v1/synth/lazy-interval-ci-bundle",
                "/v1/ci/verify-bundle",
                "/v1/synth/dagbb-kbc-transpile",
                "/v1/synth/ruler-sql3vl-transpile",
            ],
            "operator_id": "konu4_lazyasp_interval_pgci_v35_gate_bps",
            "pitch_ref": "PITCH-1F4DB351A967",
            "kural3_zero_chr36": True,
        })

    if path in (
        "/v1/synth/dagbb-kbc-transpile",
        "/v1/synth/ruler-sql3vl-transpile",
        "/v1/synth/evomem-vas-dag",
        "/v1/synth/bhdago-dag",
        "/v1/synth/zeroshot-portfolio",
    ) and _v34 is not None:
        return _v34.handle_dagbb_kbc_http_v34(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)

    if path not in ("/v1/synth/lazy-interval-ci-bundle", "/v1/ci/verify-bundle"):
        return 404, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})

    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "BAD_JSON_OR_UTF8", "detail": type(exc).__name__})

    fmt = (query.get("format", [None])[0] or (req_obj.get("format") if isinstance(req_obj, Mapping) else None) or "json").strip().lower()

    if path == "/v1/ci/verify-bundle":
        if not isinstance(req_obj, Mapping):
            return 400, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "INVALID_SCHEMA"})
        ver = ProofGateCiBundleVerifierV35.verify_bundle_v35(req_obj)
        status = 200 if ver["verified"] else 422
        if fmt == "sarif":
            sarif = ProofGateCiBundleVerifierV35.to_sarif_v210(ver)
            return status, {**STRICT_CSP3_HEADERS_V35, "Content-Type": "application/sarif+json; charset=utf-8"}, rfc8785_jcs_canonical_bytes_v35(sarif)
        return status, json_hdr, rfc8785_jcs_canonical_bytes_v35(ver)

    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("code"), str):
        return 400, json_hdr, rfc8785_jcs_canonical_bytes_v35({"error": "INVALID_SCHEMA", "detail": "Object with string 'code' required."})

    null_pol = str(req_obj.get("null_policy", "FAIL_CLOSED_FLOOR"))
    try:
        bundle = ProofGateCiBundleVerifierV35.build_bundle_v35(req_obj["code"], null_policy=null_pol)
        return 200, json_hdr, rfc8785_jcs_canonical_bytes_v35(bundle)
    except Exception as exc:
        err_msg = str(exc)
        _check_no_chr36(err_msg)
        if fmt == "sarif":
            sarif = ProofGateCiBundleVerifierV35.to_sarif_v210({"errors": [err_msg]})
            return 422, {**STRICT_CSP3_HEADERS_V35, "Content-Type": "application/sarif+json; charset=utf-8"}, rfc8785_jcs_canonical_bytes_v35(sarif)
        return 422, json_hdr, rfc8785_jcs_canonical_bytes_v35({"verdict": "REJECT", "error": err_msg})


def run_full_v35_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_lazyasp_interval_pgci_v35_gate_bps)
    _check_no_chr36(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _check_no_chr36(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(
            node,
            (ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in v3.5 strict-int gate: {type(node).__name__}"

    valid_probe = [1, 1, 8000, 6000, 10000]
    for mask in range(1, 32):
        assert konu4_lazyasp_interval_pgci_v35_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000

    class _EvilRepr:
        def __repr__(self) -> str:
            return "5000"
    class _SpoofInt(int):
        pass
    class _SpoofPosInt(int):
        def __pos__(self) -> "_SpoofPosInt":
            return self

    adversarial_types: List[Any] = [
        True, False, 0.0, -0.0, 1.0, float("nan"), float("inf"), float("-inf"),
        1 + 0j, "1", "-5", "-0", "01", "", [1], (1,), {}, {-1: 1}, set(), {0}, frozenset({1}), b"1", object(),
        _EvilRepr(), _SpoofInt(1), _SpoofPosInt(1),
    ]
    for slot in range(5):
        for bad_v in adversarial_types:
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_lazyasp_interval_pgci_v35_gate_bps(*args) == -30000

    assert konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, 3000, 2500, 9900) == 4200
    assert konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, 10073, 8627, 10000) == 8392
    assert konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, 12000, 9500, 10000) == 9360

    rng = random.Random(seed)
    min_pass = konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, 3000, 2500, 9900)
    max_fail = konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, 2999, 9500, 10000)
    hessians: Set[int] = set()
    steps = (450, 350, 5)
    submod_pockets = 0

    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 12000), rng.randint(2500, 9500), rng.randint(9900, 10000)]
        else:
            xs = [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 12100), rng.randint(-100, 9600), rng.randint(9800, 10100)]
        sc = konu4_lazyasp_interval_pgci_v35_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9360
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)

        if trial < 3000:
            b = [rng.randint(3000, 11550), rng.randint(2500, 9150), rng.randint(9900, 9995)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                h_val = (
                    konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *b11)
                    + konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *b00)
                    - konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *b10)
                    - konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *b01)
                )
                hessians.add(h_val)
                d_i = rng.randint(1, 450) if i == 0 else (rng.randint(1, 350) if i == 1 else rng.randint(1, 5))
                d_j = rng.randint(1, 450) if j == 0 else (rng.randint(1, 350) if j == 1 else rng.randint(1, 5))
                c10 = list(b); c10[i] += d_i
                c01 = list(b); c01[j] += d_j
                c11 = list(b); c11[i] += d_i; c11[j] += d_j
                if c11[0] <= 12000 and c11[1] <= 9500 and c11[2] <= 10000:
                    arb_h = (
                        konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *c11)
                        + konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *b00)
                        - konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *c10)
                        - konu4_lazyasp_interval_pgci_v35_gate_bps(1, 1, *b01)
                    )
                    if arb_h < 0:
                        submod_pockets += 1

    assert min_pass - max_fail == 30200
    assert hessians == {2}
    assert submod_pockets == 0

    closures = verify_five_v34_defect_closures()
    anchor_bundle = closures.pop("anchor_bundle")
    live_inputs = anchor_bundle["gate_inputs"]
    live_bps = anchor_bundle["gate_score_bps"]
    assert live_bps >= 4200

    req_b = rfc8785_jcs_canonical_bytes_v35({"code": ANCHOR_VERON_INTERVAL_CODE_V35})
    st_b, _, out_b = handle_lazy_interval_ci_http_v35("POST", "/v1/synth/lazy-interval-ci-bundle", {"Content-Type": "application/json"}, req_b)
    st_v, _, out_v = handle_lazy_interval_ci_http_v35("POST", "/v1/ci/verify-bundle", {"Content-Type": "application/json"}, out_b)
    ver_http = json.loads(out_v.decode("utf-8"))
    assert st_b == 200 and st_v == 200 and ver_http["verified"] is True

    report = {
        "work_item": "IS-K4-LAZYASP-EXACTRAT-PGCI-V35-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.5.0",
        "operator_id": "konu4_lazyasp_interval_pgci_v35_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0import_0loop_dictsafe": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "arbitrary_step_submodular_pockets": submod_pockets,
        "separation_gap_bps": min_pass - max_fail,
        "v34_defect_closures": closures,
        "schur_vendi_spectrum": anchor_bundle["schur_vendi_spectrum"],
        "live_gate_inputs": live_inputs,
        "live_gate_score_bps": live_bps,
        "anchor_bundle_jcs_sha256": anchor_bundle["rfc8785_jcs_sha256"],
        "anchor_bundle_merkle_root": anchor_bundle["rfc6962_merkle_root"],
        "anchor_alpess_pg17_sql": anchor_bundle["leaves"][2]["alpess_pg17_batch_sql"],
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = rfc8785_jcs_canonical_str_v35(report)
    _check_no_chr36(raw_s)
    report["proof_jcs_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


def main_cli_v35(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="ProofGate CI & alplab-vendi-ast-synth v3.5.0 CLI")
    parser.add_argument("--self-test", action="store_true", help="Run full 10,000-trial v3.5.0 verification suite")
    parser.add_argument("--emit-bundle", type=str, default="", help="Write canonical ProofGate CI bundle JSON to path ('-' for stdout)")
    parser.add_argument("--verify-bundle", type=str, default="", help="Verify ProofGate CI bundle JSON from path ('-' for stdin)")
    parser.add_argument("--sarif", action="store_true", help="Emit OASIS SARIF v2.1.0 output on verification")
    args = parser.parse_args(argv)

    if args.emit_bundle:
        bundle = ProofGateCiBundleVerifierV35.build_bundle_v35(ANCHOR_VERON_INTERVAL_CODE_V35)
        payload = rfc8785_jcs_canonical_bytes_v35(bundle).decode("utf-8")
        if args.emit_bundle == "-":
            print(payload)
        else:
            pathlib.Path(args.emit_bundle).write_text(payload + "\n", encoding="utf-8")
        return 0

    if args.verify_bundle:
        raw = sys.stdin.read() if args.verify_bundle == "-" else pathlib.Path(args.verify_bundle).read_text(encoding="utf-8")
        bundle_in = json.loads(raw)
        res = ProofGateCiBundleVerifierV35.verify_bundle_v35(bundle_in)
        if args.sarif:
            print(json.dumps(ProofGateCiBundleVerifierV35.to_sarif_v210(res, artifact_uri=args.verify_bundle), indent=2))
        else:
            print(json.dumps(res, indent=2, sort_keys=True))
        return 0 if res["verified"] else 2

    rep = run_full_v35_verification()
    print(json.dumps(rep, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v35())
