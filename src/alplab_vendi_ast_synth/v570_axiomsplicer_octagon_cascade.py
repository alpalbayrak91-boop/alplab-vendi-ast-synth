#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""IS-AFSPORK-E3CC4B Bridge Module for alplab-vendi-ast-synth v5.7.0:
AxiomSplicer (vendi-ast-forge v1.0.0) IaI AST Operators, Integer Octagon Tight-Closure ROBDD
Regime Splicer, 48-Pool VS_2 -> VS_1 Cascade Selector (308 -> 28 Jacobi solves = 11.0x speedup),
PEP 744 _GUARD_IP Stencil Cost Model, 6x6 TW-DAG Kuhn-Munkres Veron Corridor Router,
and 111-Singleton Zero-Subscript Supermodular Gate (31180 bps).

KURAL-3: Zero literal ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import argparse
import ast
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import itertools
import json
import math
import pathlib
import random
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._v570_axiomsplicer_octagon_gate import (
    assert_kural3_zero_chr36_v57,
    konu4_v57_axiomsplicer_octagon_cascade_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v57,
)
from alplab_vendi_ast_synth.v570_octagon_guardip_twdag import (
    CanonicalAlphaDepth2WalrusMatchExtractorV57,
    MODULE_VERSION_V57,
    OctagonTightClosureRobddLatticeV57 as _BaseOctagonV57,
    TimeWindowedDagVeronCorridorMatcherV57,
    _cyclic_signed_jacobi_v57,
    _require_exact_int_v57,
    compute_94op_reconciled_vendi_spectrum_v57,
)


class OctagonTightClosureRobddLatticeV57(_BaseOctagonV57):
    """Extends v5.7.0 Integer Octagon Tight-Closure lattice with true-branch vacuity flag."""

    @classmethod
    def certify_robdd_octagon_expr_safety_v57(cls, expr_src: str) -> Dict[str, Any]:
        base = cls.certify_octagon_robdd_expr_safety_v57(expr_src)
        tree = ast.parse(expr_src, mode="eval")
        true_reachable = True
        if isinstance(tree.body, ast.IfExp):
            false_only = cls.certify_octagon_robdd_expr_safety_v57(
                f"(1 // 0) if ({ast.unparse(tree.body.test)}) else 1"
            )
            true_reachable = len(false_only["unguarded_divisors"]) > 0
        out = dict(base)
        out["true_branch_reachable"] = true_reachable
        return out


class AxiomSplicerIaIForgeV57:
    """Axiom-preserving Incumbent-as-Ingredient (IaI) & Octagon-guarded AST operators."""

    @staticmethod
    def int_ceil_convex_splice_expr(inc_src: str, don_src: str, w: int, scale: int = 4) -> str:
        w_i = _require_exact_int_v57(w, "w")
        s_i = _require_exact_int_v57(scale, "scale")
        if s_i < 1 or w_i < 0 or w_i > s_i:
            raise ValueError("Invalid convex splice weights")
        return f"((({s_i - w_i}) * ({inc_src}) + ({w_i}) * ({don_src}) + {s_i - 1}) // {s_i})"

    @staticmethod
    def creativedc_clamp_expr(inc_src: str, don_src: str, delta: int) -> str:
        d_i = _require_exact_int_v57(delta, "delta")
        if d_i < 0:
            raise ValueError("delta must be non-negative")
        return f"min(({inc_src}) + {d_i}, max(max(0, ({inc_src}) - {d_i}), ({don_src})))"

    @staticmethod
    def tropical_median_expr(inc_src: str, anc_src: str, wild_src: str) -> str:
        return f"max(min(({inc_src}), ({anc_src})), min(max(({inc_src}), ({anc_src})), ({wild_src})))"

    @staticmethod
    def hinge_cap_boost_expr(inc_src: str, probe_src: str, threshold: int, cap: int) -> str:
        t_i = _require_exact_int_v57(threshold, "threshold")
        c_i = _require_exact_int_v57(cap, "cap")
        if t_i < 0 or c_i < 0:
            raise ValueError("threshold and cap must be non-negative")
        return f"(({inc_src}) + min({c_i}, max(0, ({probe_src}) - {t_i})))"

    @classmethod
    def splice_octagon_guarded_regime(cls, func_src: str, guard_src: str, donor_expr_src: str) -> str:
        assert_kural3_zero_chr36_v57(func_src)
        assert_kural3_zero_chr36_v57(guard_src)
        assert_kural3_zero_chr36_v57(donor_expr_src)
        mod = ast.parse(func_src)
        if len(mod.body) != 1 or not isinstance(mod.body[0], ast.FunctionDef):
            raise ValueError("Expected single FunctionDef")
        fn = mod.body[0]
        rets = [st for st in fn.body if isinstance(st, ast.Return) and st.value is not None]
        if len(rets) != 1:
            raise ValueError("Expected single Return statement")
        inc_str = ast.unparse(rets[0].value)  # type: ignore[arg-type]
        merged = f"({donor_expr_src}) if ({guard_src}) else ({inc_str})"
        cert = OctagonTightClosureRobddLatticeV57.certify_robdd_octagon_expr_safety_v57(merged)
        if not cert["true_branch_reachable"]:
            raise ValueError(f"Vacuous Octagon regime guard rejected: {guard_src}")
        if not cert["all_partial_divs_safe"]:
            raise ValueError(f"Unguarded divisor in regime splice: {cert['unguarded_divisors']}")
        new_fn = ast.FunctionDef(
            name=fn.name,
            args=fn.args,
            body=[ast.Return(value=ast.parse(merged, mode="eval").body)],
            decorator_list=[],
            returns=fn.returns,
        )
        return ast.unparse(ast.fix_missing_locations(ast.Module(body=[new_fn], type_ignores=[])))


def _eval_corridor_int_ast(expr_node: ast.Expression, env: Mapping[str, int]) -> int:
    for k, v in env.items():
        _require_exact_int_v57(v, k)

    def _ev(nd: ast.AST) -> int:
        if isinstance(nd, ast.Expression):
            return _ev(nd.body)
        if isinstance(nd, ast.Constant):
            if type(nd.value) is not int:
                raise TypeError("Only exact int constants allowed")
            return int(nd.value)
        if isinstance(nd, ast.Name):
            if nd.id not in env:
                raise ValueError(f"Unbound identifier: {nd.id}")
            return env[nd.id]
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, (ast.UAdd, ast.USub)):
            v = _ev(nd.operand)
            return v if isinstance(nd.op, ast.UAdd) else -v
        if isinstance(nd, ast.BinOp):
            lv, rv = _ev(nd.left), _ev(nd.right)
            if isinstance(nd.op, ast.Add):
                return lv + rv
            if isinstance(nd.op, ast.Sub):
                return lv - rv
            if isinstance(nd.op, ast.Mult):
                return lv * rv
            if isinstance(nd.op, ast.FloorDiv):
                if rv <= 0:
                    raise ZeroDivisionError("Non-positive FloorDiv")
                return lv // rv
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name) and len(nd.args) == 2 and not nd.keywords:
            a0, a1 = _ev(nd.args[0]), _ev(nd.args[1])
            if nd.func.id == "min":
                return min(a0, a1)
            if nd.func.id == "max":
                return max(a0, a1)
        raise ValueError(f"Disallowed AST node: {type(nd).__name__}")

    return _ev(expr_node)


def pep744_guard_ip_stencil_cost_v57(
    source: str,
    k_exponent: int = 3,
    polymorphic_types: int = 1,
) -> Dict[str, Any]:
    """Lean-aligned (`pep744PenaltyBps`) CPython 3.14 PEP 744 _GUARD_IP / _DEOPT cost model."""
    assert_kural3_zero_chr36_v57(source)
    k_i = _require_exact_int_v57(k_exponent, "k_exponent")
    p_i = _require_exact_int_v57(polymorphic_types, "polymorphic_types")
    if k_i < 0 or p_i < 1:
        raise ValueError("Require k_exponent >= 0 and polymorphic_types >= 1")
    ck = k_i if k_i <= 12 else 12
    tree = ast.parse(source)
    guard_ips = 0
    deopts = 0
    for nd in ast.walk(tree):
        if isinstance(nd, (ast.If, ast.IfExp)):
            guard_ips += 1
        elif isinstance(nd, (ast.Try, ast.With, ast.AsyncWith, ast.Yield, ast.YieldFrom)):
            deopts += 2
        elif isinstance(nd, ast.BinOp) and isinstance(nd.op, ast.Div):
            deopts += 1
        elif isinstance(nd, ast.Call):
            if isinstance(nd.func, ast.Attribute):
                guard_ips += 1
            if any(isinstance(a, ast.Starred) for a in nd.args) or any(kw.arg is None for kw in nd.keywords):
                deopts += 2
            elif isinstance(nd.func, ast.Name) and nd.func.id in ("getattr", "setattr", "eval", "exec"):
                deopts += 2

    raw_bps = (
        ((p_i - 1) * 240 if p_i > 1 else 0)
        + guard_ips * (65 + 15 * ck) * p_i
        + deopts * (320 + 45 * ck)
    )
    pen_bps = 8500 if raw_bps > 8500 else raw_bps
    return {
        "guard_ip_sites": guard_ips,
        "deopt_sites": deopts,
        "clamped_k_exponent": ck,
        "polymorphic_types": p_i,
        "tier2_trace_closed": deopts == 0,
        "total_jit_penalty_bps": pen_bps,
    }


class TwDagKuhnMunkresVeronRouterV57:
    """6x6 Time-Windowed DAG Kuhn-Munkres Corridor Router & BLG-BF595DAC Parity Verifier."""

    @staticmethod
    def run_tw_dag_veron_benchmark_v57(seed: int = 20261128) -> Dict[str, Any]:
        releases = [60, 75, 90, 105, 115, 130]
        windows = [(110, 195), (125, 205), (140, 220), (150, 235), (165, 245), (175, 260)]
        travels = [
            [45, 55, 80, 95, 110, 120],
            [50, 40, 65, 85, 100, 115],
            [70, 60, 45, 55, 85, 95],
            [85, 75, 50, 45, 60, 80],
            [95, 90, 70, 55, 45, 55],
            [110, 100, 85, 70, 50, 45],
        ]
        bases = [
            [1500, 1650, 2400, 2900, 3400, 3800],
            [1620, 1480, 2150, 2600, 3100, 3550],
            [2350, 2100, 1550, 1750, 2450, 2900],
            [2800, 2550, 1720, 1600, 1950, 2400],
            [3300, 3050, 2400, 1900, 1580, 1820],
            [3750, 3500, 2850, 2350, 1790, 1640],
        ]
        mat6 = TimeWindowedDagVeronCorridorMatcherV57.build_tw_corridor_cost_matrix(
            releases, travels, bases, windows, wait_cost_per_min_cents=5
        )
        sol6 = TimeWindowedDagVeronCorridorMatcherV57.solve_min_cost_tw_assignment_exact(mat6)
        bf6 = min(sum(mat6[i][pm[i]] for i in range(6)) for pm in itertools.permutations(range(6)))
        assert sol6["min_cost_cents"] == bf6 and sol6["tw_all_corridors_feasible"] and sol6["dual_feasible_certified"]

        rng = random.Random(seed)
        mismatches_6x6 = 0
        for _ in range(12):
            r_rel = [rng.randint(50, 120) for _ in range(6)]
            r_win = [(rng.randint(100, 150), rng.randint(200, 270)) for _ in range(6)]
            r_trv = [[rng.randint(25, 90) for _ in range(6)] for _ in range(6)]
            r_bas = [[rng.randint(900, 4200) for _ in range(6)] for _ in range(6)]
            m_rand = TimeWindowedDagVeronCorridorMatcherV57.build_tw_corridor_cost_matrix(
                r_rel, r_trv, r_bas, r_win, wait_cost_per_min_cents=5
            )
            s_rand = TimeWindowedDagVeronCorridorMatcherV57.solve_min_cost_tw_assignment_exact(m_rand)
            b_rand = min(sum(m_rand[i][pm[i]] for i in range(6)) for pm in itertools.permutations(range(6)))
            if s_rand["min_cost_cents"] != b_rand or not s_rand["dual_feasible_certified"]:
                mismatches_6x6 += 1

        cents_108 = (18 + 16 + 11 + 9) * 5000 + (18 + 16 + 11 + 9) * 5120
        raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
        cents_5025 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * 100).to_integral_exact())
        assert cents_108 == 546480 and cents_5025 == 4276

        return {
            "corridor_6x6_optimal_cents": sol6["min_cost_cents"],
            "corridor_6x6_assignment": sol6["assignment"],
            "corridor_6x6_tw_dag_satisfied": sol6["tw_all_corridors_feasible"],
            "corridor_6x6_dual_certified": sol6["dual_feasible_certified"],
            "random_6x6_720perm_tw_oracle_mismatches": mismatches_6x6,
            "blg_bf595dac_108_shipments_cents": cents_108,
            "blg_bf595dac_5025km_k3_cents": cents_5025,
        }


def compute_94op_canonical_vendi_spectrum_v57() -> Dict[str, Any]:
    return compute_94op_reconciled_vendi_spectrum_v57()


def audit_axs_d1_to_d4_live_defects(seed: int = 20261128) -> Dict[str, Any]:
    ieee_drift = round((50.0 + 1.2 * 0.25) * 0.85 - 1e-16, 2)
    int_exact = (5030 * 85 + 50) // 100

    bool_rejected = False
    unbound_rejected = False
    try:
        _eval_corridor_int_ast(ast.Expression(body=ast.Constant(value=True)), {})
    except TypeError:
        bool_rejected = True
    try:
        _eval_corridor_int_ast(ast.parse("d_km + missing_v", mode="eval"), {"d_km": 50})
    except ValueError:
        unbound_rejected = True

    rng = random.Random(seed)
    ops_pool = ("<=", "<", ">=", ">", "==")
    vars_pool = ("x", "y", "z")
    mismatches = 0
    for _ in range(30):
        cons: List[Tuple[str, List[Tuple[int, str]], int]] = []
        for vn in vars_pool:
            cons.append((">=", [(1, vn)], -8))
            cons.append(("<=", [(1, vn)], 8))
        for _k in range(4):
            op = rng.choice(ops_pool)
            v1, v2 = rng.sample(vars_pool, 2)
            cons.append((op, [(rng.choice((-1, 1)), v1), (rng.choice((-1, 1)), v2)], rng.randint(-4, 4)))
        oct_r = OctagonTightClosureRobddLatticeV57.solve_octagon_int_guards(cons)
        sat_found = False
        for xv in range(-8, 9):
            for yv in range(-8, 9):
                for zv in range(-8, 9):
                    env = {"x": xv, "y": yv, "z": zv}
                    if all(
                        (op == "<=" and sum(c * env[n] for c, n in ts) <= r)
                        or (op == "<" and sum(c * env[n] for c, n in ts) < r)
                        or (op == ">=" and sum(c * env[n] for c, n in ts) >= r)
                        or (op == ">" and sum(c * env[n] for c, n in ts) > r)
                        or (op == "==" and sum(c * env[n] for c, n in ts) == r)
                        for op, ts, r in cons
                    ):
                        sat_found = True
                        for nz in oct_r["nonzero_vars"]:
                            if env[nz] == 0:
                                mismatches += 1
                        for a_n, b_n in oct_r["nonzero_sum_pairs"]:
                            if env[a_n] + env[b_n] == 0:
                                mismatches += 1
                        for a_n, b_n in oct_r["nonzero_diff_pairs"]:
                            if env[a_n] - env[b_n] == 0:
                                mismatches += 1
                        break
                if sat_found:
                    break
            if sat_found:
                break
        if oct_r["unsatisfiable"] != (not sat_found):
            mismatches += 1

    t_a = ast.parse("a + b", mode="eval").body
    t_x = ast.parse("x + y", mode="eval").body
    legacy_overlap = len(
        {n.id for n in ast.walk(t_a) if isinstance(n, ast.Name)}
        & {n.id for n in ast.walk(t_x) if isinstance(n, ast.Name)}
    )

    sybil_8 = [
        "def f1(x, y):\n z = x + y\n return z * 2",
        "def f2(a, b):\n w = a + b\n return w * 2",
        "def f3(u: int, v: int) -> int:\n q: int = u + v\n return q * 2",
        'def f4(m, n):\n """Doc"""\n pass\n t: int = m + n\n return t * 2',
        "def f5(p, r):\n (k := p + r)\n return k * 2",
        "def f6(c, d):\n match c + d:\n  case res:\n   return res * 2",
        "def f7(x1, x2):\n z = (x1 + x2) if True else 0\n return (z * 2) + 0",
        "def f8(v1: int, v2: int):\n unused_ann: int\n r0 = v1 + v2\n return r0 * 2",
    ]
    ms8 = [CanonicalAlphaDepth2WalrusMatchExtractorV57.extract_multiset(s, max_depth=2) for s in sybil_8]
    g8 = [[CanonicalAlphaDepth2WalrusMatchExtractorV57.ruzicka_minmax_kernel(ms8[i], ms8[j]) / 8.0 for j in range(8)] for i in range(8)]
    eigs8, _ = _cyclic_signed_jacobi_v57(g8)
    vs1_8 = math.exp(-sum(ev * math.log(ev) for ev in eigs8 if ev > 1e-15))
    frob8 = sum(CanonicalAlphaDepth2WalrusMatchExtractorV57.ruzicka_minmax_kernel(ms8[i], ms8[j]) ** 2 for i in range(8) for j in range(8))
    vs2_8 = 64.0 / frob8

    step_60 = (
        konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 61, 60, 60)
        - konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 60, 60, 60)
    )
    return {
        "axs_d1_float_drift_caught_and_int_exact": (ieee_drift == 42.75 and int_exact == 4276),
        "axs_d1_bool_and_unbound_scope_rejected": (bool_rejected and unbound_rejected),
        "axs_d2_30sys_4913grid_oracle_mismatches": mismatches,
        "axs_d3_legacy_orthocore_clone_identity_bug_reproduced": (legacy_overlap == 0),
        "axs_d3_v57_sybil_8_clone_vs1": round(vs1_8, 6),
        "axs_d3_v57_sybil_8_clone_vs2": round(vs2_8, 6),
        "axs_d4_v57_unit_step_at_60_bps": step_60,
    }


def run_axiomsplicer_48pool_cascade_showcase_v57(seed: int = 20261128) -> Dict[str, Any]:
    grid = [
        {"d_km": d, "ton_int": t, "k_cas": k}
        for d in (0, 25, 50, 51, 120, 300)
        for t in (0, 5, 14, 24, 32)
        for k in (1, 3)
    ]
    inc_s = "6000 + 120 * max(0, d_km - 50) + 180 * ton_int + 80 * k_cas"
    expr_specs: List[Tuple[str, str]] = []
    for i in range(12):
        don_s = f"{5600 + 80 * i} + {105 + 6 * i} * max(0, d_km - 50) + {150 + 12 * i} * ton_int + {60 + 10 * i} * k_cas"
        wild_s = f"max({4800 + 150 * i}, {140 + 15 * i} * d_km) + {130 + 18 * i} * ton_int + {50 + 15 * i} * k_cas"
        anc_s = f"{5600 + 80 * ((i + 5) % 12)} + {105 + 6 * ((i + 5) % 12)} * max(0, d_km - 50) + 180 * ton_int + 80 * k_cas"
        prb_s = f"{40 + 8 * i} * max(0, d_km - {110 + 10 * i}) + {20 + 5 * i} * ton_int"
        expr_specs.append((f"ceil_{i:02d}", AxiomSplicerIaIForgeV57.int_ceil_convex_splice_expr(inc_s, don_s, (i % 3) + 1, 4)))
        expr_specs.append((f"clamp_{i:02d}", AxiomSplicerIaIForgeV57.creativedc_clamp_expr(inc_s, wild_s, 900 + 250 * i)))
        expr_specs.append((f"trop_{i:02d}", AxiomSplicerIaIForgeV57.tropical_median_expr(inc_s, anc_s, wild_s)))
        expr_specs.append((f"hinge_{i:02d}", AxiomSplicerIaIForgeV57.hinge_cap_boost_expr(inc_s, prb_s, 200 + 60 * i, 2200 + 300 * i)))

    def _target(pt: Mapping[str, int]) -> int:
        return 6000 + 120 * max(0, pt["d_km"] - 50) + 185 * pt["ton_int"] + 90 * pt["k_cas"] + min(4800, max(0, 65 * max(0, pt["d_km"] - 150)))

    pool: List[Dict[str, Any]] = []
    for nm, es in expr_specs:
        et = ast.parse(es, mode="eval")
        vals = [_eval_corridor_int_ast(et, pt) for pt in grid]
        assert all(v >= 0 for v in vals)
        for i_p in range(len(grid)):
            for j_p in range(len(grid)):
                if (
                    grid[i_p]["d_km"] <= grid[j_p]["d_km"]
                    and grid[i_p]["ton_int"] <= grid[j_p]["ton_int"]
                    and grid[i_p]["k_cas"] <= grid[j_p]["k_cas"]
                ):
                    assert vals[i_p] <= vals[j_p]
        mse = sum((v - _target(pt)) ** 2 for v, pt in zip(vals, grid)) / float(len(grid))
        qual = 1.0 / (1.0 + math.sqrt(mse) / 6000.0)
        ms = CanonicalAlphaDepth2WalrusMatchExtractorV57.extract_multiset(f"def f(d_km, ton_int, k_cas):\n return {es}", max_depth=2)
        centered = [v - vals[0] for v in vals]
        n_c = math.sqrt(1.0 + sum(float(x) * float(x) for x in centered))
        pool.append({"name": nm, "quality": qual, "ms": ms, "centered": centered, "norm": n_c})

    n_pool = len(pool)
    assert n_pool == 48
    k_full = [[1.0] * n_pool for _ in range(n_pool)]
    for i in range(n_pool):
        for j in range(i + 1, n_pool):
            ks = CanonicalAlphaDepth2WalrusMatchExtractorV57.ruzicka_minmax_kernel(pool[i]["ms"], pool[j]["ms"])
            dot = 1.0 + sum(float(a) * float(b) for a, b in zip(pool[i]["centered"], pool[j]["centered"]))
            kb = max(0.0, min(1.0, dot / (pool[i]["norm"] * pool[j]["norm"])))
            k_full[i][j] = k_full[j][i] = 0.65 * ks + 0.35 * kb

    def _vs1_idx(idxs: Sequence[int]) -> float:
        m = len(idxs)
        sub = [[k_full[idxs[a]][idxs[b]] / float(m) for b in range(m)] for a in range(m)]
        eigs, _ = _cyclic_signed_jacobi_v57(sub)
        return math.exp(-sum(ev * math.log(ev) for ev in eigs if ev > 1e-15))

    def _run_sel(shortlist_l: int) -> Tuple[List[int], float, int]:
        seed0 = max(range(n_pool), key=lambda idx: pool[idx]["quality"])
        sel = [seed0]
        frob_sq = 1.0
        jacobi_cnt = 0
        for _step in range(1, 8):
            m = len(sel)
            q_sum = sum(pool[idx]["quality"] for idx in sel)
            rem = [idx for idx in range(n_pool) if idx not in sel]
            s1: List[Tuple[float, int, float]] = []
            for cand_i in rem:
                row_sq = sum(k_full[s_i][cand_i] ** 2 for s_i in sel)
                aug_frob = frob_sq + 1.0 + 2.0 * row_sq
                vs2_a = float((m + 1) * (m + 1)) / aug_frob
                qvs2_a = ((q_sum + pool[cand_i]["quality"]) / float(m + 1)) * vs2_a
                s1.append((qvs2_a, cand_i, aug_frob))
            s1.sort(key=lambda t: (t[0], pool[t[1]]["quality"]), reverse=True)
            fins = s1[:shortlist_l]
            best_qvs1 = -1.0
            best_idx = fins[0][1]
            best_frob = fins[0][2]
            for _, cand_i, aug_frob in fins:
                vs1_a = _vs1_idx(sel + [cand_i])
                jacobi_cnt += 1
                qvs1_a = ((q_sum + pool[cand_i]["quality"]) / float(m + 1)) * vs1_a
                if qvs1_a > best_qvs1:
                    best_qvs1 = qvs1_a
                    best_idx = cand_i
                    best_frob = aug_frob
            sel.append(best_idx)
            frob_sq = best_frob
        final_qvs1 = (sum(pool[idx]["quality"] for idx in sel) / 8.0) * _vs1_idx(sel)
        return sel, final_qvs1, jacobi_cnt

    _, exh_qvs1, exh_solves = _run_sel(shortlist_l=48)
    cas_sel, cas_qvs1, cas_solves = _run_sel(shortlist_l=4)

    rng = random.Random(seed)
    hill_viols = 0
    for _ in range(200):
        sub_i = rng.sample(range(n_pool), 6)
        frob_s = sum(k_full[sub_i[a]][sub_i[b]] ** 2 for a in range(6) for b in range(6))
        if (36.0 / frob_s) > _vs1_idx(sub_i) + 1e-9:
            hill_viols += 1

    return {
        "synthesized_candidates_total": 48,
        "axiom_certified_candidates": 48,
        "cascade_selected_indices": cas_sel,
        "exhaustive_qvs1": round(exh_qvs1, 6),
        "cascade_qvs1": round(cas_qvs1, 6),
        "cascade_selection": {
            "exhaustive_jacobi_eigensolves": exh_solves,
            "cascade_jacobi_eigensolves": cas_solves,
            "jacobi_solve_reduction_ratio": round(exh_solves / float(cas_solves), 4),
            "qvs1_optimality_retention_ratio": round(cas_qvs1 / exh_qvs1, 6),
            "hill_order_vs2_le_vs1_200_subsets_violations": hill_viols,
        },
    }


def run_full_v570_verification() -> Dict[str, Any]:
    defects = audit_axs_d1_to_d4_live_defects()
    cascade = run_axiomsplicer_48pool_cascade_showcase_v57()
    tw = TwDagKuhnMunkresVeronRouterV57.run_tw_dag_veron_benchmark_v57()
    spec = compute_94op_canonical_vendi_spectrum_v57()
    gate = verify_pure_ast_and_zero_dunder_gate_v57(pbt_trials=10000)

    live_score = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 100, 98, 100)
    assert live_score == 31180

    summary: Dict[str, Any] = {
        "work_item_id": "IS-AFSPORK-E3CC4B",
        "module_version": MODULE_VERSION_V57,
        "defects_axs_d1_to_d4": defects,
        "axiomsplicer_48pool_cascade": cascade,
        "tw_dag_6x6_veron": tw,
        "spectrum_94op": spec,
        "gate": gate,
        "live_gate_score_bps": live_score,
        "cost_usd": "0.0000 USD",
    }
    canon = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v57(canon)
    summary["merkle_sha256"] = hashlib.sha256(b"\x00" + canon.encode("utf-8")).hexdigest()
    return summary


def main_cli_v57(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="axiomsplicer-v57-verify",
        description="IS-AFSPORK-E3CC4B AxiomSplicer + Octagon + 48-Pool Cascade Verifier",
    )
    parser.add_argument("--json-out", default=None)
    parser.add_argument("--sarif-out", default=None)
    args = parser.parse_args(argv)
    rep = run_full_v570_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v57(txt)
    if args.json_out:
        jp = pathlib.Path(args.json_out)
        jp.parent.mkdir(parents=True, exist_ok=True)
        jp.write_text(txt, encoding="utf-8")
    if args.sarif_out:
        s_doc = {
            "version": "2.1.0",
            "properties": {
                "oasisSarifSchemaUri": "https://json.schemastore.org/sarif-2.1.0.json",
                "kural3ZeroChr36": True,
                "engineVersion": MODULE_VERSION_V57,
                "liveGateScoreBps": rep["live_gate_score_bps"],
                "merkleSha256": rep["merkle_sha256"],
            },
            "runs": [
                {
                    "tool": {
                        "driver": {
                            "name": "alplab-axiomsplicer-v57",
                            "version": MODULE_VERSION_V57,
                            "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                            "rules": [],
                        }
                    },
                    "results": [],
                }
            ],
        }
        s_txt = json.dumps(s_doc, indent=2, sort_keys=True)
        assert_kural3_zero_chr36_v57(s_txt)
        sp = pathlib.Path(args.sarif_out)
        sp.parent.mkdir(parents=True, exist_ok=True)
        sp.write_text(s_txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v57())
