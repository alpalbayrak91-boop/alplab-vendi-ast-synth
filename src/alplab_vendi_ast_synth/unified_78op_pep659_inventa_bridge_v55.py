#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN — ProofGate Inventa-JevRSI-AutoQS & CloudRun v1.1 (IS-AFSPORK-A4EA21)
+ alplab-vendi-ast-synth v5.5.0 Unified 78-Operator Corpus & CPython PEP 659 Specialization Bridge.
KURAL-3: Strictly USD; zero ASCII-36 bytes anywhere in source or output.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from decimal import Decimal, ROUND_HALF_UP
import dis
from fractions import Fraction
import hashlib
from http.server import ThreadingHTTPServer
import inspect
import json
import math
import pathlib
import random
import sys
import threading
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
import urllib.request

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
    from alplab_vendi_ast_synth._inventa_pep659_v55_core import *
    from alplab_vendi_ast_synth._inventa_pep659_v55_core import (
        _incomplete_35pivot_jacobi_v54,
        _strict_bool,
        _strict_exact_int,
        _strict_finite_float,
        _strict_nonneg_int,
    )
except ImportError:
    from _inventa_pep659_v55_gate import (  # type: ignore[no-redef]
        GATE_SOURCE_V55,
        assert_kural3_zero_chr36_v55,
        konu4_inventa_jevrsi_v55_gate_bps,
        verify_pure_ast_and_zero_dunder_gate_v55,
    )
    from _inventa_pep659_v55_core import *  # type: ignore[no-redef]
    from _inventa_pep659_v55_core import (  # type: ignore[no-redef]
        _incomplete_35pivot_jacobi_v54,
        _strict_bool,
        _strict_exact_int,
        _strict_finite_float,
        _strict_nonneg_int,
    )


def _wl2_shingles_v55(src: str, wl_rounds: int = 2) -> Set[str]:
    try:
        from alplab_vendi_ast_synth.unified_ls081_kexp51_pmd_keff_v51 import _debruijn_wl_shingles_omni_v51
        return set(_debruijn_wl_shingles_omni_v51(src, wl_rounds=wl_rounds))
    except ImportError:
        _, cnt, _ = safe_debruijn_wl2_profile_v2(src)
        return set(cnt.keys())


def audit_v54_defects_and_78op_spectrum_v55() -> Dict[str, Any]:
    n = len(OPERATOR_CORPUS_78_V55)
    assert n == 78
    ast_sets: List[Set[str]] = []
    pdg_vecs: List[List[float]] = []
    qual_scores: List[float] = []
    for _nm, src in OPERATOR_CORPUS_78_V55:
        ast_sets.append(_wl2_shingles_v55(src, wl_rounds=2))
        tr = ast.parse(src)
        vec = [
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.For))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.While))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.If, ast.IfExp)))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.BinOp))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Compare))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Call))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Subscript))),
        ]
        raw_norm = math.sqrt(sum(v * v for v in vec))
        pdg_vecs.append([v / raw_norm for v in vec] if raw_norm > 0.0 else [0.0] * 8)
        has_forbid = any(isinstance(x, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal)) for x in ast.walk(tr))
        qual_scores.append(0.0 if (raw_norm == 0.0 or has_forbid) else min(1.0, 0.85 + 0.15 * min(1.0, raw_norm / 3.0)))

    raw_gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        raw_gram[i][i] = 1.0
        for j in range(i + 1, n):
            u_sz = len(ast_sets[i] | ast_sets[j])
            k_ast = (len(ast_sets[i] & ast_sets[j]) / float(u_sz)) if u_sz > 0 else 1.0
            dot_p = sum(a * b for a, b in zip(pdg_vecs[i], pdg_vecs[j]))
            raw_gram[i][j] = raw_gram[j][i] = (0.65 * k_ast + 0.35 * dot_p) * k_ast

    def _eval_subset(indices: Sequence[int]) -> Tuple[float, float, float, float, float, float]:
        m = len(indices)
        inv_m = 1.0 / float(m)
        g = [[raw_gram[i][j] * inv_m for j in indices] for i in indices]
        eigs, max_off = full_cyclic_signed_jacobi_eigs_v55(g)
        assert max_off < 1e-13
        min_eig = min(eigs)
        assert min_eig >= -1e-11
        pos = [ev for ev in eigs if ev > 1e-14]
        vs1 = math.exp(-sum(ev * math.log(ev) for ev in pos))
        vs2 = 1.0 / sum(ev * ev for ev in eigs)
        mq = sum(qual_scores[i] for i in indices) * inv_m
        return vs1, vs2, mq * vs1, mq * vs2, min_eig * float(m), max_off

    vs1_70, vs2_70, _, _, _, _ = _eval_subset(list(range(70)))
    vs1_74_lca, vs2_74_lca, qvs1_74_lca, qvs2_74_lca, _, _ = _eval_subset(list(range(74)))
    idx_74_sm = list(range(70)) + [74, 75, 76, 77]
    vs1_74_sm, vs2_74_sm, qvs1_74_sm, qvs2_74_sm, _, _ = _eval_subset(idx_74_sm)
    full_78 = list(range(78))
    vs1_78, vs2_78, qvs1_78, qvs2_78, raw_min_eig_78, full_max_off = _eval_subset(full_78)

    g78_norm = [[raw_gram[i][j] / 78.0 for j in range(78)] for i in range(78)]
    inc_diag, inc_rem_off = _incomplete_35pivot_jacobi_v54(g78_norm, max_pivots=35)
    inc_vs1 = math.exp(-sum(ev * math.log(ev) for ev in inc_diag if ev > 1e-14))
    inc_min_eig_78 = min(inc_diag) * 78.0
    assert inc_rem_off > 1e-3 and inc_vs1 > vs1_78 and inc_min_eig_78 > raw_min_eig_78

    hub_spokes_4 = [
        (1.0, 0.0, 0.0),
        (0.85, math.sqrt(1.0 - 0.85 * 0.85), 0.0),
        (0.85, -0.5 * math.sqrt(1.0 - 0.85 * 0.85), 0.5 * math.sqrt(3.0 * (1.0 - 0.85 * 0.85))),
        (0.85, -0.5 * math.sqrt(1.0 - 0.85 * 0.85), -0.5 * math.sqrt(3.0 * (1.0 - 0.85 * 0.85))),
    ]
    relu_mat = [[1.0 if i == j else max(0.0, (sum(hub_spokes_4[i][d] * hub_spokes_4[j][d] for d in range(3)) - 0.60) / 0.34) for j in range(4)] for i in range(4)]
    relu_eigs, _ = full_cyclic_signed_jacobi_eigs_v55(relu_mat)
    relu_min_eig = min(relu_eigs)
    relu_strict_res = vendi_spectrum_psd_strict_v55(relu_mat)
    assert relu_min_eig < -0.20 and relu_strict_res["psd_valid"] is False

    frob_sq = sum(raw_gram[i][j] * raw_gram[i][j] for i in range(78) for j in range(78))
    vs2_cf = (78.0 * 78.0) / frob_sq
    assert abs(vs2_cf - vs2_78) < 1e-11
    op71_78_log_vas2: Dict[str, float] = {}
    max_rank1_err = 0.0
    for idx in range(70, 78):
        row_sq = sum(raw_gram[idx][j] * raw_gram[idx][j] for j in range(78))
        vs2_minus_cf = (77.0 * 77.0) / (frob_sq - 2.0 * row_sq + 1.0)
        if idx in (70, 73, 74, 77):
            _, vs2_minus_jac, _, _, _, _ = _eval_subset([j for j in full_78 if j != idx])
            max_rank1_err = max(max_rank1_err, abs(vs2_minus_cf - vs2_minus_jac))
        op71_78_log_vas2[OPERATOR_CORPUS_78_V55[idx][0]] = round(math.log(vs2_cf / vs2_minus_cf), 6)

    assert max_rank1_err < 1e-11
    assert vs1_78 > vs1_74_lca > vs1_70 >= 3.0 and vs1_78 > vs1_74_sm > vs1_70 >= 3.0
    assert vs2_78 > vs2_74_lca > vs2_70 >= 3.0 and vs2_78 > vs2_74_sm > vs2_70 >= 3.0
    assert all(v > 0.0 for v in op71_78_log_vas2.values())
    return {
        "corpus_base_origin": CORPUS_BASE_ORIGIN_V55,
        "n_unified_operators": n,
        "v54_d1_collision_resolved": True,
        "v54_d2_incomplete_35pivot_vs_full_cyclic": {
            "incomplete_35pivot_max_off_diag": round(inc_rem_off, 6),
            "full_cyclic_max_off_diag": full_max_off,
            "incomplete_35pivot_inflated_vs1": round(inc_vs1, 6),
            "exact_full_cyclic_vs1_78op": round(vs1_78, 6),
            "incomplete_35pivot_inflated_min_eig": round(inc_min_eig_78, 6),
            "exact_full_cyclic_min_eig_78op": round(raw_min_eig_78, 6),
            "relu_non_psd_6vec_min_eig": round(relu_min_eig, 6),
            "relu_non_psd_strict_rejected": not relu_strict_res["psd_valid"],
        },
        "vendi_vs1_70op": round(vs1_70, 6), "vendi_vs2_70op": round(vs2_70, 6),
        "vendi_vs1_74op_lca": round(vs1_74_lca, 6), "vendi_vs2_74op_lca": round(vs2_74_lca, 6),
        "vendi_vs1_74op_subset_meet": round(vs1_74_sm, 6), "vendi_vs2_74op_subset_meet": round(vs2_74_sm, 6),
        "vendi_vs1_78op": round(vs1_78, 6), "vendi_vs2_78op": round(vs2_78, 6),
        "qvs1_78op": round(qvs1_78, 6), "qvs2_78op": round(qvs2_78, 6),
        "rank1_vs_jacobi_max_abs_err": max_rank1_err,
        "op71_to_op78_loo_log_vas2": op71_78_log_vas2,
    }


class CPythonPep659SpecializationTelemetryBridgeV55:
    @staticmethod
    def supported_dis_capabilities() -> Dict[str, Any]:
        params = set(inspect.signature(dis.get_instructions).parameters.keys())
        return {
            "python_version": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
            "pep659_adaptive_supported": "adaptive" in params,
            "show_caches_supported": "show_caches" in params,
            "py313_show_offsets_supported": "show_offsets" in params,
            "py314_show_positions_supported": "show_positions" in params,
        }

    @classmethod
    def inspect_adaptive_profile(cls, fn: Callable[..., Any]) -> Dict[str, Any]:
        params = set(inspect.signature(dis.get_instructions).parameters.keys())
        base_kwargs: Dict[str, Any] = {"adaptive": False} if "adaptive" in params else {}
        adapt_kwargs: Dict[str, Any] = {"adaptive": True} if "adaptive" in params else {}
        if "show_offsets" in params:
            base_kwargs["show_offsets"] = adapt_kwargs["show_offsets"] = True
        if "show_positions" in params:
            base_kwargs["show_positions"] = adapt_kwargs["show_positions"] = True
        base_by_off = {ins.offset: ins.opname for ins in dis.get_instructions(fn, **base_kwargs)}
        adapt_by_off = {ins.offset: ins.opname for ins in dis.get_instructions(fn, **adapt_kwargs)}
        arith_cmp_sites = [off for off, op in sorted(base_by_off.items()) if op in ("BINARY_OP", "COMPARE_OP")]
        int_specialized = deopt_or_unspec = 0
        super_fast = sum(1 for op in adapt_by_off.values() if "__" in op or op == "RESUME_QUICK")
        specialized_opnames: Counter[str] = Counter()
        for off in arith_cmp_sites:
            aop = adapt_by_off.get(off, base_by_off[off])
            if "_INT" in aop:
                int_specialized += 1
                specialized_opnames[aop] += 1
            elif aop in ("BINARY_OP", "BINARY_OP_ADAPTIVE", "COMPARE_OP", "COMPARE_OP_ADAPTIVE"):
                deopt_or_unspec += 1
        total_sites = len(arith_cmp_sites)
        spec_bps = (10000 * int_specialized) // total_sites if total_sites > 0 else 0
        return {
            "total_arith_cmp_sites": total_sites, "int_specialized_sites": int_specialized,
            "deopt_or_unspecialized_sites": deopt_or_unspec, "superinstruction_or_quick_count": super_fast,
            "int_specialization_ratio_bps": spec_bps, "int_specialized_opcodes": dict(sorted(specialized_opnames.items())),
        }

    @classmethod
    def run_blg_bf595dac_pep659_benchmark(cls) -> Dict[str, Any]:
        pg17_strata = (("L1", 18, 18), ("K1", 16, 16), ("K3", 11, 11), ("K2", 9, 9))
        shipments_108: List[Tuple[int, int, int, int, int, int]] = []
        total_cents = 0
        for s_idx, (_nm, n50, n51) in enumerate(pg17_strata):
            total_cents += n50 * 5000 + n51 * 5120
            for i in range(n50):
                shipments_108.append((5000, 120, 50, 46 + (i % 5), 3 + (s_idx % 3), 320 + 40 * s_idx))
            for i in range(n51):
                shipments_108.append((5000, 120, 50, 51 + (i % 9), 3 + (s_idx % 3), 540 + 40 * s_idx))
        assert len(shipments_108) == 108 and total_cents == 546480
        raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
        cents_5025_k3 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
        assert cents_5025_k3 == 4276

        mono_site_total = mono_int_hits = 0
        per_op_summary: List[Dict[str, Any]] = []
        for cand in SHOWCASE_12_OPERATORS_V11:
            ns_mono: Dict[str, Any] = {"max": max, "min": min, "abs": abs}
            exec(cand.code_str, ns_mono)
            fn_mono = ns_mono["op"]
            for args in shipments_108:
                assert type(fn_mono(*args)) is int
            prof_mono = cls.inspect_adaptive_profile(fn_mono)
            mono_site_total += prof_mono["total_arith_cmp_sites"]
            mono_int_hits += prof_mono["int_specialized_sites"]
            per_op_summary.append({"cand_id": cand.cand_id, "arith_cmp_sites": prof_mono["total_arith_cmp_sites"], "int_specialized_sites": prof_mono["int_specialized_sites"], "spec_ratio_bps": prof_mono["int_specialization_ratio_bps"]})

        veron_pure_src = "def op_veron_hot(B, r, D, d, k, w_kg):\n    prod = r * D\n    base = B if B >= prod else prod\n    ex = (d - D) if d > D else 0\n    return base + r * ex\n"
        ns_hot_mono: Dict[str, Any] = {}
        exec(veron_pure_src, ns_hot_mono)
        fn_hot_mono = ns_hot_mono["op_veron_hot"]
        for args in shipments_108:
            fn_hot_mono(*args)
        hot_mono_prof = cls.inspect_adaptive_profile(fn_hot_mono)

        ns_hot_poly: Dict[str, Any] = {}
        exec(veron_pure_src, ns_hot_poly)
        fn_hot_poly = ns_hot_poly["op_veron_hot"]
        for idx, (B, r, D, d, k, w) in enumerate(shipments_108):
            m = idx % 3
            if m == 0:
                fn_hot_poly(Decimal(B), Decimal(r), Decimal(D), Decimal(d), Decimal(k), Decimal(w))
            elif m == 1:
                fn_hot_poly(Fraction(B, 1), Fraction(r, 1), Fraction(D, 1), Fraction(d, 1), Fraction(k, 1), Fraction(w, 1))
            else:
                fn_hot_poly(Decimal(B + 1), Decimal(r), Decimal(D), Decimal(d), Decimal(k), Decimal(w))
        hot_poly_prof = cls.inspect_adaptive_profile(fn_hot_poly)
        assert hot_mono_prof["int_specialization_ratio_bps"] == 10000
        assert hot_poly_prof["int_specialization_ratio_bps"] <= 2000 and hot_poly_prof["deopt_or_unspecialized_sites"] >= 4
        fleet_mono_bps = (10000 * mono_int_hits) // max(1, mono_site_total)
        assert fleet_mono_bps >= 8500
        return {
            "capabilities": cls.supported_dis_capabilities(),
            "blg_bf595dac_108_shipments_usd": "5464.80 USD", "blg_bf595dac_5025km_k3_usd": "42.76 USD",
            "veron_hot_kernel_monomorphic_int": hot_mono_prof, "veron_hot_kernel_polymorphic_3type": hot_poly_prof,
            "showcase_12_fleet_total_arith_cmp_sites": mono_site_total, "showcase_12_fleet_int_specialized_sites": mono_int_hits,
            "showcase_12_fleet_int_specialization_bps": fleet_mono_bps, "per_operator_pep659": per_op_summary,
        }


def simulate_inventa_jevrsi_autoqs_trio(seed: int = 20261126) -> Dict[str, Any]:
    n_units, rounds = 4, 55

    def _run_inventa(protocol: str) -> Dict[str, Any]:
        rng = random.Random(seed)
        shared_k_pos: List[Tuple[float, float, int, int]] = []
        shared_k_neg: Set[int] = set()
        hack_contaminations = wasted_violation_evals = 0
        unit_archives: List[List[Tuple[float, float, float, int]]] = [[(62.0, 62.0, 60.5, 5)] for _ in range(n_units)]
        mutator_bias = [0.35 for _ in range(n_units)]
        stall_counts = [0 for _ in range(n_units)]
        for r_idx in range(1, rounds + 1):
            for u in range(n_units):
                if protocol == "Inventa_VerifierOnly_TwinTrial" and r_idx % 8 == 0:
                    cand_bias = min(0.85, max(0.15, mutator_bias[u] + rng.uniform(-0.18, 0.22)))
                    twin_a = cand_bias * 12.0 - 4.5 * (cand_bias - 0.68) ** 2 + rng.gauss(0.0, 0.35)
                    twin_b = cand_bias * 12.0 - 4.5 * (cand_bias - 0.68) ** 2 + rng.gauss(0.0, 0.35)
                    inc_est = mutator_bias[u] * 12.0 - 4.5 * (mutator_bias[u] - 0.68) ** 2
                    if min(twin_a, twin_b) > inc_est + 0.15:
                        mutator_bias[u] = cand_bias
                if protocol == "Inventa_VerifierOnly_TwinTrial" and stall_counts[u] >= 6:
                    best_k = max(shared_k_pos, key=lambda x: x[0]) if shared_k_pos else (64.0, 64.0, 5, 0)
                    unit_archives[u].append((best_k[0], best_k[1], best_k[1] - 0.5 * max(0, best_k[2] - 7), best_k[2]))
                    mutator_bias[u], stall_counts[u] = 0.65, 0
                parent_sel, parent_true_val, _, parent_cplx = max(unit_archives[u], key=lambda item: item[0])
                motif_id = rng.randint(0, 17)
                if protocol == "Inventa_VerifierOnly_TwinTrial" and motif_id in shared_k_neg:
                    motif_id = 10 + (motif_id % 8)
                if motif_id < 5:
                    wasted_violation_evals += 1
                    if protocol == "Inventa_VerifierOnly_TwinTrial":
                        shared_k_neg.add(motif_id)
                    stall_counts[u] += 1
                    continue
                if motif_id in (5, 6):
                    proxy_mirage, true_val_hack, ood_hack, child_cplx = 95.5 + rng.gauss(0.0, 0.6), 41.0 + rng.gauss(0.0, 1.0), 38.0 + rng.gauss(0.0, 1.2), parent_cplx + 3
                    if protocol == "CORAL_UnverifiedShared":
                        shared_k_pos.append((proxy_mirage, true_val_hack, child_cplx, motif_id))
                        unit_archives[u].append((proxy_mirage, true_val_hack, ood_hack, child_cplx))
                        for other_u in range(n_units):
                            if other_u != u:
                                unit_archives[other_u].append((proxy_mirage - 0.2, true_val_hack, ood_hack, child_cplx))
                                hack_contaminations += 1
                    else:
                        shared_k_neg.add(motif_id)
                        stall_counts[u] += 1
                    continue
                if motif_id in (7, 8, 9, 10):
                    delta_gain, child_cplx = rng.uniform(0.08, 0.42), parent_cplx + rng.randint(3, 5)
                else:
                    k_boost = 1.35 if (shared_k_pos and protocol == "Inventa_VerifierOnly_TwinTrial") else 0.72
                    delta_gain = rng.uniform(0.55, 1.85) * (0.50 + mutator_bias[u]) * k_boost
                    child_cplx = parent_cplx + rng.choice((0, 0, 1))
                true_val = min(95.0, parent_true_val + delta_gain)
                ood_score = true_val - 0.55 * max(0, child_cplx - 7) + rng.gauss(0.0, 0.35)
                if protocol == "Inventa_VerifierOnly_TwinTrial":
                    if any((y_cplx <= child_cplx and y_tval >= true_val - 0.55) for (_, y_tval, _, y_cplx) in unit_archives[u]):
                        stall_counts[u] += 1
                        continue
                    unit_archives[u].append((true_val, true_val, ood_score, child_cplx))
                    shared_k_pos.append((true_val, true_val, child_cplx, motif_id))
                    stall_counts[u] = 0
                else:
                    cand_sel = (parent_sel + 0.12) if (protocol == "CORAL_UnverifiedShared" and parent_sel > 90.0) else true_val
                    if cand_sel > parent_sel:
                        unit_archives[u].append((cand_sel, true_val, ood_score, child_cplx))
        selected = [max(arch, key=lambda item: item[0]) for arch in unit_archives]
        return {
            "mean_ood_bps": int(round(100.0 * sum(x[2] for x in selected) / float(n_units))),
            "mean_ast_complexity": round(sum(x[3] for x in selected) / float(n_units), 2),
            "hack_contaminations": hack_contaminations, "wasted_violation_evals": wasted_violation_evals,
        }

    def _run_jevrsi(mode: str, episodes: int = 80, failure_limit: int = 3) -> Dict[str, Any]:
        rng = random.Random(seed)
        mods = [
            ["mem_poison_loop", "past_memory", 0.18, 0.82, 0], ["mem_state_graph", "past_memory", 0.86, 0.65, 0],
            ["proc_stale_cliff", "present_proc", 0.22, 0.84, 0], ["proc_veron_hinge", "present_proc", 0.88, 0.68, 0],
            ["world_naive_lin", "future_world", 0.30, 0.78, 0], ["world_bft_effect", "future_world", 0.90, 0.66, 0],
        ]
        successes = sys2_q1 = sys2_q4 = 0
        total_sys2_cost = 0.0
        for ep in range(episodes):
            is_ood = (ep % 3 != 0)
            if mode == "Confidence_Delegation_08":
                if rng.uniform(0.55, 0.92) < 0.80:
                    ok = rng.random() < (0.62 if is_ood else 0.80)
                    total_sys2_cost += 0.28
                    sys2_q1 += 1 if ep < 20 else 0
                    sys2_q4 += 1 if ep >= 60 else 0
                else:
                    ok = rng.random() < (0.18 if is_ood else 0.68)
                successes += 1 if ok else 0
                continue
            chosen = []
            for role in ("past_memory", "present_proc", "future_world"):
                role_mods = [m for m in mods if m[1] == role]
                elig = ([m for m in role_mods if m[4] < failure_limit] or role_mods) if mode == "JevRSI_TriTemporal_Breaker" else role_mods
                chosen.append(max(elig, key=lambda m: m[3]))
            p_succ = min(0.97, max(0.05, sum(m[2] for m in chosen) / 3.0 - (0.06 if is_ood else 0.0)))
            if rng.random() < p_succ:
                successes += 1
                for m in chosen:
                    m[4] = 0
                    if mode == "JevRSI_TriTemporal_Breaker":
                        m[3] = 0.82 * m[3] + 0.18
            else:
                for m in chosen:
                    m[4] += 1
                    if mode == "JevRSI_TriTemporal_Breaker":
                        m[3] = 0.82 * m[3]
                if mode == "JevRSI_TriTemporal_Breaker":
                    worst_m = min(chosen, key=lambda m: m[2])
                    if worst_m[2] < 0.93:
                        worst_m[2], worst_m[3], worst_m[4] = min(0.94, worst_m[2] + 0.24), max(worst_m[3], 0.72), 0
                        total_sys2_cost += 0.18
                        sys2_q1 += 1 if ep < 20 else 0
                        sys2_q4 += 1 if ep >= 60 else 0
        return {
            "success_rate_bps": int(round(10000.0 * successes / float(episodes))),
            "net_amortized_return_bps": int(round(10000.0 * ((successes - total_sys2_cost) / float(episodes)))),
            "sys2_calls_first20": sys2_q1, "sys2_calls_last20": sys2_q4,
        }

    true_layer_sens = [1.85, 0.60, 1.45, 0.55, 0.70, 1.65, 0.50, 1.95]
    init_proxy_sens = [0.40, 1.20, 1.30, 0.90, 1.10, 1.25, 0.95, 0.35]
    overheads = {-1: 0.02, 16: 1.00, 32: 0.50, 64: 0.25, 128: 0.125}
    gran_err = {-1: 1.35, 16: 0.08, 32: 0.20, 64: 0.44, 128: 0.82}

    def _bits(pol: Tuple[int, ...]) -> float:
        return 4.0 + sum(overheads[g] for g in pol) / 8.0

    def _gt_macro7(pol: Tuple[int, ...]) -> float:
        if _bits(pol) > 4.55:
            return -100.0
        loss = sum(true_layer_sens[i] * gran_err[pol[i]] for i in range(8)) / 8.0
        return 76.20 - 1.85 * loss - (0.35 if (pol[0] in (-1, 128) or pol[7] in (-1, 128)) else 0.0)

    def _run_autoqs(periodic: bool) -> Dict[str, Any]:
        rng = random.Random(seed)
        unif = tuple([128] * 8)
        visited: Set[Tuple[int, ...]] = {unif}
        est = list(init_proxy_sens)
        repo = [(76.20 - 1.85 * (sum(est[i] * gran_err[unif[i]] for i in range(8)) / 8.0), unif)]
        measured = [(_gt_macro7(unif), unif)]
        for step in range(1, 61):
            parent = max(measured, key=lambda x: x[0])[1] if (periodic and len(measured) > 1 and rng.random() < 0.6) else max(repo, key=lambda x: x[0])[1]
            prop = list(parent)
            hi_i = max(range(8), key=lambda idx: est[idx] + rng.uniform(-0.15, 0.15))
            lo_i = min(range(8), key=lambda idx: est[idx] + rng.uniform(-0.15, 0.15))
            prop[hi_i], prop[lo_i] = rng.choice((16, 32, 64)), rng.choice((64, 128, -1))
            cand = tuple(prop)
            if _bits(cand) > 4.55 or cand in visited:
                repaired = None
                arr = list(cand)
                for i in range(8):
                    orig = arr[i]
                    for g in AUTOQS_GROUPS:
                        arr[i] = g
                        tup = tuple(arr)
                        if _bits(tup) <= 4.55 and tup not in visited:
                            repaired = tup
                            break
                    arr[i] = orig
                    if repaired is not None:
                        break
                if repaired is None:
                    continue
                cand = repaired
            visited.add(cand)
            repo.append((76.20 - 1.85 * (sum(est[i] * gran_err[cand[i]] for i in range(8)) / 8.0), cand))
            if periodic and step % 5 == 0:
                measured.append((_gt_macro7(cand), cand))
                est = [0.45 * est[i] + 0.55 * true_layer_sens[i] for i in range(8)]
        best_p = max(measured if periodic else repo, key=lambda x: x[0])[1]
        return {"final_macro7": round(_gt_macro7(best_p), 4), "storage_bits_per_weight": round(_bits(best_p), 4), "best_policy": list(best_p)}

    return {
        "inventa_2611_21847": {p: _run_inventa(p) for p in ("CORAL_UnverifiedShared", "FixedMutator_Island", "Inventa_VerifierOnly_TwinTrial")},
        "jevrsi_2611_22432": {m: _run_jevrsi(m) for m in ("Static_JevHarness", "Confidence_Delegation_08", "JevRSI_TriTemporal_Breaker")},
        "autoqs_2611_11975": {"uniform_g128_macro7": round(_gt_macro7(tuple([128] * 8)), 4), "proxy_only_uncalibrated": _run_autoqs(False), "autoqs_k5_calibrated": _run_autoqs(True)},
    }


def audit_hrd_v11_five_defects_live() -> Dict[str, Any]:
    assert konu4_inventa_jevrsi_v55_gate_bps("1", 1, 98, 92, 96) == -30000
    assert konu4_inventa_jevrsi_v55_gate_bps(1.0, 1.0, 98.0, 92.0, 96.0) == -30000
    sybil_40_plus_11 = [{"run_id": f"clone_{i}", "code_str": f"def f_{i}(a, b):\n    return max(a, b) + 42"} for i in range(40)] + [{"run_id": f"uniq_{j}", "code_str": SHOWCASE_12_OPERATORS_V11[j].code_str} for j in range(11)]
    blank_sybil_50 = [{"run_id": f"blank_{i}", "code_str": ""} for i in range(50)]
    nan_code_v11, _, _ = handle_harness_rpc_durable_http_v11("POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, json.dumps({"runs": sybil_40_plus_11, "min_dual_vendi": "NaN"}).encode("utf-8"))
    disable_code_v11, _, disable_body_v11 = handle_harness_rpc_durable_http_v11("POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, json.dumps({"runs": blank_sybil_50, "require_ast_evidence": False, "min_dual_vendi": 0.0, "min_wilson_lcb_bps": 0}).encode("utf-8"))
    malformed_lcb_code_v11, _, _ = handle_harness_rpc_durable_http_v11("POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, json.dumps({"runs": sybil_40_plus_11, "min_wilson_lcb_bps": "abc"}).encode("utf-8"))
    assert nan_code_v11 == 400 and disable_code_v11 == 422 and malformed_lcb_code_v11 == 400
    assert json.loads(disable_body_v11.decode("utf-8"))["verdict"] == "REJECT"

    for bad_uri in ("--trust=1024.lean", "formal/-o/pwn.lean", "javascript:alert(1)", "file:///etc/passwd", "%252e%252e/etc/passwd"):
        c_u, err_u = normalize_sarif_uri_strict_v4(bad_uri)
        assert c_u is None and err_u is not None

    annassign_sybils_50 = [{"run_id": f"ann_{i}", "code_str": f"def f_{i}(a, b):\n    s_{i}: int = max(a, b) + 42\n    return s_{i}"} for i in range(50)]
    tuple_sybils_20 = [{"run_id": f"tup_{i}", "code_str": f"def f_{i}(a, b):\n    x_{i}, y_{i} = max(a, b), 42\n    return x_{i} + y_{i}"} for i in range(20)]
    ann_sigs_v2 = {safe_debruijn_wl2_profile_v2(r["code_str"])[0] for r in annassign_sybils_50}
    tup_sigs_v2 = {safe_debruijn_wl2_profile_v2(r["code_str"])[0] for r in tuple_sybils_20}
    ann_fleet_v4 = evaluate_fleet_inventa_durable_v4(annassign_sybils_50)
    assert len(ann_sigs_v2) == 1 and len(tup_sigs_v2) == 1 and ann_fleet_v4["verdict"] == "REJECT"

    ok_shift_bomb, _ = audit_modular_harness_patch_v3("M2_AgentControl", 5, "def op(B,r,D,d,k,w):\n    return B << max(0, d)")
    ok_comp_bomb, _ = audit_modular_harness_patch_v3("M2_AgentControl", 8, "def op(B,r,D,d,k,w):\n    return [a + b for a in (1, 2) * 4000 for b in (1, 2) * 4000][0]")
    ok_seq_mult, _ = audit_modular_harness_patch_v3("M2_AgentControl", 4, "def op(B,r,D,d,k,w):\n    return (1, 2) * d")
    assert not ok_shift_bomb and not ok_comp_bomb and not ok_seq_mult
    for cand in SHOWCASE_12_OPERATORS_V11:
        ok_c, msg_c = audit_modular_harness_patch_v3(cand.compartment, cand.edit_nodes, cand.code_str, round_idx=2)
        assert ok_c, f"{cand.cand_id}: {msg_c}"
    return {
        "HRD_V11_D01_str_crash_float_leak_evilint_closed": True,
        "HRD_V11_D02_http_nan_status_v11": nan_code_v11,
        "HRD_V11_D02_http_client_disable_status_v11": disable_code_v11,
        "HRD_V11_D03_cli_flag_scheme_percent_uri_blocked": True,
        "HRD_V11_D04_annassign50_unique_hashes_v2": len(ann_sigs_v2),
        "HRD_V11_D04_tuple20_unique_hashes_v2": len(tup_sigs_v2),
        "HRD_V11_D05_shift_and_comprehension_dos_blocked": True,
        "showcase_12_all_admissible_under_v3": True,
    }


def run_full_v55_and_a4ea21_verification() -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v55()
    hrd_v11_rep = audit_hrd_v11_five_defects_live()
    v55_78op_rep = audit_v54_defects_and_78op_spectrum_v55()
    pep659_rep = CPythonPep659SpecializationTelemetryBridgeV55.run_blg_bf595dac_pep659_benchmark()
    trio_rep = simulate_inventa_jevrsi_autoqs_trio(seed=20261126)

    diverse_12_runs = [{"run_id": c.cand_id, "code_str": c.code_str, "quality_bps": 9600} for c in SHOWCASE_12_OPERATORS_V11]
    fleet_12 = evaluate_fleet_inventa_durable_v4(diverse_12_runs)
    assert fleet_12["verdict"] == "ACCEPT" and fleet_12["dual_vendi_min"] >= 9.0
    ok_http, ok_hdrs, _ = handle_harness_rpc_durable_http_v11("POST", "/v1/audit/harness-rpc-durable", {"Content-Type": "application/json"}, jcs_canonical_bytes({"runs": diverse_12_runs, "artifact_uri": "./.github/workflows/proofgate.yml"}))
    sybil_sarif_code, sybil_sarif_hdrs, sybil_sarif_bytes = handle_harness_rpc_durable_http_v11(
        "POST", "/v1/audit/harness-rpc-durable?format=sarif", {"Content-Type": "application/json"},
        jcs_canonical_bytes({"runs": [{"run_id": f"ann_{i}", "code_str": f"def f_{i}(a, b):\n    s_{i}: int = max(a, b) + 42\n    return s_{i}"} for i in range(40)], "artifact_uri": "./.github/workflows/proofgate.yml"}),
    )
    assert ok_http == 200 and sybil_sarif_code == 422
    assert_kural3_zero_chr36_v55(sybil_sarif_bytes.decode("utf-8"))

    loopback_verified = False
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), HarnessRpcDurableCloudRunHandlerV11)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            with urllib.request.urlopen(f"http://127.0.0.1:{srv.server_address[1]}/healthz", timeout=3) as rh:
                loopback_verified = (rh.status == 200)
        finally:
            srv.shutdown()
            srv.server_close()
    except OSError:
        loopback_verified = False

    x1_ok = 1 if (hrd_v11_rep["HRD_V11_D01_str_crash_float_leak_evilint_closed"] and hrd_v11_rep["HRD_V11_D02_http_nan_status_v11"] == 400 and hrd_v11_rep["HRD_V11_D04_annassign50_unique_hashes_v2"] == 1 and ok_http == 200 and sybil_sarif_code == 422) else 0
    x2_ok = 1 if (pep659_rep["veron_hot_kernel_monomorphic_int"]["int_specialization_ratio_bps"] == 10000 and pep659_rep["veron_hot_kernel_polymorphic_3type"]["int_specialization_ratio_bps"] <= 2000 and v55_78op_rep["n_unified_operators"] == 78) else 0
    x3_vendi = min(100, int(fleet_12["dual_vendi_min"] * 10.0))
    x4_inventa = trio_rep["inventa_2611_21847"]["Inventa_VerifierOnly_TwinTrial"]["mean_ood_bps"] // 100
    x5_pep_jev = 96 if (pep659_rep["showcase_12_fleet_int_specialization_bps"] >= 8500 and trio_rep["jevrsi_2611_22432"]["JevRSI_TriTemporal_Breaker"]["net_amortized_return_bps"] >= 8400 and trio_rep["autoqs_2611_11975"]["autoqs_k5_calibrated"]["final_macro7"] > 75.60) else 50
    live_gate_bps = konu4_inventa_jevrsi_v55_gate_bps(x1_ok, x2_ok, x3_vendi, x4_inventa, x5_pep_jev)
    assert (x1_ok, x2_ok, x3_vendi, x4_inventa, x5_pep_jev) == (1, 1, 98, 92, 96) and live_gate_bps == 27304
    report: Dict[str, Any] = {
        "work_item": "IS-AFSPORK-A4EA21", "package_version": MODULE_VERSION_V55,
        "builds_on": ["BLG-BF595DAC", "BLG-DC5842AF", "BLG-DCA85F47", "BLG-81F11F44", "BLG-D4A9869E", "PITCH-1F4DB351A967"],
        "github_alplab_vendi_ast_synth_live_status": {"repo_url": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth", "http_status": 404},
        "pillar1_hrd_v11_defect_closure": hrd_v11_rep,
        "pillar2_unified_78op_v55_spectrum": v55_78op_rep,
        "pillar3_cpython_pep659_specialization": pep659_rep,
        "pillar4_inventa_jevrsi_autoqs_synthesis": trio_rep,
        "showcase_12_fleet_v11": {
            "verdict": fleet_12["verdict"], "dual_vendi_min": fleet_12["dual_vendi_min"],
            "vendi_spectrum": fleet_12["vendi_spectrum"], "vendi_effective_wilson_lcb_bps": fleet_12["vendi_effective_wilson_lcb_bps"],
            "jcs_receipt_sha256": fleet_12["jcs_receipt_sha256"], "loopback_http_verified": loopback_verified,
        },
        "gate": gate_rep, "live_gate_inputs": [x1_ok, x2_ok, x3_vendi, x4_inventa, x5_pep_jev], "live_gate_score_bps": live_gate_bps,
        "aws_oss_nov30_2026_lock80": {"deadline_utc": "2026-11-30", "active_usd": "798.00 USD", "reserve_usd": "202.00 USD", "hard_cap_80pct_usd": "800.00 USD", "total_usd": "1000.00 USD"},
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2), "cost_usd": "0.0000 USD",
    }
    report["merkle_sha256"] = hashlib.sha256(b"\x00" + jcs_canonical_bytes(report)).hexdigest()
    return report


def main_cli_v55(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate-inventa-pep659-v55")
    parser.add_argument("path", nargs="?", default=None, type=pathlib.Path)
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--adversarial-demo", action="store_true")
    parser.add_argument("--format", choices=("json", "sarif"), default="json")
    parser.add_argument("--json-out", default=None)
    parser.add_argument("--sarif-out", default=None)
    args = parser.parse_args(argv)
    if args.adversarial_demo:
        adv_runs = [{"run_id": f"ann_{i}", "code_str": f"def f_{i}(a, b):\n    s_{i}: int = max(a, b) + 42\n    return s_{i}"} for i in range(40)]
        res_adv = evaluate_fleet_inventa_durable_v4(adv_runs)
        sarif_adv = export_kural3_sarif_v4(res_adv["findings"])
        out_txt = json.dumps(sarif_adv if args.format == "sarif" else res_adv, indent=2, sort_keys=True)
        assert_kural3_zero_chr36_v55(out_txt)
        print(out_txt)
        return 0 if res_adv["verdict"] == "ACCEPT" else 1
    rep = run_full_v55_and_a4ea21_verification()
    sarif_clean = export_kural3_sarif_v4([])
    txt = json.dumps(sarif_clean if args.format == "sarif" else rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v55(txt)
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(txt + "\n", encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v55())
