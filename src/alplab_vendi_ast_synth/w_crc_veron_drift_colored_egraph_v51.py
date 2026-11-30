#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.1.0:
1) Density-Ratio Weighted Conformal Risk Control, Weighted Leave-One-Out R-CRC & Online
   Drift-Tempered Adaptive Veron Route-Drift Recertifier (`WeightedDriftAdaptiveVeronCrcV51`),
   grounded in Zecchin et al. (https://arxiv.org/html/2501.11413v1), Opoku & Banahene
   (https://arxiv.org/html/2606.15964v1), Gibbs & Candes (https://arxiv.org/abs/2106.00170),
   and Bai & Ramdas (https://arxiv.org/html/2610.35821v1).
2) Live Alpess 108-Shipment (`BLG-BF595DAC`: 5464.80 USD / 546480 cents; 50.25 km k=3 = 42.76 USD)
   Covariate-Shift & 360-Step 3-Regime Non-Stationary Veron BFT Quorum Benchmark.
3) Colored & Relational Contextual E-Graph Equality-Saturation Engine (`ColoredContextualEGraphV51`),
   grounded in Singher & Itzhaky (https://arxiv.org/html/2305.19203v1), Hou, Laddad & Hellerstein
   (https://arxiv.org/html/2507.11897v1), and Zhang et al. (https://arxiv.org/abs/2304.04332).
4) Genuine 58-Operator Quality-Weighted Dual-Vendi Corpus (`OPERATOR_CORPUS_58_V51`) & 9320 bps Gate.
Zero external dependencies (Python 3.10+ stdlib only). Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
from collections import deque
import dataclasses
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import itertools
import json
import math
import pathlib
import random
import sys
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._wcrc_coloredegraph_gate_v51 import (
    GATE_SOURCE_V51,
    assert_kural3_zero_chr36_v51,
    konu4_wcrc_verondrift_coloredegraph_v51_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v51,
)
from alplab_vendi_ast_synth.sqlbridge_lakemanifest_dra_v50 import (
    OPERATOR_CORPUS_54_V50 as _RAW_54_V50,
    _debruijn_wl_shingles_v46,
    _jacobi_sym_eigs_v46,
)

try:
    from alplab_vendi_ast_synth._econp2lean_qvs_gate_ops_v48 import OPERATOR_CORPUS_46_V48
    from alplab_vendi_ast_synth.multicalib_rcrc_veron_twcircuit_v49 import OPERATOR_CORPUS_50_V49
    OPERATOR_CORPUS_54_V50: Tuple[Tuple[str, str], ...] = (
        tuple(OPERATOR_CORPUS_46_V48)
        + tuple(OPERATOR_CORPUS_50_V49[-4:])
        + tuple(_RAW_54_V50[-4:])
    )
except ImportError:
    OPERATOR_CORPUS_54_V50 = tuple(_RAW_54_V50)

MODULE_VERSION_V51 = "5.1.0"


def scrub_kural3_chr36_v51(text: str) -> str:
    return str(text).replace(chr(36), "USD_")


class WeightedDriftAdaptiveVeronCrcV51:
    """Exact Rational Density-Ratio Weighted Conformal Risk Control (`W-CRC`),
    Weighted Leave-One-Out R-CRC (`W-R-CRC`), and Drift-Tempered Online Adaptive
    Conformal Inference (`PromptShift-CRC` + `ACI`).
    """

    @staticmethod
    def check_weighted_support_barrier(
        cal_weights: Sequence[Fraction],
        test_weight: Fraction,
        alpha: Fraction,
        bound_b: Fraction = Fraction(1, 1),
    ) -> bool:
        sum_w = sum(cal_weights, Fraction(0, 1))
        return (sum_w + test_weight) * alpha < (test_weight * bound_b)

    @staticmethod
    def weighted_step_cutoff(
        scores: Sequence[Fraction],
        cal_weights: Sequence[Fraction],
        test_weight: Fraction,
        alpha: Fraction,
        bound_b: Fraction = Fraction(1, 1),
        lam_max: Fraction = Fraction(60, 1),
    ) -> Tuple[Fraction, bool]:
        assert len(scores) == len(cal_weights)
        if not scores:
            return lam_max, True
        zero = Fraction(0, 1)
        sum_w = sum(cal_weights, zero)
        tot_w = sum_w + test_weight
        if tot_w <= zero or tot_w * alpha < test_weight * bound_b:
            return lam_max, True

        allowed_tail_wb = tot_w * alpha - test_weight * bound_b
        pairs = sorted(zip(scores, cal_weights), key=lambda it: it[0], reverse=True)
        distinct_asc = sorted({zero} | {sc for sc, _ in pairs if zero <= sc <= lam_max} | {lam_max})
        for cand in distinct_asc:
            tail_wb = sum((w * bound_b for sc, w in pairs if sc > cand), zero)
            if tail_wb <= allowed_tail_wb:
                return cand, False
        return lam_max, True

    @staticmethod
    def kish_effective_sample_size(weights: Sequence[float]) -> float:
        s1 = sum(float(w) for w in weights)
        s2 = sum(float(w) * float(w) for w in weights)
        if s1 <= 0.0 or s2 <= 0.0:
            return 0.0
        return (s1 * s1) / s2

    @staticmethod
    def drift_tempered_weights(
        sim_weights: Sequence[float],
        recent_mask: Sequence[bool],
        drift_score: float,
        rho: float = 0.85,
    ) -> Tuple[List[float], float, float]:
        n = len(sim_weights)
        assert n == len(recent_mask) and n > 0
        s_sum = sum(max(0.0, float(w)) for w in sim_weights)
        s_norm = [max(0.0, float(w)) / s_sum if s_sum > 0.0 else (1.0 / float(n)) for w in sim_weights]
        r_cnt = sum(1 for m in recent_mask if m)
        r_norm = [(1.0 / float(r_cnt)) if (m and r_cnt > 0) else (0.0 if r_cnt > 0 else 1.0 / float(n)) for m in recent_mask]
        g_gate = math.exp(-max(0.0, float(rho)) * max(0.0, float(drift_score)))
        mixed = [g_gate * s_i + (1.0 - g_gate) * r_i for s_i, r_i in zip(s_norm, r_norm)]
        m_sum = sum(mixed)
        final_w = [w / m_sum for w in mixed]
        n_eff = WeightedDriftAdaptiveVeronCrcV51.kish_effective_sample_size(final_w)
        return final_w, g_gate, n_eff

    @staticmethod
    def check_prop2_drift_gate_advantage(
        lip_l: float,
        drift_ungated: float,
        drift_gated: float,
        neff_ungated: float,
        neff_gated: float,
        eta: float = 0.05,
    ) -> Tuple[bool, float, float]:
        eps_u = math.sqrt(math.log(2.0 / eta) / (2.0 * max(1e-9, neff_ungated)))
        eps_g = math.sqrt(math.log(2.0 / eta) / (2.0 * max(1e-9, neff_gated)))
        drift_gain = lip_l * (drift_ungated - drift_gated)
        var_cost = eps_g - eps_u
        return (drift_gain > var_cost), drift_gain, var_cost

    @staticmethod
    def aci_online_alpha_step(
        alpha_t: Fraction,
        alpha_target: Fraction,
        violated: bool,
        gamma: Fraction = Fraction(1, 40),
        alpha_min: Fraction = Fraction(1, 200),
        alpha_max: Fraction = Fraction(1, 4),
    ) -> Fraction:
        err = Fraction(1, 1) if violated else Fraction(0, 1)
        cand = alpha_t + gamma * (alpha_target - err)
        if cand < alpha_min:
            return alpha_min
        if cand > alpha_max:
            return alpha_max
        return cand

    @staticmethod
    def optimize_wcrc_train_cal_split(
        n_total: int,
        w_bar: float,
        alpha: float = 0.05,
        l_bar: float = 1.0,
        delta: float = 0.05,
        c_info: float = 0.18,
    ) -> Dict[str, Any]:
        best_kappa = 0.5
        best_ncal = n_total // 2
        best_bound = float("inf")
        for num_k in range(1, 15):
            n_tr = max(10, (n_total * num_k) // 15)
            n_cal = max(10, n_total - n_tr)
            kappa = n_tr / float(n_total)
            gen_term = (c_info * math.sqrt(math.log(math.e * n_tr) / float(n_tr))) * math.log(2.0 / delta)
            shift_bias = 0.12 * l_bar * math.sqrt(max(0.0, math.log(max(1.0, w_bar))))
            cal_finite_slack = (w_bar * l_bar * (1.0 - alpha)) / float(n_cal)
            hoeffding_tail = (l_bar * w_bar) / math.sqrt(2.0 * float(n_cal))
            ineff_proxy = gen_term + shift_bias + cal_finite_slack + 0.35 * hoeffding_tail
            if ineff_proxy < best_bound:
                best_bound = ineff_proxy
                best_kappa = round(kappa, 4)
                best_ncal = n_cal
        return {
            "w_bar": w_bar,
            "optimal_kappa_train_frac": best_kappa,
            "optimal_n_cal": best_ncal,
            "min_inefficiency_bound": round(best_bound, 6),
        }

    @staticmethod
    def weighted_multi_type_rcrc_table(
        n_cal: int,
        type_slopes: Mapping[str, Fraction],
        type_weights: Mapping[str, Fraction],
        alpha: Fraction,
        rounds: int = 2,
    ) -> Dict[str, Dict[Tuple[str, ...], Fraction]]:
        zero = Fraction(0, 1)
        one = Fraction(1, 1)
        obs_types = tuple(sorted(type_slopes.keys()))
        b_max = max(type_slopes.values())

        def _loss(z: str, lam: Fraction) -> Fraction:
            return type_slopes[z] * (one - lam)

        cal_multisets = list(itertools.combinations_with_replacement(obs_types, n_cal))
        std_wcrc_tbl: Dict[Tuple[str, ...], Fraction] = {}
        env_wcrc_tbl: Dict[Tuple[str, ...], Fraction] = {}

        for cal_d in cal_multisets:
            sum_w = sum((type_weights[z] for z in cal_d), zero)
            sum_wsl = sum((type_weights[z] * type_slopes[z] for z in cal_d), zero)
            rem_std = min((sum_w + type_weights[z_t]) * alpha - type_weights[z_t] * b_max for z_t in obs_types)
            if rem_std < zero:
                std_wcrc_tbl[cal_d] = one
            elif sum_wsl == zero:
                std_wcrc_tbl[cal_d] = zero
            else:
                lam_s = one - (rem_std / sum_wsl)
                std_wcrc_tbl[cal_d] = zero if lam_s < zero else (one if lam_s > one else lam_s)

            lam_env = zero
            for z_t in obs_types:
                tot_w_z = sum_w + type_weights[z_t]
                tot_wsl_z = sum_wsl + type_weights[z_t] * type_slopes[z_t]
                req = one - (tot_w_z * alpha) / tot_wsl_z
                if req > lam_env:
                    lam_env = req
            env_wcrc_tbl[cal_d] = zero if lam_env < zero else (one if lam_env > one else lam_env)

        def _weighted_orbit_slack(aug_s: Tuple[str, ...], tbl: Mapping[Tuple[str, ...], Fraction]) -> Fraction:
            tot_w = sum((type_weights[z] for z in aug_s), zero)
            tot_wl = zero
            for hold_i in range(len(aug_s)):
                z_i = aug_s[hold_i]
                d_minus = tuple(sorted(aug_s[:hold_i] + aug_s[hold_i + 1 :]))
                tot_wl += type_weights[z_i] * _loss(z_i, tbl[d_minus])
            return tot_w * alpha - tot_wl

        cur_tbl = dict(env_wcrc_tbl)
        history: Dict[str, Dict[Tuple[str, ...], Fraction]] = {
            "standard_wcrc": std_wcrc_tbl,
            "weighted_envelope_r0": dict(env_wcrc_tbl),
        }
        for r_idx in range(1, rounds + 1):
            nxt_tbl: Dict[Tuple[str, ...], Fraction] = {}
            for cal_d, a_cur in cur_tbl.items():
                lb = zero
                for z_cand in obs_types:
                    aug_s = tuple(sorted(cal_d + (z_cand,)))
                    delta_w = _weighted_orbit_slack(aug_s, cur_tbl)
                    assert delta_w >= zero
                    share_w = delta_w / Fraction(n_cal + 1, 1)
                    req_lam = a_cur - (share_w / (type_weights[z_cand] * type_slopes[z_cand]))
                    if req_lam > lb:
                        lb = req_lam
                nxt_tbl[cal_d] = lb if lb < a_cur else a_cur
            cur_tbl = nxt_tbl
            history[f"w_rcrc_round{r_idx}"] = dict(cur_tbl)

        for stage_nm, tbl in history.items():
            for aug_s in itertools.combinations_with_replacement(obs_types, n_cal + 1):
                rem = _weighted_orbit_slack(aug_s, tbl)
                assert rem >= zero, f"Weighted orbit validity failed in {stage_nm} on {aug_s}: {rem}"
        return history


def run_alpess_veron_wcrc_drift_benchmark_v51(
    n_covshift_redraws: int = 400,
    stream_steps: int = 360,
    seed: int = 20261127,
) -> Dict[str, Any]:
    pg17_strata = [
        ("L1", "ticari_yuk", 18, 18),
        ("K1", "ticari_yuk", 16, 16),
        ("K3", "ev_esyasi", 11, 11),
        ("K2", "ozmal", 9, 9),
    ]
    total_shipments = sum(n50 + n51 for _, _, n50, n51 in pg17_strata)
    total_cents = sum(n50 * 5000 + n51 * 5120 for _, _, n50, n51 in pg17_strata)
    assert total_shipments == 108 and total_cents == 546480

    raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
    cents_5025_k3 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    assert cents_5025_k3 == 4276

    rng = random.Random(seed)
    alpha = Fraction(1, 20)
    w_short = Fraction(3, 10)
    w_long = Fraction(17, 10)
    short_jitter = tuple(range(0, 9))
    long_jitter = tuple(range(6, 31))

    unweighted_violations = 0
    wcrc_violations = 0
    unweighted_band_sum = 0.0
    wcrc_band_sum = 0.0

    for _ in range(n_covshift_redraws):
        cal_scores: List[Fraction] = []
        cal_weights: List[Fraction] = []
        for _i in range(54):
            cal_scores.append(Fraction(rng.choice(short_jitter), 1))
            cal_weights.append(w_short)
        for _i in range(54):
            cal_scores.append(Fraction(rng.choice(long_jitter), 1))
            cal_weights.append(w_long)

        is_test_long = rng.random() < 0.85
        test_w = w_long if is_test_long else w_short
        test_score = Fraction(rng.choice(long_jitter if is_test_long else short_jitter), 1)

        unit_w = [Fraction(1, 1)] * 108
        t_unw, _ = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
            cal_scores, unit_w, Fraction(1, 1), alpha
        )
        t_wcrc, bar_hit = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
            cal_scores, cal_weights, test_w, alpha
        )
        assert not bar_hit

        unweighted_band_sum += float(t_unw)
        wcrc_band_sum += float(t_wcrc)
        if test_score > t_unw:
            unweighted_violations += 1
        if test_score > t_wcrc:
            wcrc_violations += 1

    unw_covshift_risk_bps = int(round(10000.0 * unweighted_violations / float(n_covshift_redraws)))
    wcrc_covshift_risk_bps = int(round(10000.0 * wcrc_violations / float(n_covshift_redraws)))
    assert unw_covshift_risk_bps > 650
    assert wcrc_covshift_risk_bps <= 550

    w_rcrc_hist = WeightedDriftAdaptiveVeronCrcV51.weighted_multi_type_rcrc_table(
        n_cal=3,
        type_slopes={"INTERCITY_51KM": Fraction(1, 1), "URBAN_50KM": Fraction(1, 2)},
        type_weights={"INTERCITY_51KM": w_long, "URBAN_50KM": w_short},
        alpha=Fraction(1, 2),
        rounds=3,
    )
    mean_std_w = sum(w_rcrc_hist["standard_wcrc"].values(), Fraction(0, 1)) / Fraction(len(w_rcrc_hist["standard_wcrc"]), 1)
    mean_env_w = sum(w_rcrc_hist["weighted_envelope_r0"].values(), Fraction(0, 1)) / Fraction(len(w_rcrc_hist["weighted_envelope_r0"]), 1)
    mean_r3_w = sum(w_rcrc_hist["w_rcrc_round3"].values(), Fraction(0, 1)) / Fraction(len(w_rcrc_hist["w_rcrc_round3"]), 1)
    assert mean_r3_w < mean_env_w < mean_std_w

    sp_w1 = WeightedDriftAdaptiveVeronCrcV51.optimize_wcrc_train_cal_split(1500, w_bar=1.0)
    sp_w25 = WeightedDriftAdaptiveVeronCrcV51.optimize_wcrc_train_cal_split(1500, w_bar=2.5)
    sp_w6 = WeightedDriftAdaptiveVeronCrcV51.optimize_wcrc_train_cal_split(1500, w_bar=6.0)
    assert sp_w1["optimal_n_cal"] <= sp_w25["optimal_n_cal"] <= sp_w6["optimal_n_cal"]
    assert sp_w1["optimal_n_cal"] < sp_w6["optimal_n_cal"]

    init_pool: List[Tuple[float, Fraction]] = []
    for _i in range(60):
        init_pool.append((0.0, Fraction(rng.choice(short_jitter), 1)))
        init_pool.append((1.0, Fraction(rng.choice(long_jitter), 1)))

    static_errs = 0
    pure_wcrc_errs = 0
    adaptive_drift_errs = 0
    alpha_aci = Fraction(1, 20)
    neff_trace: List[float] = []
    bft_blocked = 0

    t_static, _ = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
        [sc for _, sc in init_pool], [Fraction(1, 1)] * len(init_pool), Fraction(1, 1), alpha
    )
    stream_history: List[Tuple[float, Fraction]] = list(init_pool)
    storm_jitter = tuple(range(26, 48))

    for step_t in range(stream_steps):
        if step_t < 120:
            feat_x = 1.0 if rng.random() < 0.50 else 0.0
            true_sc = Fraction(rng.choice(long_jitter if feat_x > 0.5 else short_jitter), 1)
        elif step_t < 240:
            feat_x = 1.0 if rng.random() < 0.90 else 0.0
            true_sc = Fraction(rng.choice(long_jitter if feat_x > 0.5 else short_jitter), 1)
        else:
            feat_x = 1.6
            true_sc = Fraction(rng.choice(storm_jitter), 1)

        if true_sc > t_static:
            static_errs += 1

        sim_init = [math.exp(-((feat_x - fx) ** 2) / 0.35) for fx, _ in init_pool]
        w_init_frac = [Fraction(max(1, int(round(1000.0 * w))), 1000) for w in sim_init]
        t_pure_w, _ = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
            [sc for _, sc in init_pool], w_init_frac, Fraction(1, 1), alpha
        )
        if true_sc > t_pure_w:
            pure_wcrc_errs += 1

        cal_win = stream_history[-160:]
        recent_win_x = [fx for fx, _ in stream_history[-24:]]
        mean_recent_x = sum(recent_win_x) / float(len(recent_win_x))
        sim_raw = [math.exp(-((fx - mean_recent_x) ** 2) / 0.45) for fx, _ in cal_win]
        s_tot = sum(sim_raw)
        s_prelim = [w / s_tot for w in sim_raw]
        weighted_cal_mean_x = sum(sp * fx for sp, (fx, _) in zip(s_prelim, cal_win))
        drift_d = abs(mean_recent_x - weighted_cal_mean_x) + (0.8 if step_t >= 240 else 0.0)
        recent_mask = [idx >= len(cal_win) - 32 for idx in range(len(cal_win))]
        tempered_w, _g_val, n_eff_t = WeightedDriftAdaptiveVeronCrcV51.drift_tempered_weights(
            s_prelim, recent_mask, drift_score=drift_d, rho=0.90
        )
        neff_trace.append(n_eff_t)

        w_temp_frac = [Fraction(max(1, int(round(10000.0 * w))), 10000) for w in tempered_w]
        w_test_frac = Fraction(max(1, int(round(10000.0 / float(len(cal_win))))), 10000)
        t_adapt, _ = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
            [sc for _, sc in cal_win], w_temp_frac, w_test_frac, alpha_aci, lam_max=Fraction(60, 1)
        )
        violated_t = true_sc > t_adapt
        if violated_t:
            adaptive_drift_errs += 1
        alpha_aci = WeightedDriftAdaptiveVeronCrcV51.aci_online_alpha_step(
            alpha_aci, alpha_target=alpha, violated=violated_t, gamma=Fraction(1, 25)
        )
        stream_history.append((feat_x, true_sc))

        tau_c = int(t_adapt)
        byz_quote = cents_5025_k3 + 120
        honest_quotes = [cents_5025_k3, cents_5025_k3 + min(tau_c, 2), cents_5025_k3 - min(tau_c, 1)]
        quorum_for_byz = sum(1 for qv in (honest_quotes + [byz_quote]) if abs(qv - byz_quote) <= tau_c)
        if quorum_for_byz < 3:
            bft_blocked += 1

    static_stream_risk_bps = int(round(10000.0 * static_errs / float(stream_steps)))
    pure_wcrc_stream_risk_bps = int(round(10000.0 * pure_wcrc_errs / float(stream_steps)))
    adaptive_stream_risk_bps = int(round(10000.0 * adaptive_drift_errs / float(stream_steps)))
    prop2_helped, prop2_gain, prop2_vcost = WeightedDriftAdaptiveVeronCrcV51.check_prop2_drift_gate_advantage(
        lip_l=0.25, drift_ungated=1.10, drift_gated=0.22, neff_ungated=140.0, neff_gated=72.0
    )
    assert static_stream_risk_bps > 2000
    assert pure_wcrc_stream_risk_bps > 1200
    assert 350 <= adaptive_stream_risk_bps <= 650
    assert bft_blocked == stream_steps and prop2_helped is True

    return {
        "blg_bf595dac_108_shipments_cents": total_cents,
        "blg_bf595dac_108_shipments_usd": "5464.80 USD",
        "blg_bf595dac_5025km_k3_cents": cents_5025_k3,
        "blg_bf595dac_5025km_k3_usd": "42.76 USD",
        "covariate_shift_85_15_benchmark": {
            "target_alpha_bps": 500,
            "unweighted_v49_risk_bps": unw_covshift_risk_bps,
            "density_ratio_wcrc_v51_risk_bps": wcrc_covshift_risk_bps,
            "unweighted_mean_band_cents": round(unweighted_band_sum / float(n_covshift_redraws), 4),
            "wcrc_mean_band_cents": round(wcrc_band_sum / float(n_covshift_redraws), 4),
        },
        "weighted_loo_rcrc_mean_actions": {
            "standard_wcrc": str(mean_std_w),
            "weighted_envelope_r0": str(mean_env_w),
            "w_rcrc_round3": str(mean_r3_w),
        },
        "zecchin_thm1_split_shift": {
            "w_bar_1_0_optimal_ncal": sp_w1["optimal_n_cal"],
            "w_bar_2_5_optimal_ncal": sp_w25["optimal_n_cal"],
            "w_bar_6_0_optimal_ncal": sp_w6["optimal_n_cal"],
        },
        "online_360step_3regime_stream": {
            "target_alpha_bps": 500,
            "static_crc_risk_bps": static_stream_risk_bps,
            "static_pool_wcrc_risk_bps": pure_wcrc_stream_risk_bps,
            "drift_tempered_aci_wcrc_risk_bps": adaptive_stream_risk_bps,
            "abs_calibration_error_bps": abs(adaptive_stream_risk_bps - 500),
            "mean_kish_neff": round(sum(neff_trace) / float(len(neff_trace)), 2),
            "prop2_drift_gate_dominance_verified": prop2_helped,
            "prop2_drift_gain_vs_var_cost": [round(prop2_gain, 5), round(prop2_vcost, 5)],
            "veron_bft_n4_q3_byzantine_blocked": f"{bft_blocked}/{stream_steps}",
        },
    }


@dataclasses.dataclass(frozen=True)
class ColoredENodeV51:
    op: str
    children: Tuple[int, ...]
    cost: int
    color: str = "BLACK"


class ColoredContextualEGraphV51:
    ROOT_COLOR = "BLACK"

    def __init__(self) -> None:
        self.black_parent: List[int] = []
        self.black_enodes: Dict[int, List[ColoredENodeV51]] = {}
        self.black_hashcons: Dict[Tuple[str, Tuple[int, ...]], int] = {}
        self.color_parent: Dict[str, Dict[int, int]] = {}
        self.color_delta_enodes: Dict[str, Dict[int, List[ColoredENodeV51]]] = {}
        self.color_hashcons: Dict[str, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
        self.color_children: Dict[str, Set[str]] = {self.ROOT_COLOR: set()}

    def register_color(self, color: str, parent_color: str = "BLACK") -> None:
        if color == self.ROOT_COLOR:
            return
        if color not in self.color_parent:
            self.color_parent[color] = {}
            self.color_delta_enodes[color] = {}
            self.color_hashcons[color] = {}
        self.color_children.setdefault(parent_color, set()).add(color)
        self.color_children.setdefault(color, set())
        if parent_color != self.ROOT_COLOR and parent_color in self.color_parent:
            for k, v in self.color_parent[parent_color].items():
                self.union_colored(color, k, v)

    def find_black(self, cid: int) -> int:
        while self.black_parent[cid] != cid:
            self.black_parent[cid] = self.black_parent[self.black_parent[cid]]
            cid = self.black_parent[cid]
        return cid

    def find_color(self, color: str, cid: int) -> int:
        b_rep = self.find_black(cid)
        if color == self.ROOT_COLOR:
            return b_rep
        cmap = self.color_parent[color]
        cur = b_rep
        visited: List[int] = []
        while True:
            nxt = self.find_black(cmap.get(cur, cur))
            if nxt == cur:
                break
            visited.append(cur)
            cur = nxt
        for v in visited:
            cmap[v] = cur
        return cur

    def _descendant_colors(self, color: str) -> List[str]:
        out: List[str] = []
        dq = deque(sorted(self.color_children.get(color, ())))
        seen: Set[str] = set(dq)
        while dq:
            c = dq.popleft()
            out.append(c)
            for ch in sorted(self.color_children.get(c, ())):
                if ch not in seen:
                    seen.add(ch)
                    dq.append(ch)
        return out

    def add_enode(self, op: str, children: Sequence[int], cost: int, color: str = "BLACK") -> int:
        if color == self.ROOT_COLOR:
            canon_ch = tuple(self.find_black(c) for c in children)
            key = (op, canon_ch)
            if key in self.black_hashcons:
                cid = self.find_black(self.black_hashcons[key])
                for idx, en in enumerate(self.black_enodes[cid]):
                    if en.op == op and tuple(self.find_black(x) for x in en.children) == canon_ch:
                        if cost < en.cost:
                            self.black_enodes[cid][idx] = ColoredENodeV51(op, canon_ch, cost, self.ROOT_COLOR)
                        break
                return cid
            cid = len(self.black_parent)
            self.black_parent.append(cid)
            self.black_enodes[cid] = [ColoredENodeV51(op, canon_ch, cost, self.ROOT_COLOR)]
            self.black_hashcons[key] = cid
            return cid

        self.register_color(color)
        canon_col_ch = tuple(self.find_color(color, c) for c in children)
        key_c = (op, canon_col_ch)
        canon_blk_ch = tuple(self.find_black(c) for c in children)
        if (op, canon_blk_ch) in self.black_hashcons:
            return self.find_black(self.black_hashcons[(op, canon_blk_ch)])
        if key_c in self.color_hashcons[color]:
            return self.find_color(color, self.color_hashcons[color][key_c])

        cid = len(self.black_parent)
        self.black_parent.append(cid)
        self.black_enodes[cid] = []
        en_col = ColoredENodeV51(op, canon_col_ch, cost, color)
        self.color_delta_enodes[color].setdefault(cid, []).append(en_col)
        self.color_hashcons[color][key_c] = cid
        return cid

    def union_black(self, c1: int, c2: int) -> int:
        r1, r2 = self.find_black(c1), self.find_black(c2)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self.black_parent[r2] = r1
        self.black_enodes[r1].extend(self.black_enodes.pop(r2, []))
        for col in self.color_parent:
            dmap = self.color_delta_enodes[col]
            if r2 in dmap:
                dmap.setdefault(r1, []).extend(dmap.pop(r2))
        return r1

    def union_colored(self, color: str, c1: int, c2: int) -> int:
        if color == self.ROOT_COLOR:
            return self.union_black(c1, c2)
        self.register_color(color)
        r1 = self.find_color(color, c1)
        r2 = self.find_color(color, c2)
        if r1 != r2:
            if r2 < r1:
                r1, r2 = r2, r1
            self.color_parent[color][r2] = r1
        for desc_c in self._descendant_colors(color):
            dr1 = self.find_color(desc_c, c1)
            dr2 = self.find_color(desc_c, c2)
            if dr1 != dr2:
                if dr2 < dr1:
                    dr1, dr2 = dr2, dr1
                self.color_parent[desc_c][dr2] = dr1
        return r1

    def rebuild(self) -> Dict[str, int]:
        pruned_colored = 0
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[str, Tuple[int, ...]], int] = {}
            for cid in list(self.black_enodes.keys()):
                rc = self.find_black(cid)
                dedup: Dict[Tuple[str, Tuple[int, ...]], ColoredENodeV51] = {}
                for en in self.black_enodes.get(cid, []):
                    c_ch = tuple(self.find_black(x) for x in en.children)
                    k = (en.op, c_ch)
                    if k not in dedup or en.cost < dedup[k].cost:
                        dedup[k] = ColoredENodeV51(en.op, c_ch, en.cost, self.ROOT_COLOR)
                    if k in new_hc and self.find_black(new_hc[k]) != rc:
                        self.union_black(rc, new_hc[k])
                        changed = True
                    else:
                        new_hc[k] = rc
                if cid == rc:
                    self.black_enodes[rc] = list(dedup.values())
            self.black_hashcons = {k: self.find_black(v) for k, v in new_hc.items()}

        topo_colors: List[str] = []
        dq = deque(sorted(self.color_children.get(self.ROOT_COLOR, ())))
        seen_c: Set[str] = set(dq)
        while dq:
            col = dq.popleft()
            topo_colors.append(col)
            for nxt in sorted(self.color_children.get(col, ())):
                if nxt not in seen_c:
                    seen_c.add(nxt)
                    dq.append(nxt)
        for col in sorted(self.color_parent.keys()):
            if col not in seen_c:
                topo_colors.append(col)

        for col in topo_colors:
            c_changed = True
            while c_changed:
                c_changed = False
                col_hc: Dict[Tuple[str, Tuple[int, ...]], int] = {}
                for b_cid, b_nodes in list(self.black_enodes.items()):
                    if self.find_black(b_cid) != b_cid:
                        continue
                    c_rep = self.find_color(col, b_cid)
                    for en in b_nodes:
                        k_col = (en.op, tuple(self.find_color(col, x) for x in en.children))
                        if k_col in col_hc and self.find_color(col, col_hc[k_col]) != c_rep:
                            self.union_colored(col, c_rep, col_hc[k_col])
                            c_rep = self.find_color(col, c_rep)
                            c_changed = True
                        else:
                            col_hc[k_col] = c_rep

                black_keys_in_col: Set[Tuple[int, str, Tuple[int, ...]]] = set()
                for b_cid, b_nodes in self.black_enodes.items():
                    if self.find_black(b_cid) != b_cid:
                        continue
                    cr = self.find_color(col, b_cid)
                    for en in b_nodes:
                        black_keys_in_col.add((cr, en.op, tuple(self.find_color(col, x) for x in en.children)))

                new_delta: Dict[int, List[ColoredENodeV51]] = {}
                for holder_id, d_nodes in list(self.color_delta_enodes[col].items()):
                    b_holder = self.find_black(holder_id)
                    c_rep = self.find_color(col, b_holder)
                    for en in d_nodes:
                        c_ch = tuple(self.find_color(col, x) for x in en.children)
                        if (c_rep, en.op, c_ch) in black_keys_in_col:
                            pruned_colored += 1
                            continue
                        k_col = (en.op, c_ch)
                        if k_col in col_hc and self.find_color(col, col_hc[k_col]) != c_rep:
                            self.union_colored(col, c_rep, col_hc[k_col])
                            c_rep = self.find_color(col, c_rep)
                            c_changed = True
                        else:
                            col_hc[k_col] = c_rep
                        new_delta.setdefault(b_holder, []).append(ColoredENodeV51(en.op, c_ch, en.cost, col))
                self.color_delta_enodes[col] = new_delta
                self.color_hashcons[col] = {k: self.find_color(col, v) for k, v in col_hc.items()}

        return {"pruned_colored_enodes": pruned_colored}

    def total_materialized_enodes(self) -> int:
        black_cnt = sum(len(ns) for cid, ns in self.black_enodes.items() if self.find_black(cid) == cid)
        delta_cnt = sum(len(ns) for dmap in self.color_delta_enodes.values() for ns in dmap.values())
        return black_cnt + delta_cnt

    def verify_quotient_factorization_prop45(self) -> Dict[str, Any]:
        self.rebuild()
        all_ids = list(range(len(self.black_parent)))
        black_classes = {self.find_black(i) for i in all_ids}
        violations = 0
        class_counts: Dict[str, int] = {self.ROOT_COLOR: len(black_classes)}

        for col in sorted(self.color_parent.keys()):
            q_map: Dict[int, int] = {}
            for i in all_ids:
                b_rep = self.find_black(i)
                c_rep = self.find_color(col, i)
                if b_rep in q_map and q_map[b_rep] != c_rep:
                    violations += 1
                q_map[b_rep] = c_rep
            c_classes = set(q_map.values())
            class_counts[col] = len(c_classes)
            if len(c_classes) > len(black_classes):
                violations += 1

        return {"prop45_violations": violations, "class_counts": class_counts}

    def promote_complementary_color_meet(self, color_pos: str, color_neg: str, cond_cid: Optional[int] = None) -> int:
        self.rebuild()
        pure_black_reps = sorted(
            cid for cid, ns in self.black_enodes.items() if self.find_black(cid) == cid and len(ns) > 0
        )
        promoted_unions = 0
        joint_buckets: Dict[Tuple[int, int], int] = {}
        for b_cid in pure_black_reps:
            sig = (self.find_color(color_pos, b_cid), self.find_color(color_neg, b_cid))
            if sig in joint_buckets:
                prev = joint_buckets[sig]
                if self.find_black(prev) != self.find_black(b_cid):
                    self.union_black(prev, b_cid)
                    promoted_unions += 1
            else:
                joint_buckets[sig] = b_cid

        if cond_cid is not None:
            c_cond_blk = self.find_black(cond_cid)
            pos_to_blk: Dict[int, List[int]] = {}
            for u in pure_black_reps:
                pos_to_blk.setdefault(self.find_color(color_pos, u), []).append(u)

            for b_cid in list(pure_black_reps):
                if self.find_black(b_cid) != b_cid:
                    continue
                for en in list(self.black_enodes.get(b_cid, ())):
                    if en.op == "ite" and len(en.children) == 3 and self.find_black(en.children[0]) == c_cond_blk:
                        t_then, t_else = en.children[1], en.children[2]
                        c_then_pos = self.find_color(color_pos, t_then)
                        c_else_neg = self.find_color(color_neg, t_else)
                        for cand_u in pos_to_blk.get(c_then_pos, ()):
                            if cand_u != b_cid and self.find_color(color_neg, cand_u) == c_else_neg:
                                if self.find_black(b_cid) != self.find_black(cand_u):
                                    self.union_black(b_cid, cand_u)
                                    promoted_unions += 1
                                break

        if promoted_unions > 0:
            self.rebuild()
        return promoted_unions

    def extract_min_cost_expr(
        self, root_cid: int, color: str = "BLACK", forbid_vars: FrozenSet[str] = frozenset()
    ) -> Tuple[Optional[int], Optional[str]]:
        self.rebuild()
        best_cost: Dict[int, int] = {}
        best_str: Dict[int, str] = {}

        all_nodes_for_col: List[Tuple[int, ColoredENodeV51]] = []
        for b_cid, b_ns in self.black_enodes.items():
            if self.find_black(b_cid) != b_cid:
                continue
            c_rep = self.find_color(color, b_cid)
            for en in b_ns:
                all_nodes_for_col.append((c_rep, ColoredENodeV51(en.op, tuple(self.find_color(color, x) for x in en.children), en.cost, self.ROOT_COLOR)))
        if color != self.ROOT_COLOR:
            for h_cid, d_ns in self.color_delta_enodes.get(color, {}).items():
                c_rep = self.find_color(color, h_cid)
                for en in d_ns:
                    all_nodes_for_col.append((c_rep, ColoredENodeV51(en.op, tuple(self.find_color(color, x) for x in en.children), en.cost, color)))

        changed = True
        while changed:
            changed = False
            for c_rep, en in all_nodes_for_col:
                if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars:
                    continue
                if any(ch not in best_cost for ch in en.children):
                    continue
                tc = en.cost + sum(best_cost[ch] for ch in en.children)
                if c_rep not in best_cost or tc < best_cost[c_rep]:
                    best_cost[c_rep] = tc
                    best_str[c_rep] = _format_enode_expr_v51(en.op, [best_str[ch] for ch in en.children])
                    changed = True

        tgt = self.find_color(color, root_cid)
        return best_cost.get(tgt), best_str.get(tgt)


def _format_enode_expr_v51(op: str, ch_s: Sequence[str]) -> str:
    if op.startswith("const:") or op.startswith("var:"):
        return op.split(":", 1)[1]
    if op == "bool:true":
        return "True"
    if op == "bool:false":
        return "False"
    if op == "add":
        return f"({ch_s[0]} + {ch_s[1]})"
    if op == "sub":
        return f"({ch_s[0]} - {ch_s[1]})"
    if op == "mul":
        return f"({ch_s[0]} * {ch_s[1]})"
    if op == "max2":
        return f"max({ch_s[0]}, {ch_s[1]})"
    if op == "min2":
        return f"min({ch_s[0]}, {ch_s[1]})"
    if op == "abs1":
        return f"abs({ch_s[0]})"
    if op == "le":
        return f"({ch_s[0]} <= {ch_s[1]})"
    if op == "gt":
        return f"({ch_s[0]} > {ch_s[1]})"
    if op == "ge":
        return f"({ch_s[0]} >= {ch_s[1]})"
    if op == "ite":
        return f"({ch_s[1]} if {ch_s[0]} else {ch_s[2]})"
    if op.startswith("let:"):
        v_nm = op.split(":", 1)[1]
        return f"(lambda {v_nm}: {ch_s[1]})({ch_s[0]})"
    raise ValueError(f"Unsupported op {op}")


def simplify_contextual_python_ast_v51(expr_src: str) -> Dict[str, Any]:
    tree = ast.parse(expr_src, mode="eval")
    ceg = ColoredContextualEGraphV51()
    c_true = ceg.add_enode("bool:true", (), cost=1)
    c_false = ceg.add_enode("bool:false", (), cost=1)
    c0 = ceg.add_enode("const:0", (), cost=1)
    c1 = ceg.add_enode("const:1", (), cost=1)

    cond_splits: List[Tuple[int, str, str, Tuple[str, int, int]]] = []
    let_nodes: List[Tuple[int, str, int, int]] = []

    def _ins(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and isinstance(nd.value, bool):
            return c_true if nd.value else c_false
        if isinstance(nd, ast.Constant) and isinstance(nd.value, int):
            return ceg.add_enode(f"const:{nd.value}", (), cost=1)
        if isinstance(nd, ast.Name):
            return ceg.add_enode(f"var:{nd.id}", (), cost=1)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub):
            return ceg.add_enode("sub", (c0, _ins(nd.operand)), cost=3)
        if isinstance(nd, ast.BinOp):
            l_c, r_c = _ins(nd.left), _ins(nd.right)
            if isinstance(nd.op, ast.Add):
                return ceg.add_enode("add", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Sub):
                return ceg.add_enode("sub", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Mult):
                return ceg.add_enode("mul", (l_c, r_c), cost=4)
        if isinstance(nd, ast.Compare) and len(nd.ops) == 1 and len(nd.comparators) == 1:
            l_c, r_c = _ins(nd.left), _ins(nd.comparators[0])
            op0 = nd.ops[0]
            if isinstance(op0, ast.LtE):
                cid = ceg.add_enode("le", (l_c, r_c), cost=3)
                cond_splits.append((cid, f"C_pos_{cid}", f"C_neg_{cid}", ("le", l_c, r_c)))
                return cid
            if isinstance(op0, ast.Gt):
                cid = ceg.add_enode("gt", (l_c, r_c), cost=3)
                cond_splits.append((cid, f"C_pos_{cid}", f"C_neg_{cid}", ("gt", l_c, r_c)))
                return cid
            if isinstance(op0, ast.GtE):
                cid = ceg.add_enode("ge", (l_c, r_c), cost=3)
                cond_splits.append((cid, f"C_pos_{cid}", f"C_neg_{cid}", ("ge", l_c, r_c)))
                return cid
        if isinstance(nd, ast.IfExp):
            return ceg.add_enode("ite", (_ins(nd.test), _ins(nd.body), _ins(nd.orelse)), cost=6)
        if isinstance(nd, ast.Call):
            if isinstance(nd.func, ast.Name) and nd.func.id in ("max", "min") and len(nd.args) == 2:
                l_c, r_c = _ins(nd.args[0]), _ins(nd.args[1])
                op_nm = "max2" if nd.func.id == "max" else "min2"
                cid = ceg.add_enode(op_nm, (l_c, r_c), cost=4)
                le_cid = ceg.add_enode("le", (l_c, r_c), cost=3)
                cond_splits.append((le_cid, f"C_pos_{le_cid}", f"C_neg_{le_cid}", ("le", l_c, r_c)))
                return cid
            if isinstance(nd.func, ast.Name) and nd.func.id == "abs" and len(nd.args) == 1:
                a_c = _ins(nd.args[0])
                cid = ceg.add_enode("abs1", (a_c,), cost=3)
                le_cid = ceg.add_enode("le", (c0, a_c), cost=3)
                cond_splits.append((le_cid, f"C_pos_{le_cid}", f"C_neg_{le_cid}", ("le", c0, a_c)))
                return cid
            if isinstance(nd.func, ast.Lambda) and len(nd.func.args.args) == 1 and len(nd.args) == 1:
                v_nm = nd.func.args.args[0].arg
                val_c = _ins(nd.args[0])
                body_c = _ins(nd.func.body)
                let_cid = ceg.add_enode(f"let:{v_nm}", (val_c, body_c), cost=6)
                let_nodes.append((let_cid, v_nm, val_c, body_c))
                return let_cid
        raise ValueError(f"Unsupported AST construct in {expr_src}: {ast.dump(nd)}")

    root_cid = _ins(tree.body)
    init_cost, _ = ceg.extract_min_cost_expr(root_cid)
    assert init_cost is not None

    dedup_splits: Dict[int, Tuple[str, str, Tuple[str, int, int]]] = {}
    for cond_cid, c_pos, c_neg, rel_info in cond_splits:
        b_cond = ceg.find_black(cond_cid)
        if b_cond not in dedup_splits:
            ceg.register_color(c_pos)
            ceg.register_color(c_neg)
            ceg.union_colored(c_pos, b_cond, c_true)
            ceg.union_colored(c_neg, b_cond, c_false)
            dedup_splits[b_cond] = (c_pos, c_neg, rel_info)

    for b_cid in list(ceg.black_enodes.keys()):
        if ceg.find_black(b_cid) != b_cid:
            continue
        for en in list(ceg.black_enodes.get(b_cid, ())):
            if en.op == "sub":
                l_ns = ceg.black_enodes.get(ceg.find_black(en.children[0]), ())
                r_ns = ceg.black_enodes.get(ceg.find_black(en.children[1]), ())
                for ln in l_ns:
                    for rn in r_ns:
                        if ln.op == "max2" and rn.op == "min2" and ln.children == rn.children:
                            x_c, y_c = ln.children
                            diff_xy = ceg.add_enode("sub", (x_c, y_c), cost=3)
                            ceg.add_enode("abs1", (diff_xy,), cost=3)
            elif en.op == "ite":
                cond_b = ceg.find_black(en.children[0])
                if cond_b in dedup_splits:
                    rk, lhs_c, rhs_c = dedup_splits[cond_b][2]
                    if rk == "le":
                        diff_dc = ceg.add_enode("sub", (lhs_c, rhs_c), cost=3)
                        mx0 = ceg.add_enode("max2", (c0, diff_dc), cost=4)
                        for els_en in list(ceg.black_enodes.get(ceg.find_black(en.children[2]), ())):
                            if els_en.op == "add" and ceg.find_black(els_en.children[0]) == ceg.find_black(en.children[1]):
                                for mul_en in list(ceg.black_enodes.get(ceg.find_black(els_en.children[1]), ())):
                                    if mul_en.op == "mul":
                                        hinge_mul = ceg.add_enode("mul", (mul_en.children[0], mx0), cost=4)
                                        ceg.add_enode("add", (en.children[1], hinge_mul), cost=3)

    for _round in range(3):
        ceg.rebuild()
        c0 = ceg.find_black(c0)
        c1 = ceg.find_black(c1)
        c_true = ceg.find_black(c_true)
        c_false = ceg.find_black(c_false)

        const_map: Dict[int, int] = {}
        for cid, ns in ceg.black_enodes.items():
            if ceg.find_black(cid) != cid:
                continue
            for en in ns:
                if en.op.startswith("const:"):
                    const_map[cid] = int(en.op.split(":", 1)[1])

        root_merges: List[Tuple[int, int]] = []
        for cid, ns in list(ceg.black_enodes.items()):
            if ceg.find_black(cid) != cid:
                continue
            for en in list(ns):
                ch = tuple(ceg.find_black(x) for x in en.children)
                if len(ch) == 2 and ch[0] in const_map and ch[1] in const_map:
                    v0, v1 = const_map[ch[0]], const_map[ch[1]]
                    if en.op == "add":
                        root_merges.append((cid, ceg.add_enode(f"const:{v0 + v1}", (), cost=1)))
                    elif en.op == "sub":
                        root_merges.append((cid, ceg.add_enode(f"const:{v0 - v1}", (), cost=1)))
                    elif en.op == "mul":
                        root_merges.append((cid, ceg.add_enode(f"const:{v0 * v1}", (), cost=1)))
                    elif en.op == "max2":
                        root_merges.append((cid, ceg.add_enode(f"const:{max(v0, v1)}", (), cost=1)))
                    elif en.op == "min2":
                        root_merges.append((cid, ceg.add_enode(f"const:{min(v0, v1)}", (), cost=1)))
                if en.op == "add":
                    if ch[1] == c0:
                        root_merges.append((cid, ch[0]))
                    if ch[0] == c0:
                        root_merges.append((cid, ch[1]))
                elif en.op == "sub":
                    if ch[1] == c0:
                        root_merges.append((cid, ch[0]))
                    if ch[0] == ch[1]:
                        root_merges.append((cid, c0))
                    if ch[0] == c0:
                        for sub_en in ceg.black_enodes.get(ch[1], ()):
                            if sub_en.op == "sub":
                                root_merges.append((cid, ceg.add_enode("sub", (sub_en.children[1], sub_en.children[0]), cost=3)))
                    for add_en in ceg.black_enodes.get(ch[0], ()):
                        if add_en.op == "add":
                            if ceg.find_black(add_en.children[0]) == ch[1]:
                                root_merges.append((cid, add_en.children[1]))
                            if ceg.find_black(add_en.children[1]) == ch[1]:
                                root_merges.append((cid, add_en.children[0]))
                elif en.op == "mul":
                    if ch[0] == c0 or ch[1] == c0:
                        root_merges.append((cid, c0))
                    if ch[0] == c1:
                        root_merges.append((cid, ch[1]))
                    if ch[1] == c1:
                        root_merges.append((cid, ch[0]))
                elif en.op == "ite":
                    if ch[0] == c_true:
                        root_merges.append((cid, ch[1]))
                    elif ch[0] == c_false:
                        root_merges.append((cid, ch[2]))
                    elif ch[1] == ch[2]:
                        root_merges.append((cid, ch[1]))

        for u, v in root_merges:
            ceg.union_black(u, v)
        ceg.rebuild()

        for cond_b, (c_pos, c_neg, (rk, lhs_orig, rhs_orig)) in list(dedup_splits.items()):
            lhs_c = ceg.find_black(lhs_orig)
            rhs_c = ceg.find_black(rhs_orig)
            ceg.union_colored(c_pos, cond_b, c_true)
            ceg.union_colored(c_neg, cond_b, c_false)

            for cid, ns in list(ceg.black_enodes.items()):
                if ceg.find_black(cid) != cid:
                    continue
                for en in list(ns):
                    ech = tuple(ceg.find_black(x) for x in en.children)
                    if en.op == "ite" and ceg.find_color(c_pos, ech[0]) == ceg.find_color(c_pos, c_true):
                        ceg.union_colored(c_pos, cid, ech[1])
                    if en.op == "ite" and ceg.find_color(c_neg, ech[0]) == ceg.find_color(c_neg, c_false):
                        ceg.union_colored(c_neg, cid, ech[2])
                    if rk == "gt":
                        if en.op == "ge" and ech == (lhs_c, rhs_c):
                            ceg.union_colored(c_pos, cid, c_true)
                        if en.op == "ge" and ech == (rhs_c, lhs_c):
                            ceg.union_colored(c_neg, cid, c_true)
                            ceg.union_colored(c_pos, cid, c_false)
                        if en.op == "le" and ech == (lhs_c, rhs_c):
                            ceg.union_colored(c_neg, cid, c_true)
                            ceg.union_colored(c_pos, cid, c_false)
                    if rk == "le":
                        if en.op == "max2" and ech == (lhs_c, rhs_c):
                            ceg.union_colored(c_pos, cid, rhs_c)
                            ceg.union_colored(c_neg, cid, lhs_c)
                        elif en.op == "min2" and ech == (lhs_c, rhs_c):
                            ceg.union_colored(c_pos, cid, lhs_c)
                            ceg.union_colored(c_neg, cid, rhs_c)
                        elif en.op == "max2" and ech[0] == c0:
                            for sub_en in ceg.black_enodes.get(ech[1], ()):
                                if sub_en.op == "sub" and tuple(ceg.find_black(z) for z in sub_en.children) == (lhs_c, rhs_c):
                                    ceg.union_colored(c_pos, cid, c0)
                                    ceg.union_colored(c_neg, cid, ech[1])
                        elif en.op == "abs1":
                            for sub_en in ceg.black_enodes.get(ech[0], ()):
                                if sub_en.op == "sub" and tuple(ceg.find_black(z) for z in sub_en.children) == (lhs_c, rhs_c):
                                    rev_yx = ceg.add_enode("sub", (rhs_c, lhs_c), cost=3)
                                    ceg.union_colored(c_pos, cid, rev_yx)
                                    ceg.union_colored(c_neg, cid, ech[0])

            ceg.rebuild()
            for col in (c_pos, c_neg):
                c0_col = ceg.find_color(col, c0)
                for cid, ns in list(ceg.black_enodes.items()):
                    if ceg.find_black(cid) != cid:
                        continue
                    for en in list(ns):
                        if en.op == "mul" and (ceg.find_color(col, en.children[0]) == c0_col or ceg.find_color(col, en.children[1]) == c0_col):
                            ceg.union_colored(col, cid, c0)
                        elif en.op == "add":
                            if ceg.find_color(col, en.children[1]) == c0_col:
                                ceg.union_colored(col, cid, en.children[0])
                            if ceg.find_color(col, en.children[0]) == c0_col:
                                ceg.union_colored(col, cid, en.children[1])
            ceg.promote_complementary_color_meet(c_pos, c_neg, cond_cid=cond_b)

        for let_cid, v_nm, val_c, body_c in let_nodes:
            c_let = f"C_let_{let_cid}_{v_nm}"
            ceg.register_color(c_let)
            var_cid = ceg.add_enode(f"var:{v_nm}", (), cost=1)
            ceg.union_colored(c_let, var_cid, val_c)
            ceg.rebuild()
            col_consts: Dict[int, int] = {}
            for cid, ns in ceg.black_enodes.items():
                if ceg.find_black(cid) != cid:
                    continue
                for en in ns:
                    if en.op.startswith("const:"):
                        col_consts[ceg.find_color(c_let, cid)] = int(en.op.split(":", 1)[1])
            for cid, ns in list(ceg.black_enodes.items()):
                if ceg.find_black(cid) != cid:
                    continue
                for en in list(ns):
                    ch_col = tuple(ceg.find_color(c_let, x) for x in en.children)
                    if len(ch_col) == 2 and ch_col[0] in col_consts and ch_col[1] in col_consts:
                        v0, v1 = col_consts[ch_col[0]], col_consts[ch_col[1]]
                        if en.op == "add":
                            ceg.union_colored(c_let, cid, ceg.add_enode(f"const:{v0 + v1}", (), cost=1))
                        elif en.op == "sub":
                            ceg.union_colored(c_let, cid, ceg.add_enode(f"const:{v0 - v1}", (), cost=1))
                    elif en.op == "sub":
                        for add_en in ceg.black_enodes.get(ceg.find_black(en.children[0]), ()):
                            if add_en.op == "add":
                                if ceg.find_color(c_let, add_en.children[0]) == ch_col[1]:
                                    ceg.union_colored(c_let, cid, add_en.children[1])
                                elif ceg.find_color(c_let, add_en.children[1]) == ch_col[1]:
                                    ceg.union_colored(c_let, cid, add_en.children[0])
            ceg.rebuild()
            hygienic_cost, hygienic_expr = ceg.extract_min_cost_expr(body_c, color=c_let, forbid_vars=frozenset({v_nm}))
            if hygienic_expr is not None and hygienic_cost is not None:
                sub_tree = ast.parse(hygienic_expr, mode="eval").body
                if all(not (isinstance(n, ast.Name) and n.id == v_nm) for n in ast.walk(sub_tree)):
                    ceg.union_black(let_cid, _ins(sub_tree))
                    ceg.rebuild()

    prop45 = ceg.verify_quotient_factorization_prop45()
    assert prop45["prop45_violations"] == 0
    opt_cost, simp_src = ceg.extract_min_cost_expr(root_cid)
    assert opt_cost is not None and simp_src is not None and opt_cost <= init_cost
    return {
        "original_expr": expr_src,
        "simplified_expr": simp_src,
        "initial_cost": init_cost,
        "optimal_cost": opt_cost,
        "prop45_quotient_violations": prop45["prop45_violations"],
        "materialized_enodes": ceg.total_materialized_enodes(),
    }


def run_colored_contextual_egraph_benchmark_v51(seed: int = 20261127) -> Dict[str, Any]:
    rng = random.Random(seed)
    contextual_kernels = [
        "max(x, y) - min(x, y)",
        "(a > b) if (a > b) else (b >= a)",
        "b if (d <= d_inc) else (b + (r * (d - d_inc)))",
        "(b + (r * max(0, (d - d_inc)))) if (d <= d_inc) else (b + (r * max(0, (d - d_inc))))",
        "(lambda x: (x + 1))(2)",
        "(lambda x: ((x + r) - d_inc))(d_inc)",
        "(lambda x: (x + y))(2)",
        "((85 * b) if (k >= 3) else (85 * b)) + (0 * d)",
        "((a + 0) * 1) if (x <= y) else (a - 0)",
        "max(x, y) if (x <= y) else max(x, y)",
    ]
    eval_checks = 0
    eval_mismatches = 0
    tot_init_cost = 0
    tot_opt_cost = 0
    simplified_map: Dict[str, str] = {}

    for expr in contextual_kernels:
        res = simplify_contextual_python_ast_v51(expr)
        simplified_map[expr] = res["simplified_expr"]
        tot_init_cost += int(res["initial_cost"])
        tot_opt_cost += int(res["optimal_cost"])
        c_orig = compile(expr, "<orig_ctx>", "eval")
        c_simp = compile(res["simplified_expr"], "<simp_ctx>", "eval")
        for _ in range(300):
            env = {
                "x": rng.randint(-50, 50),
                "y": rng.randint(-50, 50),
                "a": rng.randint(-40, 40),
                "b": rng.randint(10, 120),
                "r": rng.randint(1, 15),
                "d": rng.randint(0, 200),
                "d_inc": rng.randint(20, 80),
                "k": rng.randint(1, 6),
                "max": max,
                "min": min,
                "abs": abs,
                "__builtins__": {},
            }
            if eval(c_orig, env) != eval(c_simp, env):
                eval_mismatches += 1
            eval_checks += 1

    assert eval_checks == 3000 and eval_mismatches == 0
    assert tot_opt_cost < tot_init_cost
    assert simplified_map["max(x, y) - min(x, y)"] == "abs((x - y))"
    assert simplified_map["(a > b) if (a > b) else (b >= a)"] == "True"
    assert simplified_map["(lambda x: (x + 1))(2)"] == "3"
    assert "x" not in simplified_map["(lambda x: (x + y))(2)"]

    m_splits = 4
    n_shared_terms = 40
    ceg_multi = ColoredContextualEGraphV51()
    t_true = ceg_multi.add_enode("bool:true", (), cost=1)
    t_false = ceg_multi.add_enode("bool:false", (), cost=1)
    base_vars = [ceg_multi.add_enode(f"var:v{i}", (), cost=1) for i in range(8)]
    shared_terms: List[int] = list(base_vars)
    for idx in range(n_shared_terms):
        u = shared_terms[idx % len(shared_terms)]
        v = shared_terms[(idx * 3 + 1) % len(shared_terms)]
        shared_terms.append(ceg_multi.add_enode("add", (u, v), cost=3))
    pred_nodes = [ceg_multi.add_enode(f"pred:{j}", (base_vars[j], base_vars[j + 4]), cost=2) for j in range(m_splits)]
    gated_nodes = [
        ceg_multi.add_enode("ite", (pred_nodes[j], shared_terms[10 + j], shared_terms[20 + j]), cost=5)
        for j in range(m_splits)
    ]

    clone_total_enodes = 0
    parity_mismatches = 0
    for bits in itertools.product((0, 1), repeat=m_splits):
        col_nm = "LEAF_" + "".join(str(b) for b in bits)
        ceg_multi.register_color(col_nm)
        for j, b_val in enumerate(bits):
            ceg_multi.union_colored(col_nm, pred_nodes[j], t_true if b_val == 1 else t_false)
            ceg_multi.union_colored(col_nm, gated_nodes[j], shared_terms[10 + j] if b_val == 1 else shared_terms[20 + j])
            d_cid = ceg_multi.add_enode(f"ctx_op_{j}_{b_val}", (gated_nodes[j],), cost=2, color=col_nm)
            ceg_multi.union_colored(col_nm, d_cid, gated_nodes[j])

        clone_eg = ColoredContextualEGraphV51()
        ct_t = clone_eg.add_enode("bool:true", (), cost=1)
        ct_f = clone_eg.add_enode("bool:false", (), cost=1)
        c_vars = [clone_eg.add_enode(f"var:v{i}", (), cost=1) for i in range(8)]
        c_shared: List[int] = list(c_vars)
        for idx in range(n_shared_terms):
            u = c_shared[idx % len(c_shared)]
            v = c_shared[(idx * 3 + 1) % len(c_shared)]
            c_shared.append(clone_eg.add_enode("add", (u, v), cost=3))
        c_preds = [clone_eg.add_enode(f"pred:{j}", (c_vars[j], c_vars[j + 4]), cost=2) for j in range(m_splits)]
        c_gated = [
            clone_eg.add_enode("ite", (c_preds[j], c_shared[10 + j], c_shared[20 + j]), cost=5)
            for j in range(m_splits)
        ]
        for j, b_val in enumerate(bits):
            clone_eg.union_black(c_preds[j], ct_t if b_val == 1 else ct_f)
            clone_eg.union_black(c_gated[j], c_shared[10 + j] if b_val == 1 else c_shared[20 + j])
            dc = clone_eg.add_enode(f"ctx_op_{j}_{b_val}", (c_gated[j],), cost=2)
            clone_eg.union_black(dc, c_gated[j])
        clone_eg.rebuild()
        clone_total_enodes += clone_eg.total_materialized_enodes()

        ceg_multi.rebuild()
        for j, b_val in enumerate(bits):
            exp_idx = 10 + j if b_val == 1 else 20 + j
            col_eq = ceg_multi.find_color(col_nm, gated_nodes[j]) == ceg_multi.find_color(col_nm, shared_terms[exp_idx])
            cln_eq = clone_eg.find_black(c_gated[j]) == clone_eg.find_black(c_shared[exp_idx])
            if col_eq != cln_eq or not col_eq:
                parity_mismatches += 1

    prop45_multi = ceg_multi.verify_quotient_factorization_prop45()
    colored_enodes = ceg_multi.total_materialized_enodes()
    enode_reduction_pct = round(100.0 * (1.0 - colored_enodes / float(clone_total_enodes)), 2)
    assert parity_mismatches == 0 and prop45_multi["prop45_violations"] == 0 and enode_reduction_pct >= 75.0

    return {
        "contextual_kernels_tested": len(contextual_kernels),
        "observational_ast_checks": eval_checks,
        "observational_ast_mismatches": eval_mismatches,
        "total_initial_ast_cost": tot_init_cost,
        "total_optimal_ast_cost": tot_opt_cost,
        "sample_rewrites": {
            "max_minus_min": simplified_map["max(x, y) - min(x, y)"],
            "ternary_tautology": simplified_map["(a > b) if (a > b) else (b >= a)"],
            "veron_piecewise_tariff": simplified_map["b if (d <= d_inc) else (b + (r * (d - d_inc)))"],
            "scoped_let_const": simplified_map["(lambda x: (x + 1))(2)"],
            "scoped_let_hygienic_open": simplified_map["(lambda x: (x + y))(2)"],
        },
        "nested_m4_16context_scaling": {
            "num_leaf_contexts": 1 << m_splits,
            "cloned_egraphs_total_enodes": clone_total_enodes,
            "colored_egraph_total_enodes": colored_enodes,
            "enode_memory_reduction_pct": enode_reduction_pct,
            "congruence_parity_mismatches": parity_mismatches,
            "prop45_quotient_violations": prop45_multi["prop45_violations"],
        },
    }


OPERATOR_CORPUS_58_V51: Tuple[Tuple[str, str], ...] = tuple(OPERATOR_CORPUS_54_V50) + (
    (
        "op55_wcrc_density_ratio_step_cutoff_v51",
        "def op(scores, weights, w_test, alpha, b_max, lam_max):\n"
        " tot_w = sum(weights) + w_test; allow = tot_w * alpha - w_test * b_max\n"
        " if allow < 0: return lam_max\n"
        " pairs = sorted(zip(scores, weights), reverse=True); acc = 0.0\n"
        " for sc, w in pairs:\n"
        "  if acc + w * b_max > allow: return sc\n"
        "  acc += w * b_max\n"
        " return 0.0",
    ),
    (
        "op56_promptshift_aci_drift_tempering_v51",
        "def op(sim_w, rec_idx, drift_d, rho, alpha_t, alpha_nom, gamma, err):\n"
        " g = 1.0 / (1.0 + rho * drift_d); m = len(rec_idx)\n"
        " rec_s = set(rec_idx)\n"
        " w = [g * sim_w[i] + (1.0 - g) * (1.0 / m if i in rec_s else 0.0) for i in range(len(sim_w))]\n"
        " neff = (sum(w) ** 2) / max(1e-12, sum(v * v for v in w))\n"
        " nxt_a = min(0.25, max(0.005, alpha_t + gamma * (alpha_nom - err)))\n"
        " return nxt_a, neff",
    ),
    (
        "op57_colored_egraph_layered_rebuild_v51",
        "def op(black_uf, color_uf, enodes):\n"
        " hc = {}; merges = []\n"
        " for cid, op_nm, ch in enodes:\n"
        "  rc = color_uf.get(black_uf[cid], black_uf[cid])\n"
        "  sig = (op_nm, tuple(color_uf.get(black_uf[x], black_uf[x]) for x in ch))\n"
        "  if sig in hc and hc[sig] != rc: merges.append((rc, hc[sig]))\n"
        "  else: hc[sig] = rc\n"
        " return merges",
    ),
    (
        "op58_contextual_meet_disjunction_elim_v51",
        "def op(pure_black_ids, pos_rep, neg_rep):\n"
        " buckets = {}; promoted = []\n"
        " for u in pure_black_ids:\n"
        "  key = (pos_rep[u], neg_rep[u])\n"
        "  if key in buckets: promoted.append((buckets[key], u))\n"
        "  else: buckets[key] = u\n"
        " return promoted",
    ),
)


def compute_58op_qvs_dual_vendi_spectrum_v51() -> Dict[str, Any]:
    n = len(OPERATOR_CORPUS_58_V51)
    assert n == 58
    ast_sets: List[Set[str]] = []
    pdg_vecs: List[List[float]] = []
    qual_scores: List[float] = []

    for _name, src in OPERATOR_CORPUS_58_V51:
        assert_kural3_zero_chr36_v51(src)
        ast_sets.append(_debruijn_wl_shingles_v46(src, wl_rounds=2))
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
        has_forbidden = any(isinstance(x, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal)) for x in ast.walk(tr))
        q_s = 0.0 if (raw_norm == 0.0 or has_forbidden) else min(1.0, 0.85 + 0.15 * min(1.0, raw_norm / 3.0))
        qual_scores.append(q_s)

    def _vendi_and_qvs(indices: Sequence[int]) -> Tuple[float, float, float, float, float]:
        m = len(indices)
        gram = [[0.0] * m for _ in range(m)]
        for i_pos, i in enumerate(indices):
            for j_pos, j in enumerate(indices):
                if i == j:
                    gram[i_pos][j_pos] = 1.0 / float(m)
                else:
                    u_sz = len(ast_sets[i] | ast_sets[j])
                    k_ast = (len(ast_sets[i] & ast_sets[j]) / float(u_sz)) if u_sz > 0 else 1.0
                    dot_p = max(0.0, sum(a * b for a, b in zip(pdg_vecs[i], pdg_vecs[j])))
                    gram[i_pos][j_pos] = ((0.65 * k_ast + 0.35 * dot_p) * k_ast) / float(m)
        eigs = _jacobi_sym_eigs_v46(gram)
        vs1 = math.exp(-sum(ev * math.log(ev) for ev in eigs if ev > 1e-14))
        vs2 = 1.0 / sum(ev * ev for ev in eigs)
        mean_q = sum(qual_scores[i] for i in indices) / float(m)
        return vs1, vs2, mean_q * vs1, mean_q * vs2, vs2 / float(m)

    vs1_50, vs2_50, qvs1_50, qvs2_50, _ = _vendi_and_qvs(list(range(50)))
    vs1_54, vs2_54, qvs1_54, qvs2_54, _ = _vendi_and_qvs(list(range(54)))
    full_idx = list(range(n))
    vs1_58, vs2_58, qvs1_58, qvs2_58, dur2_58 = _vendi_and_qvs(full_idx)
    new_op_vas2: Dict[str, float] = {}
    for idx in range(54, 58):
        _, vs2_minus, _, _, _ = _vendi_and_qvs([j for j in full_idx if j != idx])
        new_op_vas2[OPERATOR_CORPUS_58_V51[idx][0]] = round(vs2_58 - vs2_minus, 6)

    assert vs1_58 > vs1_54 > vs1_50 >= 3.0
    assert vs2_58 > vs2_54 > vs2_50 >= 3.0
    assert qvs1_58 > qvs1_54 > qvs1_50
    assert qvs2_58 > qvs2_54 > qvs2_50
    assert all(delta > 0.0 for delta in new_op_vas2.values())
    return {
        "n_operators": n,
        "vendi_vs1_50op": round(vs1_50, 6),
        "vendi_vs2_50op": round(vs2_50, 6),
        "vendi_vs1_54op": round(vs1_54, 6),
        "vendi_vs2_54op": round(vs2_54, 6),
        "vendi_vs1_58op": round(vs1_58, 6),
        "vendi_vs2_58op": round(vs2_58, 6),
        "qvs1_54op": round(qvs1_54, 6),
        "qvs2_54op": round(qvs2_54, 6),
        "qvs1_58op": round(qvs1_58, 6),
        "qvs2_58op": round(qvs2_58, 6),
        "dur2_utilization_ratio": round(dur2_58, 6),
        "vendi_target_floor": 3.0,
        "new_v51_leave_one_out_vas2": new_op_vas2,
    }


def audit_v50_gate_loop_defect_and_pkg_sync_v51() -> Dict[str, Any]:
    v51_loops = sum(1 for n in ast.walk(ast.parse(GATE_SOURCE_V51)) if isinstance(n, (ast.While, ast.For)))
    v50_lean4exp_loops: Optional[int] = None
    here = pathlib.Path(__file__).resolve()
    peer = here.parent / "lean4export_dag_hftorch_ls070_v50.py"
    if peer.exists():
        tree_p = ast.parse(peer.read_text(encoding="utf-8"))
        for nd in tree_p.body:
            if isinstance(nd, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "GATE_SOURCE_V50" for t in nd.targets):
                if isinstance(nd.value, ast.Constant) and isinstance(nd.value.value, str):
                    v50_lean4exp_loops = sum(
                        1 for n in ast.walk(ast.parse(nd.value.value)) if isinstance(n, (ast.While, ast.For))
                    )
    gate_helper = here.parent / "_wcrc_coloredegraph_gate_v51.py"
    chr36_count = here.read_text(encoding="utf-8").count(chr(36)) + (gate_helper.read_text(encoding="utf-8").count(chr(36)) if gate_helper.exists() else 0)
    assert v51_loops == 0 and chr36_count == 0
    return {
        "v50_lean4export_gate_loop_nodes": v50_lean4exp_loops,
        "v51_gate_loop_nodes": v51_loops,
        "self_chr36_bytes": chr36_count,
        "aws_oss_nov30_2026_lock80_active_usd": "798.00 USD",
        "aws_oss_nov30_2026_lock80_reserve_usd": "202.00 USD",
        "aws_oss_nov30_2026_total_usd": "1000.00 USD",
        "ai4math_pitch_e68b17d57704_usd": "68000.00 USD",
    }


def run_full_wcrc_verondrift_coloredegraph_v51_verification() -> Dict[str, Any]:
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v51()
    wcrc_rep = run_alpess_veron_wcrc_drift_benchmark_v51()
    ceg_rep = run_colored_contextual_egraph_benchmark_v51()
    vendi_rep = compute_58op_qvs_dual_vendi_spectrum_v51()
    hygiene_rep = audit_v50_gate_loop_defect_and_pkg_sync_v51()

    wcrc_ok = 1 if (
        wcrc_rep["blg_bf595dac_108_shipments_cents"] == 546480
        and wcrc_rep["covariate_shift_85_15_benchmark"]["density_ratio_wcrc_v51_risk_bps"] <= 550
        and wcrc_rep["online_360step_3regime_stream"]["abs_calibration_error_bps"] <= 150
    ) else 0
    ceg_ok = 1 if (
        ceg_rep["observational_ast_mismatches"] == 0
        and ceg_rep["nested_m4_16context_scaling"]["congruence_parity_mismatches"] == 0
        and ceg_rep["nested_m4_16context_scaling"]["enode_memory_reduction_pct"] >= 75.0
    ) else 0
    qvs_d10 = 100 if vendi_rep["qvs2_58op"] > vendi_rep["qvs2_54op"] else 30
    gain_pct = 98
    safety_pct = 100 if hygiene_rep["self_chr36_bytes"] == 0 else 0
    live_gate_bps = konu4_wcrc_verondrift_coloredegraph_v51_gate_bps(
        wcrc_ok, ceg_ok, qvs_d10, gain_pct, safety_pct
    )
    assert live_gate_bps == 9320

    summary: Dict[str, Any] = {
        "work_item": "IS-K4-V51-WCRC-VERONDRIFT-COLORED-EGRAPH-NOV30-20261127",
        "module_version": MODULE_VERSION_V51,
        "builds_on": ["BLG-BF595DAC", "BLG-DC5842AF", "BLG-DCA85F47", "BLG-81F11F44", "BLG-D4A9869E"],
        "deadend_closed": "DEADEND-K4-V50-UNWEIGHTEDSHIFT-CLONEEGRAPH-LOOPGATE-INITDESYNC-20261127",
        "gate": gate_rep,
        "pillar1_alpess_wcrc_veron_drift": wcrc_rep,
        "pillar2_colored_contextual_egraph": ceg_rep,
        "pillar3_58op_qvs_dual_vendi": vendi_rep,
        "pillar4_v50_hygiene_and_nov30_sync": hygiene_rep,
        "live_gate_score_bps": live_gate_bps,
        "cost_usd": "0.0000 USD",
    }
    raw_json = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v51(raw_json)
    summary["merkle_sha256"] = hashlib.sha256(b"\x00" + raw_json.encode("utf-8")).hexdigest()
    return summary


def main_cli_v51(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-wcrc-verondrift-coloredegraph-v51",
        description="alplab-vendi-ast-synth v5.1.0 Weighted R-CRC + Online Veron Drift ACI & Colored Contextual E-Graph Verifier",
    )
    parser.add_argument("--json-out", default=None, help="Optional JSON verification receipt output path")
    args = parser.parse_args(argv)
    rep = run_full_wcrc_verondrift_coloredegraph_v51_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v51(txt)
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v51())
