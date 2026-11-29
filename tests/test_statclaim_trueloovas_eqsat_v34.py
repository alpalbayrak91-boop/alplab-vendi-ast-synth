#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Adversarial, regression, SARIF v2.1.0, and Lean 4 parity suite for StatClaim + True-LOO VAS v3.4.0."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

_HERE = pathlib.Path(__file__).resolve()
for _cand in (
    _HERE.parents[1] / "src",
    _HERE.parents[1] / "vitrin",
    _HERE.parents[1],
):
    if _cand.is_dir() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

try:
    from alplab_vendi_ast_synth.statclaim_trueloovas_eqsat_v34 import (
        ExactRatEqSatSplicerV34,
        LEAN4_THEOREM_COUNT_V34,
        PORTFOLIO_12_OPERATOR_SPECS_V34,
        ProofObligationV34,
        PureASTBoundedEvaluatorV34,
        check_candidate_ast_safety_v34,
        compile_statclaim_certificate_v34,
        compute_gap_scores_v34,
        compute_trace_normalized_vendi_v34,
        compute_true_loo_vas_v34,
        evaluate_ast_pure_v34,
        evaluate_statclaim_vas_dag_request_v34,
        generate_veron_corridor_tasks_v34,
        handle_statclaim_v34_http,
        konu4_statclaim_trueloovas_v34_gate_bps,
        run_full_v34_verification,
        verify_six_v32_defect_closures_v34,
    )
except ImportError:
    from statclaim_trueloovas_eqsat_v34 import (  # type: ignore
        ExactRatEqSatSplicerV34,
        LEAN4_THEOREM_COUNT_V34,
        PORTFOLIO_12_OPERATOR_SPECS_V34,
        ProofObligationV34,
        PureASTBoundedEvaluatorV34,
        check_candidate_ast_safety_v34,
        compile_statclaim_certificate_v34,
        compute_gap_scores_v34,
        compute_trace_normalized_vendi_v34,
        compute_true_loo_vas_v34,
        evaluate_ast_pure_v34,
        evaluate_statclaim_vas_dag_request_v34,
        generate_veron_corridor_tasks_v34,
        handle_statclaim_v34_http,
        konu4_statclaim_trueloovas_v34_gate_bps,
        run_full_v34_verification,
        verify_six_v32_defect_closures_v34,
    )


class TestStatClaimTrueLooVasEqSatV34(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_zero_conames_and_spoof_immunity(self) -> None:
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps.__code__.co_names, ())

        class SpoofInt(int):
            pass

        for bad in (None, True, False, 80.0, float("nan"), float("inf"), "80", SpoofInt(80)):
            self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(bad, 80, 80, 80, 80, 80), -34000)
            self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(80, 80, 80, 80, 80, bad), -34000)

        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(-1, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(101, 80, 80, 80, 80, 80), -30000)
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(59, 100, 100, 100, 100, 100), -27000)
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(60, 60, 60, 60, 60, 60), 6200)
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(80, 80, 80, 80, 80, 80), 32360)
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(99, 98, 97, 99, 98, 100), 65104)
        self.assertEqual(konu4_statclaim_trueloovas_v34_gate_bps(100, 100, 100, 100, 100, 100), 68120)

    def test_02_d1_boolean_kleene_eqsat_blocks_sybil_8clones(self) -> None:
        closures = verify_six_v32_defect_closures_v34()
        self.assertEqual(closures["D1_sybil8_bool_verdict"], "REJECT")
        self.assertEqual(closures["D1_sybil8_unique_eclasses"], 1)
        h_true = ExactRatEqSatSplicerV34.eclass_hash("x if True else y")
        h_x = ExactRatEqSatSplicerV34.eclass_hash("x")
        h_not = ExactRatEqSatSplicerV34.eclass_hash("y if not True else x")
        self.assertEqual(h_true, h_x)
        self.assertEqual(h_not, h_x)

    def test_03_d2_chained_comparison_evaluator_and_egraph_parity(self) -> None:
        src_chain = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    w = 8.0 if 45.0 <= d_km < 90.0 <= 120.0 else 1.0\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + w))\n"
        )
        src_conj = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    w = 8.0 if (45.0 <= d_km and d_km < 90.0) else 1.0\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + w))\n"
        )
        ev = PureASTBoundedEvaluatorV34(src_chain)
        self.assertEqual(ev(60.0, 0.5, 0.5, 0.2, 40.0, 80.0), 48.0)
        self.assertEqual(ev(95.0, 0.5, 0.5, 0.2, 40.0, 80.0), 41.0)
        self.assertEqual(
            ExactRatEqSatSplicerV34.eclass_hash(src_chain),
            ExactRatEqSatSplicerV34.eclass_hash(src_conj),
        )

    def test_04_d3_compress_then_hash_exact_rational_quotients(self) -> None:
        c1 = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (d_km / 6.0) + (d_km / 6.0)))\n"
        )
        c2 = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (d_km / 3.0)))\n"
        )
        comp1 = ExactRatEqSatSplicerV34.compress_ast_via_exactrat_eqsat(c1)
        comp2 = ExactRatEqSatSplicerV34.compress_ast_via_exactrat_eqsat(c2)
        self.assertEqual(ExactRatEqSatSplicerV34.eclass_hash(comp1), ExactRatEqSatSplicerV34.eclass_hash(comp2))

    def test_05_d4_d5_d6_preloop_cliff_trace_vas_and_arity(self) -> None:
        for scale in (0.5, 1.0, 2.0, 7.5):
            k_mat = [[scale if i == j else 0.0 for j in range(5)] for i in range(5)]
            spec = compute_trace_normalized_vendi_v34(k_mat)
            self.assertAlmostEqual(spec["vs_1"], 5.0, places=5)
            self.assertAlmostEqual(spec["vs_2"], 5.0, places=5)
            vas = compute_true_loo_vas_v34(k_mat, [f"h{i}" for i in range(5)])
            self.assertEqual(vas["loo_vs2"], [4.0, 4.0, 4.0, 4.0, 4.0])
            self.assertEqual(vas["vas_2"], [1.0, 1.0, 1.0, 1.0, 1.0])

        ok_0, errs_0 = check_candidate_ast_safety_v34("def veron_dispatch_quote():\n    return 50.0\n")
        self.assertFalse(ok_0)
        self.assertTrue(any("INVALID_ENTRYPOINT_SIGNATURE" in e for e in errs_0))

        ds = generate_veron_corridor_tasks_v34(n_per_task=10, seed=42)
        cliff = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    j = 0.0 if d_km <= 50.5 else 32.0\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + j))\n"
        )
        sc_c, inv_c, _ = evaluate_ast_pure_v34(cliff, ds, ["T0_cliff51", "T1_crunch"])
        self.assertFalse(inv_c)
        self.assertLessEqual(max(sc_c), 0.20)

    def test_06_statclaim_obligations_gapscore_and_sarif_http(self) -> None:
        cert_fail = compile_statclaim_certificate_v34(
            [
                ProofObligationV34("OBL-OK", "FORMALLY_PROVED_LEAN4", "thm1", True, 1.0, "ok"),
                ProofObligationV34("OBL-BAD", "UNVERIFIED", "none", True, 1.0, "unverified tier"),
            ],
            lean4_sha256="abc",
        )
        self.assertFalse(cert_fail["protocol_certified"])

        gap = compute_gap_scores_v34(
            [[1.0, 0.0], [1.0, 0.0], [0.0, 1.0]],
            ["e0", "e0", "e1"],
            demands=[0.9, 0.9, 0.8],
        )
        self.assertEqual(gap["gap_scores"][0], 0.0)
        self.assertEqual(gap["gap_scores"][1], 0.0)
        self.assertAlmostEqual(gap["gap_scores"][2], 0.8, places=5)

        cands = [{"candidate_id": n, "code": s, "regime_tag": f} for n, f, s in PORTFOLIO_12_OPERATOR_SPECS_V34]
        res = evaluate_statclaim_vas_dag_request_v34({"candidates": cands})
        self.assertEqual(res["verdict"], "ACCEPT")
        self.assertEqual(res["unique_eclasses"], 12)
        self.assertGreaterEqual(res["dual_vendi_min"], 3.0)
        self.assertGreaterEqual(res["qvs_2"], 3.0)
        self.assertEqual(res["statclaim_certificate"]["lean4_theorem_count"], LEAN4_THEOREM_COUNT_V34)

        st_trav, _, _ = handle_statclaim_v34_http(
            "POST",
            "/v1/synth/statclaim-trueloovas",
            {"Content-Type": "application/json"},
            json.dumps({"candidates": cands, "artifact_uri": "../etc/passwd"}).encode("utf-8"),
        )
        self.assertEqual(st_trav, 422)

    def test_07_full_v34_suite_and_zero_ascii36(self) -> None:
        rep = run_full_v34_verification(pbt_trials=2000, seed=20261129)
        self.assertEqual(rep["live_witness_gate_bps"], 65104)
        self.assertEqual(rep["kural3_ascii36_bytes"], 0)
        self.assertTrue(rep["portfolio_12op"]["qvs_2"] >= 3.0)
        for p in (_HERE,):
            self.assertEqual(p.read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
