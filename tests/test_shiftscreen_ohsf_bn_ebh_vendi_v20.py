# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest & Property-Based Test Suite for ShiftScreen-OHSF-BN-Vendi v2.0.0
(IS-K4-SHIFTSCREEN-OHSF-BN-VENDI-V20-20261129 / FLEX-202611290305-472572 / FLEX-202611290305-EC493E).
Zero external dependencies, zero ASCII-36 characters (USD only, KURAL-3).
"""
from __future__ import annotations

from fractions import Fraction
import io
import json
import pathlib
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

_ROOT = pathlib.Path(__file__).resolve().parents[1]
for _cand in (_ROOT / "src", _ROOT / "tools"):
    if _cand.exists() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

try:
    from alplab_vendi_ast_synth.shiftscreen_ohsf_bn_ebh_vendi_v20 import (
        CausalDelayedOhsfStreamControllerV20,
        CausalDelayedQuarantineQueue,
        CausalLeakageError,
        DelayedFeedbackTicket,
        ExactRationalBnPhaseAuditorV20,
        GATE_SOURCE_OHSF_V20,
        MODULE_VERSION_SHIFTSCREEN_OHSF_V20,
        WORK_ITEM_SHIFTSCREEN_OHSF_V20,
        assert_kural3_zero_chr36_ohsf_v20,
        audit_shiftscreen_8op_vendi_portfolio_v20,
        export_shiftscreen_ohsf_sarif_v210,
        konu4_shiftscreen_ohsf_bn_v20_gate_bps,
        lim_theorem6_full_deflated_q,
        lim_theorem6_truncated_v1_q,
        main_shiftscreen_ohsf_v20_cli,
        run_delayed_ohsf_synthetic_and_alpess_benchmark,
        run_full_shiftscreen_ohsf_v20_verification,
        verify_pure_ast_6ring_gate_v20,
    )
except ImportError:
    from shiftscreen_ohsf_bn_ebh_vendi_v20 import (
        CausalDelayedOhsfStreamControllerV20,
        CausalDelayedQuarantineQueue,
        CausalLeakageError,
        DelayedFeedbackTicket,
        ExactRationalBnPhaseAuditorV20,
        GATE_SOURCE_OHSF_V20,
        MODULE_VERSION_SHIFTSCREEN_OHSF_V20,
        WORK_ITEM_SHIFTSCREEN_OHSF_V20,
        assert_kural3_zero_chr36_ohsf_v20,
        audit_shiftscreen_8op_vendi_portfolio_v20,
        export_shiftscreen_ohsf_sarif_v210,
        konu4_shiftscreen_ohsf_bn_v20_gate_bps,
        lim_theorem6_full_deflated_q,
        lim_theorem6_truncated_v1_q,
        main_shiftscreen_ohsf_v20_cli,
        run_delayed_ohsf_synthetic_and_alpess_benchmark,
        run_full_shiftscreen_ohsf_v20_verification,
        verify_pure_ast_6ring_gate_v20,
    )


class TestShiftScreenOhsfBnVendiV20(unittest.TestCase):
    def test_01_metadata_and_kural3_zero_chr36(self) -> None:
        self.assertEqual(MODULE_VERSION_SHIFTSCREEN_OHSF_V20, "2.0.0")
        self.assertEqual(WORK_ITEM_SHIFTSCREEN_OHSF_V20, "IS-K4-SHIFTSCREEN-OHSF-BN-VENDI-V20-20261129")
        assert_kural3_zero_chr36_ohsf_v20(GATE_SOURCE_OHSF_V20)
        with self.assertRaises(AssertionError):
            assert_kural3_zero_chr36_ohsf_v20("bad " + chr(36) + "100")

    def test_02_pure_ast_6ring_gate_hostile_and_hessian(self) -> None:
        rep = verify_pure_ast_6ring_gate_v20(pbt_trials=2000, seed=20261129)
        self.assertEqual(rep["co_names_count"], 0)
        self.assertEqual(rep["is_op_guards"], 288)
        self.assertEqual(rep["hostile_probes_210"], 210)
        self.assertEqual(rep["dunders_invoked"], 0)
        self.assertEqual(rep["hessian_mismatches"], 0)
        self.assertEqual(rep["min_unit_step_bps"], 160)
        self.assertEqual(rep["min_pass_60_bps"], 6000)
        self.assertEqual(rep["lock_80_bps"], 30600)
        self.assertEqual(rep["max_pass_100_bps"], 64800)
        self.assertEqual(rep["separation_cliff_bps"], 33500)

    def test_03_lim_d4_full_theorem6_deflator_vs_legacy_v1(self) -> None:
        gap_rows = ExactRationalBnPhaseAuditorV20.audit_lim_thm6_deflation_gap(n=330, m=40, q=0.10)
        for row in gap_rows:
            if row["kappa_b_over_n"] <= 1.0:
                self.assertIsNotNone(row["full_thm6_q_prime"])
                self.assertLess(row["full_thm6_q_prime"], row["legacy_v1_q_prime"])
                self.assertGreater(row["v1_overestimation_factor"], 1.0)
            else:
                self.assertIsNone(row["full_thm6_q_prime"])
        self.assertIsNone(lim_theorem6_full_deflated_q(10, 4, 11.0, 0.10))
        self.assertIsNotNone(lim_theorem6_truncated_v1_q(10, 4, 10.0, 0.10))

    def test_04_exact_single_group_bn_phase_sweep(self) -> None:
        res = ExactRationalBnPhaseAuditorV20.exact_single_group_bn_phase_sweep()
        rows = res["rows"]
        self.assertGreaterEqual(res["wbh_inflation_b1_to_b100_bps"], 390)
        wbh_vals = [r["exact_fdr_wbh_float"] for r in rows]
        self.assertEqual(wbh_vals, sorted(wbh_vals))
        self.assertTrue(rows[0]["wbh_below_nominal_q"])
        self.assertTrue(rows[-1]["wbh_exceeds_oracle_q_pi0"])
        self.assertTrue(all(r["ebh_valid"] for r in rows))

    def test_05_exact_lim_mechanism2_binomial_heavy_breach(self) -> None:
        res = ExactRationalBnPhaseAuditorV20.exact_lim_mechanism2_binomial_heavy_breach()
        for row in res["rows"]:
            self.assertTrue(row["exceeds_nominal_q"])
            self.assertGreater(row["exact_fdr_wbh_float"], 0.10)

    def test_06_exact_two_group_pooled_wbh_breach_vs_ohs_ebh(self) -> None:
        res = ExactRationalBnPhaseAuditorV20.exact_two_group_hierarchical_pooled_breach()
        self.assertTrue(res["pooled_wbh_breach"])
        self.assertGreater(Fraction(res["exact_pooled_wbh_fdr_str"]), Fraction(1, 5))
        self.assertLessEqual(Fraction(res["exact_ohs_e_h0_at_t0_str"]), Fraction(1, 1))
        self.assertEqual(Fraction(res["exact_ohs_ebh_fdr_str"]), Fraction(0, 1))
        self.assertEqual(Fraction(res["exact_ohs_ebh_power_str"]), Fraction(1, 1))

    def test_07_ohsf_d1_causal_quarantine_blocks_lookahead(self) -> None:
        q = CausalDelayedQuarantineQueue()
        tk = DelayedFeedbackTicket(
            arrival_step=5, reveal_step=10, group_id=2, score=-1.5, weight=4.0, decision=True, is_null_secret=True
        )
        q.enqueue(tk)
        self.assertEqual(q.drain_matured(current_step=10), [])
        with self.assertRaises(CausalLeakageError):
            q.assert_no_premature_access(tk, current_step=10)
        self.assertEqual(q.temporal_leakage_violations, 1)
        matured = q.drain_matured(current_step=11)
        self.assertEqual(len(matured), 1)
        self.assertEqual(q.matured_nulls_count, 1)

    def test_08_ohsf_d2_d3_capped_elond_and_other_group_exclusion(self) -> None:
        ctrl = CausalDelayedOhsfStreamControllerV20(
            initial_group_nulls={0: [(1.0, 1.0), (2.0, 1.0), (3.0, 1.0), (4.0, 1.0)], 2: []},
            num_groups_k=3,
            alpha_fdr=0.10,
            qw_rank_frac=0.25,
            horizon_t=10,
            prefix_center_u=0,
        )
        out1 = ctrl.step(group_id=2, cand_score=10.0, cand_weight=1.0, delay_steps=2, is_null_ground_truth=True, u_decision=0.5)
        self.assertEqual(out1["e_within"], 0.0)
        self.assertEqual(out1["e_between"], 0.0)
        self.assertLessEqual(out1["alpha_t_r"], 0.10)
        out2 = ctrl.step(group_id=2, cand_score=0.5, cand_weight=1.0, delay_steps=2, is_null_ground_truth=False, u_decision=0.5)
        self.assertEqual(out2["own_pool_size"], 0)
        out3 = ctrl.step(group_id=2, cand_score=0.5, cand_weight=1.0, delay_steps=2, is_null_ground_truth=False, u_decision=0.5)
        self.assertEqual(out3["own_pool_size"], 0)
        out4 = ctrl.step(group_id=2, cand_score=0.5, cand_weight=1.0, delay_steps=2, is_null_ground_truth=False, u_decision=0.5)
        self.assertEqual(out4["own_pool_size"], 1)
        self.assertEqual(out4["temporal_leakage"], 0)

    def test_09_multi_delay_synthetic_and_alpess_5corridor_fdr_control(self) -> None:
        bench = run_delayed_ohsf_synthetic_and_alpess_benchmark(n_streams=120, horizon_t=80, alpha_fdr=0.10, seed=20261129)
        self.assertEqual(len(bench["regimes"]), 6)
        for rg in bench["regimes"]:
            self.assertEqual(rg["temporal_leakage_ohsf_v20"], 0)
            self.assertTrue(rg["fdr_controlled_below_alpha"])
            self.assertLessEqual(rg["sup_fdr_ohsf_v20"], 0.10)
            self.assertGreater(rg["sup_fdr_pooled_breach"], 0.25)
            self.assertGreater(rg["recall_ohsf_v20"], rg["recall_fixed_ohs"])
            self.assertGreater(rg["recall_ohsf_v20"], rg["recall_within_only_coldstart"])

    def test_10_creativdc_iai_8op_vendi_qvs2_and_loo_vas2(self) -> None:
        v_rep = audit_shiftscreen_8op_vendi_portfolio_v20()
        self.assertEqual(v_rep["n_operators"], 8)
        self.assertGreaterEqual(v_rep["pruned_wl2_vs1"], 5.5)
        self.assertGreaterEqual(v_rep["pruned_wl2_vs2"], 5.0)
        self.assertGreaterEqual(v_rep["qvs2"], 5.0)
        self.assertGreater(v_rep["vs2_gain_over_raw_ast"], 2.0)
        self.assertLess(v_rep["max_offdiag_cosine"], 0.60)
        for delta in v_rep["leave_one_out_vas2"].values():
            self.assertGreater(delta, 0.0)

    def test_11_cli_json_and_sarif_v210_parity(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            j_path = pathlib.Path(tmp) / "ohsf-v20-receipt.json"
            s_path = pathlib.Path(tmp) / "ohsf-v20-report.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main_shiftscreen_ohsf_v20_cli(["--self-test", "--json-out", str(j_path), "--sarif-out", str(s_path)])
            self.assertEqual(rc, 0)
            j_doc = json.loads(j_path.read_text(encoding="utf-8"))
            s_doc = json.loads(s_path.read_text(encoding="utf-8"))
            self.assertEqual(s_doc["version"], "2.1.0")
            self.assertEqual(s_doc["runs"][0]["properties"]["merkleSha256"], j_doc["merkle_sha256"])
            self.assertEqual(j_doc["kural3_chr36_bytes"], 0)
            rep2 = run_full_shiftscreen_ohsf_v20_verification()
            self.assertEqual(rep2["merkle_sha256"], j_doc["merkle_sha256"])
            sarif2 = export_shiftscreen_ohsf_sarif_v210(rep2)
            self.assertEqual(sarif2["runs"][0]["properties"]["liveGateScoreBps"], j_doc["live_gate_score_bps"])


if __name__ == "__main__":
    unittest.main()
