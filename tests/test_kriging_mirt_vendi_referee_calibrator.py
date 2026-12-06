#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for Kriging-MIRT + Schur-Vendi Referee Calibrator & Pure-AST Gate.

Zero literal ASCII 36 characters (chr(36) == 0) and zero worker email strings.
"""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = ROOT / "src"
if SRC_DIR.is_dir() and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import kriging_mirt_vendi_referee_calibrator as kmrc  # noqa: E402


class TestKrigingMirtVendiRefereeCalibrator(unittest.TestCase):
    def test_01_pure_ast_zero_call_zero_assert_and_zero_chr36(self) -> None:
        info = kmrc.verify_pure_ast_contract()
        self.assertEqual(info["co_names"], [])
        self.assertEqual(info["ast_calls"], [])
        self.assertEqual(info["ast_tries"], [])
        self.assertEqual(info["module_ast_asserts"], [])
        self.assertEqual(info["chr36_count"], 0)
        mod_src = pathlib.Path(kmrc.__file__).read_text(encoding="utf-8")
        self.assertNotIn("gmail" + ".com", mod_src.lower())
        with open(__file__, "r", encoding="utf-8") as fh:
            t_src = fh.read()
            self.assertEqual(t_src.count(chr(36)), 0)
            self.assertNotIn("gmail" + ".com", t_src.lower())

    def test_02_bool_smuggling_and_type_hostile_probes(self) -> None:
        base = [9000, 9500, 12000, 9000, 40000, 1100]
        for idx in range(6):
            for bval in (True, False):
                args = base[:]
                args[idx] = bval  # type: ignore[assignment]
                self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(*args), -35000)

        for bad in (2.5, float("nan"), float("inf"), None, "9000", [9000]):
            for idx in range(6):
                args = base[:]
                args[idx] = bad  # type: ignore[assignment]
                self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(*args), -31000)

    def test_03_domain_and_rejection_boundaries(self) -> None:
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(10001, 9500, 12000, 9000, 40000, 1100), -31000)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 999, 9000, 40000, 1100), -31000)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(7499, 9500, 12000, 9000, 40000, 1100), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 7499, 12000, 9000, 40000, 1100), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 3999, 3500, 40000, 1100), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 8000, 2999, 40000, 1100), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 8000, 8001, 40000, 1100), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 12000, 9000, 0, 1100), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 12000, 9000, 40000, 0), 0)
        self.assertEqual(kmrc.referee_vendi_calibration_gate_bps(9000, 9500, 12000, 9000, 40000, -560), 0)

    def test_04_gate_monotonicity_and_range(self) -> None:
        s_low = kmrc.referee_vendi_calibration_gate_bps(7500, 7500, 4000, 3000, 1, 1)
        s_mid = kmrc.referee_vendi_calibration_gate_bps(9086, 9703, 19350, 14877, 40000, 1179)
        s_max = kmrc.referee_vendi_calibration_gate_bps(10000, 10000, 20000, 15000, 250000, 5000)
        self.assertEqual(s_low, 60000)
        self.assertLess(s_low, s_mid)
        self.assertLess(s_mid, s_max)
        self.assertEqual(s_max, 75000)

    def test_05_6field_coi0_and_zero_prior_overlap(self) -> None:
        self.assertEqual(len(kmrc.LIVE_30_RECORDS), 30)
        self.assertTrue(kmrc.verify_6field_coi0(kmrc.LIVE_30_RECORDS, "fsporkulub"))
        ids = {r.bulgu_id for r in kmrc.LIVE_30_RECORDS}
        self.assertEqual(len(ids & kmrc.PRIOR_CALIBRATION_IDS), 0)

        leaked = kmrc.RefereeCalibrationRecord(
            "BLG-F0EA532E", "ADAY", "deepseek-v4.1-flash", "KONU-4-ONCU-ARGE-VITRIN", "matematik",
            "acct:fsporkulubu9", "KOTA-K4-fsporkulub-202612051935", "kota_doldurucu",
            3, 2, 3, 3, 2, 3, True, False, False, False, "2026-12-05T21:26:18Z",
            "Proxy-agent COI leak witness",
        )
        self.assertFalse(kmrc.verify_6field_coi0([leaked], "fsporkulub"))

    def test_06_exact_rational_kappa_moment_parity_and_prevalence_paradox(self) -> None:
        skew_r1 = [3] * 26 + [2, 2, 2, 0]
        skew_r2 = [3] * 25 + [2, 3, 2, 2, 0]
        ku, _ = kmrc.exact_cohen_kappa_fraction(skew_r1, skew_r2, [0, 1, 2, 3], "none")
        ac1 = kmrc.exact_gwet_ac_fraction(skew_r1, skew_r2, [0, 1, 2, 3], "none")
        kq, _ = kmrc.exact_cohen_kappa_fraction(skew_r1, skew_r2, [0, 1, 2, 3], "quadratic")
        kq_m = kmrc.exact_qwk_moment_formula(skew_r1, skew_r2)
        self.assertEqual(kq, kq_m)
        self.assertGreater(ac1, ku)
        self.assertEqual(kmrc.exact_pabak_fraction([1, 1, 0, 0], [1, 1, 0, 1]), Fraction(1, 2))

    def test_07_kural5v5_incumbent_upgrade_and_makbuz_decoupling(self) -> None:
        self.assertEqual(
            kmrc.evaluate_kural5v5_decision(9.0, 3, 3, 3, False, False, False, True, incumbent_aday_score=7.0),
            "ADAY_USTUN_DEVIR",
        )
        self.assertEqual(
            kmrc.evaluate_kural5v5_decision(7.0, 3, 2, 2, False, False, False, True, incumbent_aday_score=7.0),
            "ZAYIF_ALT_MUKERRER",
        )
        self.assertEqual(
            kmrc.evaluate_kural5v5_decision(8.0, 3, 2, 3, False, False, False, False),
            "ADAY_MAKBUZ_DOGRULA",
        )
        self.assertEqual(
            kmrc.evaluate_kural5v5_decision(8.0, 3, 3, 2, True, False, False, True),
            "ZAYIF",
        )

    def test_08_live_30_calibration_loo_and_crn_superiority(self) -> None:
        rep = kmrc.analyze_live_30_calibration()
        tot = rep["total_0_to_9"]  # type: ignore[index]
        self.assertEqual(tot["kappa_quadratic_rational"], "944/1039")
        self.assertEqual(tot["gwet_ac2_rational"], "22339/23023")

        sw7 = rep["threshold_sweep"]["tau_7"]  # type: ignore[index]
        self.assertEqual(sw7["r2_clean_vs_db_rational"], "14/15")
        self.assertGreater(sw7["f1"], rep["threshold_sweep"]["tau_6"]["f1"])  # type: ignore[index]
        self.assertGreater(sw7["f1"], rep["threshold_sweep"]["tau_8"]["f1"])  # type: ignore[index]

        loo = rep["loo_kriging_calibration"]  # type: ignore[index]
        self.assertLess(loo["loo_mae_kriging_mirt_family"], loo["loo_mae_raw_r1"])
        self.assertLess(loo["loo_rmse_kriging_mirt_family"], loo["loo_rmse_raw_r1"])
        self.assertLess(loo["loo_mae_kriging_mirt_family"], loo["loo_mae_negative_control_per_author"])
        self.assertLess(loo["loo_mae_kriging_mirt_family"], loo["loo_mae_negative_control_subhalf_deadzone"])

        crn = rep["crn_180_benchmark"]  # type: ignore[index]
        self.assertLess(crn["rmse_kriging_mirt"], crn["rmse_hierarchical_family"])
        self.assertLess(crn["rmse_hierarchical_family"], crn["rmse_raw_r1"])
        self.assertGreater(crn["f1_kriging_kural5v5"], crn["f1_raw_kural5v4a"])
        self.assertGreaterEqual(rep["gate_score_bps"], 68000)  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main(verbosity=2)
