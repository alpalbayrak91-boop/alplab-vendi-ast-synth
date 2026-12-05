#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit test suite for Kriging-MIRT Vendi CAT Operator & Zero-Call Pure-AST Gate.

Zero literal ASCII 36 characters (chr(36) == 0).
"""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = ROOT / "src"
if SRC_DIR.is_dir() and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import kriging_mirt_vendi_cat as kmvc  # noqa: E402


class TestKrigingMirtVendiCat(unittest.TestCase):
    def test_01_pure_ast_zero_call_and_zero_chr36(self) -> None:
        info = kmvc.verify_pure_ast_contract()
        self.assertEqual(info["co_names"], [])
        self.assertEqual(info["ast_calls"], [])
        self.assertEqual(info["ast_tries"], [])
        self.assertEqual(info["chr36_count"], 0)
        with open(__file__, "r", encoding="utf-8") as fh:
            self.assertEqual(fh.read().count(chr(36)), 0)

    def test_02_bool_smuggling_and_type_hostile_probes(self) -> None:
        base = [5000, 4000, 500, 40000, 3000]
        for idx in range(5):
            for bval in (True, False):
                args = base[:]
                args[idx] = bval  # type: ignore[assignment]
                self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(*args), -35000)

        for bad in (3.5, float("nan"), float("inf"), None, "5000", [5000]):
            for idx in range(5):
                args = base[:]
                args[idx] = bad  # type: ignore[assignment]
                self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(*args), -31000)

    def test_03_domain_and_rejection_boundaries(self) -> None:
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(999, 4000, 500, 40000, 3000), -31000)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(5000, 4000, 500, 40000, 10001), -31000)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(2999, 2600, 500, 40000, 3000), 0)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(4000, 2499, 500, 40000, 3000), 0)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(4000, 4001, 500, 40000, 3000), 0)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(5000, 4000, 500, 0, 3000), 0)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(5000, 4000, 500, -146630, 3000), 0)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(5000, 4000, 0, 40000, 3000), 0)
        self.assertEqual(kmvc.kriging_mirt_vendi_gate_bps(5000, 4000, 500, 40000, 4501), 0)

    def test_04_gate_monotonicity_and_range(self) -> None:
        s_low = kmvc.kriging_mirt_vendi_gate_bps(3000, 2500, 1, 1, 4500)
        s_mid = kmvc.kriging_mirt_vendi_gate_bps(5500, 4500, 800, 40000, 3500)
        s_max = kmvc.kriging_mirt_vendi_gate_bps(9000, 8000, 4000, 250000, 500)
        self.assertGreaterEqual(s_low, 60000)
        self.assertLessEqual(s_low, s_mid)
        self.assertLessEqual(s_mid, s_max)
        self.assertEqual(s_max, 75000)

    def test_05_schur_hadamard_kernel_spd_and_renyi_order(self) -> None:
        bank = kmvc.build_item_bank(n_items=48, seed=12345)
        vs1, vs2, min_eig = kmvc.compute_vendi_scores(bank)
        self.assertGreaterEqual(min_eig, 0.039999)
        self.assertGreaterEqual(vs2, 1.0)
        self.assertLessEqual(vs2, vs1 + 1e-9)
        self.assertLessEqual(vs1, 48.0 + 1e-9)

    def test_06_matern32_analytic_gradient_and_kriging_variance_bounds(self) -> None:
        bank = kmvc.build_item_bank(n_items=12, seed=99)
        atlas = kmvc.SpatialItemKrigingAtlas(bank, seed=101)
        for pt in [(0.37, -0.82, 1.14), atlas.anchors[0]]:
            _, grad, post_var = atlas.query(0, pt)
            self.assertGreaterEqual(post_var, 0.0)
            self.assertLessEqual(post_var, atlas.prior_var + 1e-12)
            eps = 1e-6
            for d in range(3):
                pt_p = list(pt)
                pt_m = list(pt)
                pt_p[d] += eps
                pt_m[d] -= eps
                rp, _, _ = atlas.query(0, pt_p)
                rm, _, _ = atlas.query(0, pt_m)
                fd = (rp - rm) / (2.0 * eps)
                self.assertAlmostEqual(grad[d], fd, places=5)

    def test_07_paired_crn_cat_benchmark_superiority(self) -> None:
        bench = kmvc.run_cat_benchmark(n_examinees=24, test_len=12, n_items=48, seed=20261205)
        pols = bench["policies"]  # type: ignore[index]
        ours = pols["KrigingSchurVendiCAT"]  # type: ignore[index]
        greedy = pols["GreedyFisherDOpt"]  # type: ignore[index]
        strat = pols["AlphaStratifiedCAT"]  # type: ignore[index]
        neg_loo = pols["SingleExamineeBernoulliLOOKriging"]  # type: ignore[index]

        self.assertLess(ours["rmse"], greedy["rmse"])
        self.assertLess(ours["rmse"], strat["rmse"])
        self.assertLess(ours["rmse"], neg_loo["rmse"])
        self.assertGreaterEqual(ours["vs1"], 3.0)
        self.assertGreaterEqual(ours["vs2"], 2.5)
        self.assertLessEqual(ours["max_exposure"], 0.36)
        self.assertGreaterEqual(bench["gate_score_bps"], 65000)  # type: ignore[arg-type]


if __name__ == "__main__":
    unittest.main(verbosity=2)
