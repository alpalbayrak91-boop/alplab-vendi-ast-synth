# SPDX-License-Identifier: MIT
"""Unit and verification tests for modal_magma_sat_vendi_scanner."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth.modal_magma_sat_vendi_scanner import (
    MODAL_STARTER_SAFE_CAP_NANO_USD,
    ModalStarterBudgetGuard,
    canonical_witness_assignments,
    check_modal_runtime,
    magma_structural_features,
    order2_vendi_score,
    parse_equation,
    rank_shards_by_vendi_diversity,
    run_implication_scan,
    solve_shard_core,
    verify_counterexample,
)


class TestModalMagmaSatVendiScanner(unittest.TestCase):
    def test_01_spdx_and_zero_chr36_hygiene(self) -> None:
        src_path = (
            pathlib.Path(__file__).resolve().parents[1]
            / "src"
            / "alplab_vendi_ast_synth"
            / "modal_magma_sat_vendi_scanner.py"
        )
        raw = src_path.read_bytes()
        self.assertEqual(raw.count(36), 0, "KURAL-3 violation: chr(36) found in source")
        self.assertTrue(
            raw.decode("utf-8").startswith("# SPDX-License-Identifier: MIT"),
            "Missing SPDX-License-Identifier: MIT header",
        )

    def test_02_nano_usd_budget_guard_exactness(self) -> None:
        guard = ModalStarterBudgetGuard()
        est = guard.estimate_batch(shards=16, cpu_cores=1, ram_gib_milli=512, max_seconds_per_shard=30)
        self.assertTrue(est.within_safe_cap)
        # 16 * 1 * 30 * 13100 = 6_288_000 CPU nano-USD
        # ceil(16 * 512 * 30 * 2220 / 1000) = ceil(545587200 / 1000) = 545_588 RAM nano-USD
        self.assertEqual(est.worst_case_nano_usd, 6_288_000 + 545_588)
        guard.reserve(est.worst_case_nano_usd)
        self.assertEqual(guard.spent_nano_usd, est.worst_case_nano_usd)
        with self.assertRaises(RuntimeError):
            guard.reserve(MODAL_STARTER_SAFE_CAP_NANO_USD)

    def test_03_canonical_rgs_witness_symmetry_breaking(self) -> None:
        # 2 variables on order 3: (0,0), (0,1) -> Bell(2) = 2
        self.assertEqual(canonical_witness_assignments(2, 3), [(0, 0), (0, 1)])
        # 3 variables on order 2: (0,0,0), (0,0,1), (0,1,0), (0,1,1) -> 4
        self.assertEqual(len(canonical_witness_assignments(3, 2)), 4)
        # 3 variables on order 3: Bell(3) = 5
        self.assertEqual(len(canonical_witness_assignments(3, 3)), 5)

    def test_04_vendi_vs2_bounds_and_shard_ranking(self) -> None:
        identical = [(1.0, 0.0, 0.0), (1.0, 0.0, 0.0), (1.0, 0.0, 0.0)]
        self.assertAlmostEqual(order2_vendi_score(identical), 1.0, places=9)
        diverse = [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)]
        vs2_div = order2_vendi_score(diverse)
        self.assertGreater(vs2_div, 1.5)
        self.assertLessEqual(vs2_div, 3.0)
        shards = canonical_witness_assignments(3, 3)
        ranked = rank_shards_by_vendi_diversity(shards)
        self.assertEqual(sorted(ranked), sorted(shards))

    def test_05_assoc_not_comm_order2_stdlib_and_verify(self) -> None:
        res = solve_shard_core(
            "(x * y) * z = x * (y * z)",
            "x * y = y * x",
            order=2,
            witness_tuple=(0, 1),
            prefer_cadical=False,
        )
        self.assertTrue(res["sat"])
        self.assertTrue(res["verified"])
        self.assertEqual(res["backend"], "stdlib_dpll")
        prem = parse_equation("(x * y) * z = x * (y * z)")
        conc = parse_equation("x * y = y * x")
        ok, witness = verify_counterexample(prem, conc, res["table"])  # type: ignore[arg-type]
        self.assertTrue(ok)
        self.assertIsNotNone(witness)
        feats = magma_structural_features(res["table"])  # type: ignore[arg-type]
        self.assertEqual(len(feats), 6)
        self.assertAlmostEqual(feats[4], 1.0, places=9)  # Associativity ratio = 1.0

    def test_06_central_groupoid_unsat_order2_and_order3(self) -> None:
        # Knuth central groupoid (x*y)*(y*z)=y has no models of order 2 or 3
        for n in (2, 3):
            res = solve_shard_core(
                "(x * y) * (y * z) = y",
                "x * y = y * x",
                order=n,
                witness_tuple=(0, 1),
                prefer_cadical=False,
            )
            self.assertFalse(res["sat"])

    def test_07_left_distributive_not_idempotent_scan(self) -> None:
        report = run_implication_scan(
            "x * (y * z) = (x * y) * (x * z)",
            "x = x * x",
            orders=(2,),
            use_modal_cloud=False,
            prefer_cadical=False,
        )
        self.assertEqual(report["min_counterexample_order"], 2)
        self.assertGreaterEqual(report["counterexample_vendi_vs2"], 1.0)
        runtime = check_modal_runtime()
        self.assertIn("recommended_backend", runtime)


if __name__ == "__main__":
    unittest.main()
