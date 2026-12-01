# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 CIFT-01 Vendi-EGraph Entropy Pruning,
OpenQuantumProblems/35.lean Unified AME(n,d) Closure, and Erdos #21 |V|=19
Local-Excess & Linear-Edge Reduction Suite.

Currency rule (KURAL-3): strictly USD, zero ASCII-36 characters.
"""

from __future__ import annotations

from pathlib import Path
import unittest

from src.alplab_vendi_ast_synth.cift01_vendi_egraph_oqp35_e21_suite import (
    build_konu4_turn_summary,
    cift01_vendi_egraph_oqp35_gate_bps,
    run_cift01_vendi_egraph_experiment,
    verify_erdos21_v19_local_excess_and_linear_edges,
    verify_oqp35_ame_and_rains_shadow,
)


class TestCift01VendiEGraphOqp35E21Suite(unittest.TestCase):
    def test_pure_ast_gate_zero_co_names_and_boundaries(self) -> None:
        self.assertEqual(cift01_vendi_egraph_oqp35_gate_bps.__code__.co_names, ())
        full_score = cift01_vendi_egraph_oqp35_gate_bps(
            773, 89, 121, 0, 5024, 4871,
            4, 6, -500,
            5, 9, 8, 2,
            0, 0, 1,
            5432, 5310,
            1, 0, 0,
        )
        self.assertEqual(full_score, 10000)
        reg_score = cift01_vendi_egraph_oqp35_gate_bps(
            773, 89, 121, 1, 5024, 4871,
            4, 6, -500,
            5, 9, 8, 2,
            0, 0, 1,
            5432, 5310,
            1, 0, 0,
        )
        self.assertEqual(reg_score, 7400)

    def test_cift01_vendi_egraph_experiment_and_deadend_guard(self) -> None:
        res = run_cift01_vendi_egraph_experiment()
        self.assertEqual(res["total_datasets"], 773)
        self.assertEqual(res["strict_wins_vs_faster_greedy_dag"], 89)
        self.assertEqual(res["strict_wins_vs_faster_bottom_up"], 121)
        self.assertEqual(res["regressions_vs_faster_greedy_dag"], 0)
        self.assertTrue(res["raw_ast_collapse_confirmed"])
        self.assertLess(res["raw_carrier_vendi"]["vs1"], 3.0)
        self.assertGreaterEqual(res["schur_hadamard_vendi"]["vs1"], 3.0)
        self.assertGreaterEqual(res["schur_hadamard_vendi"]["vs2"], 3.0)

    def test_oqp35_ame_witnesses_and_rains_shadow_nogo(self) -> None:
        oqp = verify_oqp35_ame_and_rains_shadow()
        self.assertTrue(oqp["ame_4_3_verified"])
        self.assertTrue(oqp["ame_4_5_verified"])
        self.assertTrue(oqp["ame_4_7_verified"])
        self.assertTrue(oqp["ame_4_9_composite_odd_verified"])
        self.assertTrue(oqp["ame_6_2_verified"])
        self.assertTrue(oqp["ame_5_2_verified"])
        self.assertTrue(oqp["ame_4_2_no_go_verified"])
        self.assertEqual(oqp["ame_4_2_rains_shadow_norm_sq"], -0.5)

    def test_erdos21_v19_local_excess_and_linear_edges(self) -> None:
        e21 = verify_erdos21_v19_local_excess_and_linear_edges()
        self.assertEqual(len(e21["v19_profiles"]), 5)
        self.assertEqual(e21["n4_5_min_linear_edges"], 8)
        self.assertEqual(e21["n4_5_deg2_edges"], 4)
        self.assertEqual(e21["n4_9_deg2_edges"], 12)
        self.assertEqual(e21["n4_9_min_edge_deg4"], 2)

    def test_full_summary_and_zero_chr36_kural3(self) -> None:
        summary = build_konu4_turn_summary()
        self.assertEqual(summary["gate_bps"], 10000)
        self.assertTrue(summary["co_names_empty"])
        self.assertEqual(summary["chr36_count"], 0)
        test_text = Path(__file__).read_text(encoding="utf-8")
        self.assertEqual(test_text.count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main()
