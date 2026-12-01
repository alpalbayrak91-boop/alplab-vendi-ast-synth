"""Unit tests for KONU-4 Vendi-Guided Modal/PySAT SAT+DRAT & Pure-AST Sharder."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from src.alplab_vendi_ast_synth.vendi_modal_pysat_drat_counterexample_sharder import (
    MODAL_MAX_CONCURRENT_CONTAINERS,
    MODAL_SAFE_MONTHLY_CAP_NANO_USD,
    Erdos149StrongCliqueAuditor,
    Erdos617R6FrontierAuditor,
    ModalStarterBudgetGuard,
    compile_pure_ast_lambda,
    compute_vendi_score_order2,
    run_full_konu4_modal_vendi_suite,
    run_vendi_ast_counterexample_sweep,
    select_vendi_diverse_cubes,
    verify_rup_proof,
)


class TestVendiModalPysatDratSharder(unittest.TestCase):
    def test_modal_budget_guard_exact_nano_usd(self) -> None:
        guard = ModalStarterBudgetGuard(card_verified=True)
        res = guard.reserve_batch(
            num_shards=64, cores_per_shard=2, gib_per_shard=4, seconds_per_shard=15
        )
        self.assertTrue(res["approved"])
        self.assertEqual(res["estimated_nano_usd"], 33_676_800)
        self.assertEqual(
            res["remaining_nano_usd"], MODAL_SAFE_MONTHLY_CAP_NANO_USD - 33_676_800
        )
        with self.assertRaises(ValueError):
            guard.reserve_batch(num_shards=MODAL_MAX_CONCURRENT_CONTAINERS + 1)

    def test_vendi_score_order2_bounds_and_cube_gain(self) -> None:
        self.assertAlmostEqual(compute_vendi_score_order2([[1.0, 0.0], [0.0, 1.0]]), 2.0, places=6)
        self.assertAlmostEqual(compute_vendi_score_order2([[1.0, 0.0], [1.0, 0.0]]), 1.0, places=6)

        php3_2 = [
            [1, 2], [3, 4], [5, 6],
            [-1, -3], [-1, -5], [-3, -5],
            [-2, -4], [-2, -6], [-4, -6],
        ]
        rep = select_vendi_diverse_cubes(php3_2, branch_vars=(1, 2, 3, 4), num_cubes=4)
        self.assertEqual(rep["num_selected"], 4)
        self.assertGreater(rep["vendi_vs2"], rep["baseline_vs2"])
        self.assertGreater(rep["vs2_gain"], 0.0)

    def test_rup_proof_verification_on_php3_2(self) -> None:
        php3_2 = [
            [1, 2], [3, 4], [5, 6],
            [-1, -3], [-1, -5], [-3, -5],
            [-2, -4], [-2, -6], [-4, -6],
        ]
        valid_steps = [
            [-3, -4], [-5, 2], [-6, 1], [-5], [6], [1], [-3], [4], [-2], [],
        ]
        rep = verify_rup_proof(php3_2, valid_steps)
        self.assertTrue(rep["verified"])
        self.assertTrue(rep["derives_empty_clause"])

        invalid_steps = [[1, 3], []]
        bad_rep = verify_rup_proof(php3_2, invalid_steps)
        self.assertFalse(bad_rep["verified"])

    def test_pure_ast_counterexample_sweep_and_co_names_guard(self) -> None:
        sweep = run_vendi_ast_counterexample_sweep()
        self.assertEqual(sweep["rules_evaluated"], 4)
        by_id = {r["rule_id"]: r for r in sweep["results"]}
        self.assertFalse(by_id["AST-RULE-01-FLOORDIV-DIST"]["equivalent_on_sweep"])
        self.assertFalse(by_id["AST-RULE-02-SIGNED-MOD-NEG"]["equivalent_on_sweep"])
        self.assertTrue(by_id["AST-RULE-03-BITWISE-XOR-AND-ADD"]["equivalent_on_sweep"])
        self.assertFalse(by_id["AST-RULE-04-BITWISE-OR-AND-DRIFT"]["equivalent_on_sweep"])
        with self.assertRaises(ValueError):
            compile_pure_ast_lambda("abs(a)", ("a",))

    def test_erdos149_refutation_and_two_tier_boundary(self) -> None:
        ref = Erdos149StrongCliqueAuditor.refute_naive_closed_neighborhood_reduction()
        self.assertEqual(ref["total_strong_clique_edges"], 20)
        self.assertTrue(ref["all_20_pairwise_strong"])
        self.assertEqual(ref["closed_neighborhood_A_size"], 8)
        self.assertEqual(ref["internal_edges_in_A_count"], 12)
        self.assertEqual(ref["boundary_edges_A_to_B_count"], 8)
        self.assertEqual(ref["naive_A_only_theoretical_max_edges"], 16)
        self.assertTrue(ref["naive_reduction_misses_k20"])
        self.assertTrue(ref["two_tier_reduction_captures_all_20"])

    def test_erdos617_r6_t31_and_r3_ag23_balanced(self) -> None:
        t31 = Erdos617R6FrontierAuditor.verify_r6_k37_t31_averaging_table()
        self.assertEqual(t31["k37_total_edges"], 666)
        self.assertEqual(t31["sparsest_class_max_edges"], 111)
        self.assertEqual(t31["seven_vertex_max_class_edges"], 16)
        self.assertTrue(t31["all_d0_to_5_contradict_t31"])

        k36 = Erdos617R6FrontierAuditor.verify_k36_single_class_window()
        self.assertEqual(k36["k36_total_edges"], 630)
        self.assertEqual(k36["sparsest_class_max_edges"], 105)
        elim = {
            row["min_deg_d"]: row["eliminated_by_t31_at_105"]
            for row in k36["t31_min_degree_elimination_at_e105"]
        }
        for d in (0, 1, 2, 3, 4):
            self.assertTrue(elim[d])

        r3 = Erdos617R6FrontierAuditor.verify_affine_plane_balanced_coloring_r3()
        self.assertEqual(r3["checked_four_sets"], 126)
        self.assertTrue(r3["all_four_sets_balanced"])

    def test_full_suite_integration(self) -> None:
        suite = run_full_konu4_modal_vendi_suite()
        self.assertIn("active_transport", suite["environment"])
        self.assertTrue(suite["rup_proof_verification"]["verified"])
        self.assertTrue(suite["erdos_149_audit"]["delta2_k5_sat"]["sat"])
        self.assertFalse(suite["erdos_149_audit"]["delta2_k6_unsat"]["sat"])
        self.assertTrue(suite["erdos_149_audit"]["delta4_k20_sat"]["sat"])


if __name__ == "__main__":
    unittest.main()
