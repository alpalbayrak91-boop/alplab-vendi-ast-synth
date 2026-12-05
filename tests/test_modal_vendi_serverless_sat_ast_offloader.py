# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-7BD4854C45 Modal 1.7.0 Vendi SAT/DRAT & Bit-Blasted AST Offloader."""

from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.modal_vendi_serverless_sat_ast_offloader import (  # noqa: E402
    BitBlastedAstEquivalenceEngine,
    Erdos149ThreeTierStrongCliqueAuditor,
    LowImpactCpuGovernor,
    ModalMultiplierBudgetGuard,
    ModalShardSpec,
    compute_vendi_profile,
    dispatch_vendi_sat_shards,
    probe_modal_runtime,
    run_strat_7bd4854c45_full_suite,
    verify_drat_proof,
)


class TestModalVendiServerlessSatAstOffloader(unittest.TestCase):
    def test_modal_multiplier_trap_guard_and_nano_usd_accounting(self) -> None:
        guard = ModalMultiplierBudgetGuard(card_verified=True)
        sbox = ModalShardSpec(64, 2, 4, 15, use_sandbox=True)
        rej = guard.evaluate_and_reserve(sbox)
        self.assertFalse(rej["approved"])
        self.assertTrue(rej["blocked_by_trap_guard"])
        self.assertIn("MODAL_SANDBOX_3X_CPU_TRAP", rej["trap_reasons"])

        clean = ModalShardSpec(64, 2, 4, 15, use_sandbox=False, preemptible=True)
        ok = guard.evaluate_and_reserve(clean)
        self.assertTrue(ok["approved"])
        self.assertEqual(ok["cost_nano_usd"], 33_676_800)
        self.assertEqual(ok["max_monthly_batches_under_safe_cap"], 846)

        comp = guard.compare_function_vs_compound_traps()
        self.assertGreater(comp["sandbox_cpu_ratio"], 3.0)
        self.assertGreater(comp["compound_cpu_ratio"], 15.7)
        self.assertEqual(comp["clean_monthly_batches"], 846)
        self.assertEqual(comp["compound_trap_monthly_batches"], 53)

    def test_unverified_card_5_usd_cap_enforced(self) -> None:
        guard = ModalMultiplierBudgetGuard(card_verified=False, spent_nano_usd=4_980_000_000)
        clean = ModalShardSpec(64, 2, 4, 15)
        rej = guard.evaluate_and_reserve(clean)
        self.assertFalse(rej["approved"])
        self.assertIn("MONTHLY_SAFE_CEILING_EXCEEDED", rej["trap_reasons"])

    def test_cpu_governor_and_modal_probe(self) -> None:
        snap = LowImpactCpuGovernor.snapshot_cpu_load()
        self.assertGreaterEqual(snap["cpu_count"], 1)
        self.assertIn(snap["recommended_local_workers"], (1, 2))
        rt = probe_modal_runtime()
        self.assertIn(
            rt["execution_route"],
            (
                "MODAL_CLOUD_MAP",
                "MODAL_LOCAL_ENTRYPOINT_THROTTLED",
                "STDLIB_SEQUENTIAL_THROTTLED",
            ),
        )

    def test_qvendi_profile_clone_invariance_and_monotone_diversity(self) -> None:
        identical = [[1.0, 0.0], [1.0, 0.0], [1.0, 0.0]]
        prof_id = compute_vendi_profile(identical)
        self.assertAlmostEqual(prof_id["vs1"], 1.0, places=5)
        self.assertAlmostEqual(prof_id["vs2"], 1.0, places=5)
        self.assertAlmostEqual(prof_id["vs_inf"], 1.0, places=5)

        diverse = [[1.0, 0.0], [-1.0, 0.0], [0.0, 1.0], [0.0, -1.0]]
        prof_div = compute_vendi_profile(diverse)
        self.assertGreater(prof_div["vs1"], 1.9)
        self.assertGreater(prof_div["vs2"], 1.9)
        self.assertGreater(prof_div["vs_inf"], 1.9)

    def test_drat_rup_and_rat_verifier_accepts_valid_and_rejects_forged(self) -> None:
        cnf = [[1, 2], [-1, 2], [1, -2], [-1, -2]]
        valid_steps = [("a", (2,)), ("a", (-2,)), ("a", ())]
        ver_ok = verify_drat_proof(cnf, valid_steps)
        self.assertTrue(ver_ok["verified"])
        self.assertTrue(ver_ok["derives_empty_clause"])

        forged = verify_drat_proof([[1, 2]], [("a", ())])
        self.assertFalse(forged["verified"])

        rat_steps = [("a", (1,)), ("a", (2,))]
        ver_rat_prefix = verify_drat_proof([[1, 2], [-1, 2]], rat_steps)
        self.assertFalse(ver_rat_prefix["derives_empty_clause"])
        self.assertNotIn("failed_step", ver_rat_prefix)

    def test_php43_vendi_shard_dispatch_unsat_drat_certified(self) -> None:
        php_clauses = []
        for p in range(4):
            php_clauses.append([p * 3 + h + 1 for h in range(3)])
        for h in range(3):
            for p1 in range(4):
                for p2 in range(p1 + 1, 4):
                    php_clauses.append([-(p1 * 3 + h + 1), -(p2 * 3 + h + 1)])
        out = dispatch_vendi_sat_shards(php_clauses, num_vars=12, branch_depth=3, select_k=4)
        self.assertEqual(out["total_shards_executed"], 8)
        self.assertFalse(out["overall_sat"])
        self.assertTrue(out["all_unsat_shards_drat_verified"])
        self.assertGreaterEqual(out["cube_plan"]["vs2_gain"], 0.0)

    def test_bit_blasted_ast_equivalence_and_counterexamples(self) -> None:
        audit = BitBlastedAstEquivalenceEngine.run_six_operator_audit(width=5)
        self.assertEqual(audit["operators_tested"], 6)
        self.assertTrue(audit["all_expectations_matched"])
        self.assertTrue(audit["all_unsat_drat_verified"])
        by_id = {r["operator_id"]: r for r in audit["results"]}
        self.assertTrue(by_id["AST-BV-01-ADD-CARRY-IDENTITY"]["proven_equivalent"])
        self.assertTrue(by_id["AST-BV-03-DIETZ-OVERFLOW-FREE-FLOOR-AVG"]["proven_equivalent"])
        self.assertIsNotNone(by_id["AST-BV-04-NAIVE-SUM-AVG-OVERFLOW-BUG"]["counterexample"])
        self.assertIsNotNone(by_id["AST-BV-05-ASHR-VS-TRUNC-DIV2-SIGNED-BUG"]["counterexample"])
        self.assertIsNotNone(by_id["AST-BV-06-SUB-BORROW-WRONG-SHIFT-BUG"]["counterexample"])

    def test_trt_7f06abb2_g6_three_tier_and_delta2_general_host_sat(self) -> None:
        g6 = Erdos149ThreeTierStrongCliqueAuditor.verify_g6_three_tier_separation()
        self.assertEqual(g6["max_degree"], 3)
        self.assertEqual(g6["omega_tier1_A_only"], 5)
        self.assertEqual(g6["omega_tier2_without_B_bridges"], 6)
        self.assertEqual(g6["omega_tier3_full_host"], 7)
        self.assertTrue(g6["strict_3tier_hierarchy"])

        d2_sat = Erdos149ThreeTierStrongCliqueAuditor.solve_general_3tier_strong_clique_delta2(5)
        self.assertTrue(d2_sat["sat"])
        self.assertGreaterEqual(d2_sat["clique_edge_count"], 5)

        d2_unsat = Erdos149ThreeTierStrongCliqueAuditor.solve_general_3tier_strong_clique_delta2(6)
        self.assertFalse(d2_unsat["sat"])
        self.assertTrue(d2_unsat["drat_verified"])

    def test_arxiv_2607_02698_and_odd_graph_o4_line_diameter(self) -> None:
        o4 = Erdos149ThreeTierStrongCliqueAuditor.verify_arxiv_2607_02698_and_odd_graph_o4()
        self.assertEqual(o4["delta4_strong_clique_upper_bound"], 20)
        self.assertEqual(o4["odd_graph_o4_vertices"], 35)
        self.assertEqual(o4["odd_graph_o4_edges"], 70)
        self.assertEqual(o4["edge_pairs_checked"], 2415)
        self.assertTrue(o4["diam_line_graph_o4_equals_3"])
        self.assertTrue(o4["refutes_cambie_conjecture_1_9"])

    def test_full_suite_and_zero_chr36_invariant(self) -> None:
        suite = run_strat_7bd4854c45_full_suite()
        self.assertEqual(len(suite["receipt_sha256"]), 64)
        mod_file = (
            REPO_ROOT
            / "src"
            / "alplab_vendi_ast_synth"
            / "modal_vendi_serverless_sat_ast_offloader.py"
        )
        self.assertEqual(mod_file.read_bytes().count(36), 0)
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
