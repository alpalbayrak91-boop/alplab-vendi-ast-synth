"""Unit tests for Independent DRAT (RUP+RAT+Deletion) Cube-and-Conquer Certifier."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC_DIR = ROOT / "src"
for p in (str(SRC_DIR), str(ROOT)):
    if p not in sys.path:
        sys.path.insert(0, p)

from alplab_vendi_ast_synth.modal_drat_cube_certifier import (
    MODAL_MAX_CONTAINERS,
    ModalDratDispatcher,
    build_php_cnf,
    build_ramsey_r33_cnf,
    build_schur_s2_cnf,
    build_vdw_w2_33_cnf,
    detect_modal_environment,
    estimate_modal_batch_nano_usd,
    generate_complete_binary_cubes,
    run_combinatorial_drat_benchmark_suite,
    verify_cube_cover_completeness,
    verify_drat_proof,
    verify_sat_witness,
)


class TestModalDratCubeCertifier(unittest.TestCase):
    def test_budget_estimator_exact_nano_usd(self) -> None:
        # 8 shards * 10s * (1 * 13_100 + 1 * 2_220) = 80 * 15_320 = 1_225_600 nano-USD
        est = estimate_modal_batch_nano_usd(8, cores_per_shard=1, gib_per_shard=1, seconds_per_shard=10)
        self.assertEqual(est, 1_225_600)
        with self.assertRaises(ValueError):
            estimate_modal_batch_nano_usd(MODAL_MAX_CONTAINERS + 1)

    def test_drat_verifier_supports_rup_rat_and_deletion(self) -> None:
        formula = [[1, 2], [1, -2], [-1, 2], [-1, -2]]
        # Step 0: RAT addition of fresh literal [99] (pivot 99 has no -99 in DB -> vacuously RAT)
        # Step 1: delete [99]
        # Step 2: RUP [1]
        # Step 3: RUP []
        drat = ["99 0", "d 99 0", "1 0", "0"]
        cert = verify_drat_proof(formula, drat)
        self.assertTrue(cert["verified"])
        self.assertTrue(cert["derived_empty_clause"])
        self.assertEqual(cert["rat_steps"], 1)
        self.assertEqual(cert["del_steps"], 1)
        self.assertEqual(cert["rup_steps"], 2)

    def test_drat_verifier_rejects_tampered_proof(self) -> None:
        formula = [[1, 2], [-1, 2], [1, -2]]  # SAT (1=True, 2=True)
        bad_drat = ["-2 0", "0"]
        cert = verify_drat_proof(formula, bad_drat)
        self.assertFalse(cert["verified"])
        self.assertEqual(cert["failed_step_index"], 0)

    def test_sat_witness_verifier_catches_invalid_model(self) -> None:
        clauses = [[1, 2], [-1, -2]]
        self.assertTrue(verify_sat_witness(clauses, [1, -2])["valid"])
        self.assertFalse(verify_sat_witness(clauses, [1, 2])["valid"])
        self.assertFalse(verify_sat_witness(clauses, [1, -1])["valid"])

    def test_cube_cover_completeness_check(self) -> None:
        cubes = generate_complete_binary_cubes((1, 2, 3))
        self.assertEqual(len(cubes), 8)
        self.assertTrue(verify_cube_cover_completeness((1, 2, 3), cubes)["complete"])
        self.assertFalse(verify_cube_cover_completeness((1, 2, 3), cubes[:-1])["complete"])

    def test_combinatorial_benchmarks_live_certified(self) -> None:
        suite = run_combinatorial_drat_benchmark_suite()
        self.assertEqual(suite["benchmarks_run"], 7)
        self.assertTrue(suite["all_certified"])
        by_name = {r["problem_name"]: r for r in suite["results"]}
        self.assertEqual(by_name["Ramsey_R33_K5_SAT"]["global_status"], "SAT")
        self.assertEqual(by_name["Ramsey_R33_K6_UNSAT"]["global_status"], "UNSAT")
        self.assertEqual(by_name["Schur_S2_N4_SAT"]["global_status"], "SAT")
        self.assertEqual(by_name["Schur_S2_N5_UNSAT"]["global_status"], "UNSAT")
        self.assertEqual(by_name["VdW_W2_33_N8_SAT"]["global_status"], "SAT")
        self.assertEqual(by_name["VdW_W2_33_N9_UNSAT"]["global_status"], "UNSAT")
        self.assertEqual(by_name["PHP_5_4_8Shards_UNSAT"]["global_status"], "UNSAT")
        self.assertEqual(by_name["PHP_5_4_8Shards_UNSAT"]["num_shards"], 8)
        self.assertGreater(by_name["PHP_5_4_8Shards_UNSAT"]["total_drat_rup_steps"], 0)

    def test_environment_detection_structure(self) -> None:
        env = detect_modal_environment()
        self.assertIn("active_transport", env)
        self.assertIn("cloud_dispatch_ready", env)


if __name__ == "__main__":
    unittest.main()
