# SPDX-License-Identifier: MIT
"""Unit and adversarial tests for Modal parallel SAT & counterexample runner."""

from __future__ import annotations

import json
import unittest

from alplab_vendi_ast_synth.modal_parallel_sat_counterexample_runner import (
    ModalBudgetPolicy,
    ModalPolicyViolation,
    assert_modal_dispatch_safe,
    encode_pigeonhole_cnf,
    encode_schur_cnf,
    encode_vdw_cnf,
    estimate_shard_micro_usd,
    has_independent_set_of_size,
    is_bicirculant_triangle_free,
    is_graph_triangle_free,
    make_circulant_graph,
    run_full_verification_suite,
    run_parallel_sat_benchmark,
)


class TestModalParallelSatCounterexampleRunner(unittest.TestCase):
    def test_modal_policy_blocks_all_cost_traps(self) -> None:
        with self.assertRaises(ModalPolicyViolation):
            assert_modal_dispatch_safe(ModalBudgetPolicy(shared_endpoint=True), num_shards=4)
        with self.assertRaises(ModalPolicyViolation):
            assert_modal_dispatch_safe(ModalBudgetPolicy(sandbox_mode=True), num_shards=4)
        with self.assertRaises(ModalPolicyViolation):
            assert_modal_dispatch_safe(ModalBudgetPolicy(non_preemptible=True), num_shards=4)
        with self.assertRaises(ModalPolicyViolation):
            assert_modal_dispatch_safe(ModalBudgetPolicy(region_pinned=True), num_shards=4)
        with self.assertRaises(ModalPolicyViolation):
            assert_modal_dispatch_safe(ModalBudgetPolicy(max_containers=251), num_shards=4)
        with self.assertRaises(ModalPolicyViolation):
            assert_modal_dispatch_safe(
                ModalBudgetPolicy(
                    strict_zero_card=True,
                    month_spent_micro_usd=4_499_990,
                ),
                num_shards=8,
                est_seconds_per_shard=10.0,
            )

    def test_starter_micro_usd_cost_math(self) -> None:
        # 1 physical core + 512 MiB (0.5 GiB) for 3600s:
        # CPU: 13.1 micro-USD/s * 3600 = 47,160 micro-USD
        # RAM: 1.11 micro-USD/s * 3600 =  3,996 micro-USD
        # Total = 51,156 micro-USD (~0.051156 USD per container-hour)
        cost_1h = estimate_shard_micro_usd(cpu_cores=1.0, memory_mib=512, duration_seconds=3600.0)
        self.assertEqual(cost_1h, 51_156)
        # 25.00 USD soft cap covers 488 full 1-core/512MiB container-hours
        self.assertEqual(25_000_000 // cost_1h, 488)

    def test_cube_and_conquer_sat_benchmarks(self) -> None:
        policy = ModalBudgetPolicy(strict_zero_card=True)

        v4, c4 = encode_schur_cnf(4, colors=2)
        res4 = run_parallel_sat_benchmark("S2_n4", v4, c4, cube_depth=3, policy=policy)
        self.assertEqual(res4["status"], "SAT")
        self.assertEqual(res4["num_shards"], 8)
        self.assertTrue(res4["witness_verified"])

        v5, c5 = encode_schur_cnf(5, colors=2)
        res5 = run_parallel_sat_benchmark("S2_n5", v5, c5, cube_depth=3, policy=policy)
        self.assertEqual(res5["status"], "UNSAT")
        self.assertEqual(res5["num_shards"], 8)

        w8_v, w8_c = encode_vdw_cnf(8, k=3)
        res_w8 = run_parallel_sat_benchmark("W33_n8", w8_v, w8_c, cube_depth=4, policy=policy)
        self.assertEqual(res_w8["status"], "SAT")
        self.assertEqual(res_w8["num_shards"], 16)
        self.assertTrue(res_w8["witness_verified"])

        w9_v, w9_c = encode_vdw_cnf(9, k=3)
        res_w9 = run_parallel_sat_benchmark("W33_n9", w9_v, w9_c, cube_depth=4, policy=policy)
        self.assertEqual(res_w9["status"], "UNSAT")
        self.assertEqual(res_w9["num_shards"], 16)

        php_v, php_c = encode_pigeonhole_cnf(5, 4)
        res_php = run_parallel_sat_benchmark("PHP_5_4", php_v, php_c, cube_depth=3, policy=policy)
        self.assertEqual(res_php["status"], "UNSAT")

    def test_ramsey_witnesses_and_bicirculant_filter(self) -> None:
        adj_35 = make_circulant_graph(35, [1, 7, 11, 16])
        self.assertTrue(is_graph_triangle_free(adj_35))
        has_i9, _ = has_independent_set_of_size(adj_35, 9)
        self.assertFalse(has_i9)

        adj_38 = make_circulant_graph(38, [1, 3, 5, 12, 19])
        self.assertTrue(is_graph_triangle_free(adj_38))
        has_i10, _ = has_independent_set_of_size(adj_38, 10)
        self.assertFalse(has_i10)

        # Triangle in block A: 1 + 2 = 3 mod 20 -> must be rejected
        self.assertFalse(is_bicirculant_triangle_free(20, [1, 2, 3], [1, 4], [0]))
        # Cross-block triangle: c1 - c2 = 3 - 0 = 3 in S_A -> must be rejected
        self.assertFalse(is_bicirculant_triangle_free(20, [3], [1], [0, 3]))
        # Sum-free and disjoint cross diffs -> triangle-free
        self.assertTrue(is_bicirculant_triangle_free(20, [1, 3], [1, 4], [0, 2, 7]))

    def test_full_suite_receipt_reproducible_and_zero_chr36(self) -> None:
        r1 = run_full_verification_suite(mode="local", strict_zero_card=True)
        r2 = run_full_verification_suite(mode="local", strict_zero_card=True)
        self.assertEqual(r1["receipt_sha256"], r2["receipt_sha256"])
        self.assertTrue(r1["ramsey_certifications"]["R3_9_n35_circulant_1_7_11_16"]["certified"])
        self.assertTrue(
            r1["ramsey_certifications"]["R3_10_n38_circulant_1_3_5_12_19"]["certified"]
        )
        self.assertEqual(r1["ast_counterexample_scan"]["sound_xor_add_violations"], 0)
        self.assertEqual(r1["ast_counterexample_scan"]["unsound_div_mul_counterexamples_found"], 4)
        raw = json.dumps(r1).encode("utf-8")
        self.assertEqual(raw.count(36), 0)


if __name__ == "__main__":
    unittest.main()
