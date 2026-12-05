# SPDX-License-Identifier: MIT
"""Unit and property tests for KONU-4 Schur-Complement k-DPP + DAG-Sharing AST Operator."""

from __future__ import annotations

import math
import pathlib
import unittest

from konu4.schur_kdpp_dag_pruning_operator import (
    analyze_ast_candidate,
    build_psd_cosine_kernel,
    compute_bt_dag_cost_sum_gf,
    compute_vendi_scores,
    enumerate_bt_dag_cost_sum_brute,
    run_konu4_ast_benchmark,
    schur_kdpp_dag_gate_bps,
    select_schur_kdpp_dag_pruning,
)


class TestSchurKdppDagPruningOperator(unittest.TestCase):
    def test_zero_global_pure_ast_gate(self) -> None:
        self.assertEqual(schur_kdpp_dag_gate_bps.__code__.co_names, ())
        ok_score = schur_kdpp_dag_gate_bps(9000, 9000, 3000, 8, 4, 52000)
        self.assertGreater(ok_score, 0)
        self.assertEqual(schur_kdpp_dag_gate_bps(4000, 4000, 5000, 8, 4, 52000), -31000)
        self.assertEqual(schur_kdpp_dag_gate_bps(9000, 9000, 1000, 4, 5, 52000), -35000)
        self.assertEqual(schur_kdpp_dag_gate_bps(9000, 9000, 1000, 8, 4, 29999), -35000)

    def test_sybil_neutral_redex_alpha_canonicalization(self) -> None:
        s1 = analyze_ast_candidate("(x + y) + 0")
        s2 = analyze_ast_candidate("1 * (b + a)")
        s3 = analyze_ast_candidate("((u + v) ** 1) - 0")
        self.assertEqual(s1.canonical_sexpr, s2.canonical_sexpr)
        self.assertEqual(s1.canonical_sexpr, s3.canonical_sexpr)

    def test_dag_cost_strictly_beats_tree_cost_on_shared_subexpr(self) -> None:
        st = analyze_ast_candidate("((x + 1) * (x + 1)) + ((x + 1) * (x + 1))")
        self.assertEqual(st.cost_tree, 7)
        self.assertEqual(st.cost_dag, 3)
        self.assertLess(st.cost_dag, st.cost_tree)

    def test_fail_closed_nan_and_bool_guards(self) -> None:
        with self.assertRaises(ValueError):
            compute_vendi_scores([[1.0, float("nan")], [float("nan"), 1.0]])
        with self.assertRaises(ValueError):
            compute_vendi_scores([[True, 0.0], [0.0, 1.0]])
        st = [analyze_ast_candidate("x + 1"), analyze_ast_candidate("x * 2")]
        ker = build_psd_cosine_kernel(st)
        with self.assertRaises(ValueError):
            select_schur_kdpp_dag_pruning(st, ker, beam_size=True)

    def test_vendi_orthogonal_vs_identical_bounds(self) -> None:
        vs1_id, vs2_id = compute_vendi_scores([[1.0, 1.0, 1.0], [1.0, 1.0, 1.0], [1.0, 1.0, 1.0]])
        self.assertAlmostEqual(vs1_id, 1.0, places=6)
        self.assertAlmostEqual(vs2_id, 1.0, places=6)
        vs1_orth, vs2_orth = compute_vendi_scores([[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])
        self.assertAlmostEqual(vs1_orth, 3.0, places=6)
        self.assertAlmostEqual(vs2_orth, 3.0, places=6)

    def test_benchmark_exceeds_konu4_vendi_threshold(self) -> None:
        report = run_konu4_ast_benchmark(beam_size=8)
        schur = report["schur_kdpp_dag"]
        greedy = report["greedy_ast_size"]
        self.assertGreaterEqual(schur["vs1"], 3.50)
        self.assertGreaterEqual(schur["vs2"], 3.05)
        self.assertGreater(schur["vs1"], greedy["vs1"] + 1.50)
        self.assertLessEqual(schur["mean_cost_dag"], schur["mean_cost_tree"])

    def test_oeis_candidate_dual_engine_agreement_n1_to_8(self) -> None:
        brute = enumerate_bt_dag_cost_sum_brute(8)
        gf = compute_bt_dag_cost_sum_gf(10)
        self.assertEqual(brute, [1, 4, 14, 50, 180, 660, 2443, 9132])
        self.assertEqual(gf, [1, 4, 14, 50, 180, 660, 2443, 9132, 34366, 130088])

    def test_central_binomial_window_identity_and_self_sharing_deficit(self) -> None:
        cat = [1, 1, 2, 5, 14, 42, 132, 429]
        gf = compute_bt_dag_cost_sum_gf(7)
        for n in range(1, 8):
            upper_sum = sum(cat[k] * math.comb(2 * (n - k), n - k) for k in range(1, n + 1))
            if n <= 2:
                self.assertEqual(gf[n - 1], upper_sum)
            elif n == 3:
                self.assertEqual(upper_sum - gf[n - 1], 1)

    def test_kural3_zero_chr36_across_deliverables(self) -> None:
        root = pathlib.Path(__file__).resolve().parent.parent
        for rel in [
            "konu4/schur_kdpp_dag_pruning_operator.py",
            "tests/test_schur_kdpp_dag_pruning_operator.py",
            "formal/SchurKdppDagPruningSoundness.lean",
        ]:
            text = (root / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), text, f"Forbidden chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main()
