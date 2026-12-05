# SPDX-License-Identifier: MIT
"""Unit tests for Hensel-Klein4 + Nilpotent-Stem Bitvector AST Canonicalizer & Vendi Gate (v8.0)."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth import hensel_klein4_bitvec_vendi_ast_v80 as v80


class TestHenselKlein4BitvecVendiAstV80(unittest.TestCase):
    def test_pure_ast_zero_global_and_ascii36_hygiene(self) -> None:
        audit = v80.verify_pure_ast_gate_v80()
        self.assertTrue(audit["pure_ast_valid"])
        self.assertEqual(audit["co_names"], ())
        self.assertEqual(audit["chr36_count"], 0)
        self.assertFalse(audit["has_forbidden_ast_nodes"])
        self.assertFalse(audit["has_dunder_names"])

        mod_path = pathlib.Path(v80.__file__)
        self.assertEqual(mod_path.read_text(encoding="utf-8").count(chr(36)), 0)

    def test_gate_boundary_and_50k_adversarial_fuzz(self) -> None:
        gate = v80.hensel_klein4_vendi_gate_bps
        self.assertEqual(gate(True, 10000, 10000, 10000, 0), -35000)  # type: ignore[arg-type]
        self.assertEqual(gate(10000, False, 10000, 10000, 0), -35000)  # type: ignore[arg-type]
        self.assertEqual(gate(float("nan"), 10000, 10000, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(10000.0, 10000, 10000, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(10000, -0.0, 10000, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(10000, 10000, 10001, 10000, 0), -31000)
        self.assertEqual(gate(10000, -1, 10000, 10000, 0), -31000)
        self.assertEqual(gate(9999, 10000, 10000, 10000, 0), 0)
        self.assertEqual(gate(10000, 10000, 10000, 9999, 0), 0)
        self.assertEqual(gate(10000, 10000, 10000, 10000, 1), 0)
        self.assertEqual(gate(10000, 0, 0, 10000, 0), 5000)
        self.assertEqual(gate(10000, 10000, 10000, 10000, 0), 10000)

        fuzz = v80.run_50k_gate_fuzz_v80()
        self.assertEqual(fuzz["total_cases"], 50000)
        self.assertEqual(fuzz["mismatches"], 0)
        self.assertEqual(fuzz["monotonicity_violations"], 0)

    def test_exact_hensel_involutive_sequences_and_pr8953_gap(self) -> None:
        seq = v80.compute_hensel_involutive_sequences_v80(max_m=12)
        self.assertEqual(seq["exact_mismatches"], 0)
        self.assertEqual(
            seq["s_mult_terms"],
            (2, 7, 23, 79, 287, 831, 2175, 5375, 12799, 29695, 67583, 151551),
        )
        self.assertEqual(
            seq["u_odd_inv_terms"],
            (1, 4, 16, 64, 256, 768, 2048, 5120, 12288, 28672, 65536, 147456),
        )
        for m in range(3, 9):
            pr_order, sharp_order, ratio = seq["pr8953_cycle_order_gap_8x"][m]  # type: ignore[index]
            self.assertEqual(ratio, 8)
            self.assertEqual(pr_order, 8 * sharp_order)

    def test_nilpotent_stem_barrier_and_sybil_canonicalization_idempotence(self) -> None:
        # Sound reduction above stem E >= m: 13 == 5 (mod lambda(32)=8)
        c1 = v80.canonicalize_expr_hensel_klein4_v80("pow(x + 5, 13, 32)")
        self.assertEqual(c1, "pow(x + 5, 5, 32)")
        self.assertEqual(v80.canonicalize_expr_hensel_klein4_v80(c1), c1)

        # Below-stem trap pow(pow(x, 3, 8), 3, 8): must stay pow(x, 3, 8), NEVER x & 7!
        trap_guarded = v80.canonicalize_expr_hensel_klein4_v80("pow(pow(x, 3, 8), 3, 8)")
        trap_unsound = v80.canonicalize_expr_hensel_klein4_v80(
            "pow(pow(x, 3, 8), 3, 8)", unsound_naive_euler=True
        )
        self.assertEqual(trap_guarded, "pow(x, 3, 8)")
        self.assertEqual(trap_unsound, "x & 7")

    def test_32_candidate_10k_benchmark_and_vendi_kdpp_cohort(self) -> None:
        res = v80.run_hensel_klein4_vendi_benchmark_v80(k=6)
        self.assertEqual(res["pool_size"], 32)
        self.assertEqual(res["input_count"], 10000)
        self.assertEqual(res["total_pointwise_checks"], 320000)

        sem = res["semantic_errors"]
        self.assertEqual(sem["baseline_neutral"], 0)
        self.assertEqual(sem["guarded_hensel_klein4"], 0)
        self.assertEqual(sem["unsound_naive_euler"], 3750)

        syb = res["sybil_collapse"]
        self.assertEqual(syb["valid_sybil_total"], 23)
        self.assertEqual(syb["baseline_collapsed"], 8)
        self.assertEqual(syb["guarded_collapsed"], 23)
        self.assertTrue(syb["trap_c31_isolated"])

        classes = res["distinct_syntactic_classes"]
        self.assertEqual(classes["raw"], 32)
        self.assertEqual(classes["baseline_neutral"], 24)
        self.assertEqual(classes["guarded_hensel_klein4"], 9)

        base_c = res["baseline_cohort_k6"]
        guard_c = res["guarded_cohort_k6"]
        self.assertEqual(base_c["unique_family_count"], 5)
        self.assertEqual(guard_c["unique_family_count"], 6)
        self.assertGreaterEqual(guard_c["ast_vs1"], 3.0)
        self.assertGreaterEqual(guard_c["ast_vs2"], 2.5)
        self.assertAlmostEqual(guard_c["behavioral_vs1"], 6.0, places=9)
        self.assertAlmostEqual(guard_c["behavioral_vs2"], 6.0, places=9)

        gates = res["gate_scores_bps"]
        self.assertEqual(gates["guarded_v80"], 10000)
        self.assertEqual(gates["unsound_naive_euler"], 0)
        self.assertGreater(gates["guarded_v80"], gates["baseline_neutral"])


if __name__ == "__main__":
    unittest.main()
