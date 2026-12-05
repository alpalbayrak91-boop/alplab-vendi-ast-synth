# SPDX-License-Identifier: MIT
"""Unit tests for Semantic-Axis Constrained CreativeDC + IAI AST Synthesizer & Vendi Gate (v8.1)."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth import semantic_axis_vendi_ast_v81 as v81


class TestSemanticAxisVendiAstV81(unittest.TestCase):
    def test_pure_ast_zero_global_and_ascii36_hygiene(self) -> None:
        audit = v81.verify_pure_ast_gate_v81()
        self.assertTrue(audit["pure_ast_valid"])
        self.assertEqual(audit["co_names"], ())
        self.assertEqual(audit["chr36_count"], 0)
        self.assertFalse(audit["has_forbidden_ast_nodes"])
        self.assertFalse(audit["has_dunder_names"])

        mod_path = pathlib.Path(v81.__file__)
        self.assertEqual(mod_path.read_text(encoding="utf-8").count(chr(36)), 0)
        self.assertEqual(pathlib.Path(__file__).read_text(encoding="utf-8").count(chr(36)), 0)

    def test_gate_boundaries_fail_closed_and_fuzz(self) -> None:
        gate = v81.semantic_axis_vendi_gate_bps
        # bool -> negative error code
        self.assertLess(gate(True, 10000, 10000, 0), 0)  # type: ignore[arg-type]
        self.assertLess(gate(10000, False, 10000, 0), 0)  # type: ignore[arg-type]
        self.assertLess(gate(10000, 10000, True, 0), 0)  # type: ignore[arg-type]
        self.assertLess(gate(10000, 10000, 10000, False), 0)  # type: ignore[arg-type]
        self.assertEqual(gate(True, 10000, 10000, 0), -35000)  # type: ignore[arg-type]

        # float / NaN / inf / out-of-range -> negative error code
        self.assertEqual(gate(float("nan"), 10000, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(float("inf"), 10000, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(5000.0, 10000, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(5000, -0.0, 10000, 0), -31000)  # type: ignore[arg-type]
        self.assertEqual(gate(-1, 10000, 10000, 0), -31000)
        self.assertEqual(gate(10001, 10000, 10000, 0), -31000)
        self.assertEqual(gate(5000, 10001, 10000, 0), -31000)
        self.assertEqual(gate(5000, 10000, 10000, -1), -31000)

        # fail-closed conditions -> 0
        self.assertEqual(gate(10000, 10000, 10000, 1), 0)
        self.assertEqual(gate(10000, 10000, 9999, 0), 0)
        self.assertEqual(gate(10000, 7499, 10000, 0), 0)

        # valid monotone range [5000, 10000]
        self.assertEqual(gate(0, 7500, 10000, 0), 5000)
        self.assertEqual(gate(10000, 10000, 10000, 0), 10000)
        self.assertLess(gate(2000, 8000, 10000, 0), gate(6000, 9000, 10000, 0))

        fuzz = v81.run_gate_fuzz_v81()
        self.assertEqual(fuzz["total_cases"], 25000)
        self.assertEqual(fuzz["mismatches"], 0)
        self.assertEqual(fuzz["monotonicity_violations"], 0)

    def test_five_semantic_axes_and_pairwise_coverage(self) -> None:
        self.assertEqual(
            v81.AXIS_NAMES_V81,
            (
                "algebraic_family",
                "arity_shape",
                "control_mode",
                "invariant_class",
                "rewrite_polarity",
            ),
        )
        all_specs = v81.enumerate_all_semantic_axis_specs_v81()
        self.assertEqual(len(all_specs), 243)
        full_cov = v81.compute_pairwise_axis_coverage_v81(all_specs)
        self.assertEqual(full_cov["total_pairs"], 90)
        self.assertEqual(full_cov["covered_pairs"], 90)
        self.assertEqual(full_cov["c2_bps"], 10000)

        single_cov = v81.compute_pairwise_axis_coverage_v81([all_specs[0]])
        self.assertEqual(single_cov["covered_pairs"], 10)
        self.assertEqual(single_cov["c2_bps"], 1111)

    def test_jacobi_vendi_identities(self) -> None:
        # Identical items -> K = ones(4,4) -> VS_1 = VS_2 = 1.0
        ones_k = [[1.0] * 4 for _ in range(4)]
        v_ones = v81.compute_vendi_scores_v81(ones_k)
        self.assertAlmostEqual(v_ones["vs1"], 1.0, places=9)
        self.assertAlmostEqual(v_ones["vs2"], 1.0, places=9)

        # Orthogonal items -> K = I_5 -> VS_1 = VS_2 = 5.0
        eye_k = [[1.0 if i == j else 0.0 for j in range(5)] for i in range(5)]
        v_eye = v81.compute_vendi_scores_v81(eye_k)
        self.assertAlmostEqual(v_eye["vs1"], 5.0, places=9)
        self.assertAlmostEqual(v_eye["vs2"], 5.0, places=9)
        self.assertAlmostEqual(v_eye["vs2"], v_eye["vs2_frobenius"], places=9)

    def test_diversity_collapse_benchmark_and_targets(self) -> None:
        res = v81.run_diversity_collapse_benchmark_v81(cohort_size=16, seed=20261205)
        u = res["unconstrained"]
        c = res["constrained"]
        gains = res["gains"]

        # Soundness must be 100% (10000 bps) for both cohorts
        self.assertEqual(u["soundness_bps"], 10000)
        self.assertEqual(c["soundness_bps"], 10000)
        self.assertEqual(c["failed_checks"], 0)

        # PSD and Frobenius consistency of WL-AST kernel
        self.assertGreaterEqual(c["min_eigenvalue"], -1e-9)
        self.assertAlmostEqual(c["vs2"], c["vs2_frobenius"], places=8)

        # Core benchmark targets: VS_1 >= 3.0 and substantial C_2 gain
        self.assertGreaterEqual(c["vs1"], 3.0)
        self.assertGreater(c["vs1"], u["vs1"])
        self.assertGreater(c["vs2"], u["vs2"])
        self.assertGreaterEqual(c["c2_bps"], 8500)
        self.assertGreater(gains["c2_bps_delta"], 5000)

        # Gate rejects collapsed unconstrained cohort (0) and accepts constrained cohort (>= 5000)
        self.assertEqual(u["gate_bps"], 0)
        self.assertGreaterEqual(c["gate_bps"], 5000)
        self.assertLessEqual(c["gate_bps"], 10000)


if __name__ == "__main__":
    unittest.main()
