# SPDX-License-Identifier: MIT
"""Comprehensive unittest & red-team adversarial suite for hardened_canonical_vendi_ast.

Closes all 6 counterexamples in DEADEND-K4-NAIVE-VENDI-AST-ALPHA-DEADCODE-JACOBI-SPECGAMING-20261202
plus 6 additional red-team spec-gaming attacks (S7-S12) and verifies BLG-8EDEF30A centered-residual VS_2.
"""

from __future__ import annotations

import math
import pathlib
import unittest

from alplab_vendi_ast_synth import hardened_canonical_vendi_ast as mod


class TestHardenedCanonicalVendiAst(unittest.TestCase):
    """14-case adversarial, numerical, and structural verification suite."""

    def test_s1_alpha_renaming_collapse(self) -> None:
        sources = ["a+b", "u+v", "p+q"]
        self.assertEqual([mod.canonicalize_source(s) for s in sources], ["v0 + v1"] * 3)
        vs1, vs2, sim = mod.vendi_scores_for_sources(sources)
        for row in sim:
            for val in row:
                self.assertAlmostEqual(val, 1.0, places=9)
        self.assertAlmostEqual(vs1, 1.0, places=9)
        self.assertAlmostEqual(vs2, 1.0, places=9)

    def test_s1_preserved_builtins_during_alpha_renaming(self) -> None:
        self.assertEqual(
            mod.canonicalize_source("max(abs(alpha), min(beta, len(gamma)))"),
            "max(abs(v0), min(v1, len(v2)))",
        )

    def test_s2_deadcode_algebraic_identity_collapse(self) -> None:
        sources = ["x+y", "x+y+0", "(x+y)*1"]
        self.assertEqual([mod.canonicalize_source(s) for s in sources], ["v0 + v1"] * 3)
        vs1, vs2, _ = mod.vendi_scores_for_sources(sources)
        self.assertAlmostEqual(vs1, 1.0, places=9)
        self.assertAlmostEqual(vs2, 1.0, places=9)

    def test_s3a_reject_non_psd_matrix(self) -> None:
        with self.assertRaises(ValueError):
            mod.vendi_score_vs1([[1.0, 2.0], [2.0, 1.0]])
        with self.assertRaises(ValueError):
            mod.vendi_score_vs2([[1.0, 2.0], [2.0, 1.0]])

    def test_s3b_reject_nan_and_inf_matrix(self) -> None:
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix([[float("nan"), 0.0], [0.0, 1.0]])
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix([[1.0, float("inf")], [float("inf"), 1.0]])

    def test_s3c_reject_bool_matrix(self) -> None:
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix([[True, False], [False, True]])  # type: ignore[list-item]

    def test_s4_200x200_dense_equicorrelation_accuracy(self) -> None:
        n = 200
        rho = 0.8
        k_mat = [[1.0 if i == j else rho for j in range(n)] for i in range(n)]
        lam1 = (1.0 + (n - 1) * rho) / n
        lam_rest = (1.0 - rho) / n
        expected_vs1 = math.exp(-lam1 * math.log(lam1) - (n - 1) * lam_rest * math.log(lam_rest))
        expected_vs2 = (n * n) / (n + n * (n - 1) * rho * rho)

        got_vs1 = mod.vendi_score_vs1(k_mat)
        got_vs2 = mod.vendi_score_vs2(k_mat)
        self.assertAlmostEqual(got_vs1, expected_vs1, places=9)
        self.assertAlmostEqual(got_vs2, expected_vs2, places=9)

    def test_s5_junk_crash_cannot_beat_good_2(self) -> None:
        cands = [
            mod.CandidateProgram("good_1", "x + y", quality=0.95, valid=True),
            mod.CandidateProgram("good_2", "x + y + 1", quality=0.90, valid=True),
            mod.CandidateProgram("junk_crash", "a * b / (c - d) if e else f ** g", quality=0.01, valid=True),
            mod.CandidateProgram("invalid_high", "a ** b + c * d", quality=0.99, valid=False),
        ]
        res = mod.greedy_vendi_creative_select_hardened(
            cands, k=2, diversity_weight=1.5, min_quality_floor=0.5
        )
        self.assertEqual(set(res.selected_ids), {"good_1", "good_2"})
        self.assertIn("junk_crash", res.rejected_ids)
        self.assertIn("invalid_high", res.rejected_ids)

    def test_s7_double_negation_and_self_cancellation(self) -> None:
        sources = ["x", "--x", "x + (y - y)", "+(+x)"]
        self.assertEqual([mod.canonicalize_source(s) for s in sources], ["v0"] * 4)
        vs1, vs2, _ = mod.vendi_scores_for_sources(sources)
        self.assertAlmostEqual(vs1, 1.0, places=9)
        self.assertAlmostEqual(vs2, 1.0, places=9)

    def test_s8_bool_int_identity_mixing(self) -> None:
        sources = ["x + 0", "x + False", "x * True", "x * 1"]
        self.assertEqual([mod.canonicalize_source(s) for s in sources], ["v0"] * 4)
        vs1, vs2, _ = mod.vendi_scores_for_sources(sources)
        self.assertAlmostEqual(vs1, 1.0, places=9)
        self.assertAlmostEqual(vs2, 1.0, places=9)

    def test_s9_conditional_dead_branch_injection(self) -> None:
        sources = [
            "x",
            "x if True else (a * b + c)",
            "(u ** v - w) if False else x",
            "x if (1 == 1) else (p / q - r)",
        ]
        self.assertEqual([mod.canonicalize_source(s) for s in sources], ["v0"] * 4)
        vs1, vs2, _ = mod.vendi_scores_for_sources(sources)
        self.assertAlmostEqual(vs1, 1.0, places=9)
        self.assertAlmostEqual(vs2, 1.0, places=9)

    def test_s10_borderline_non_psd_unit_interval_entries(self) -> None:
        rho = (1.0 + 1e-4) / math.sqrt(2.0)
        k_border = [
            [1.0, rho, rho],
            [rho, 1.0, 0.0],
            [rho, 0.0, 1.0],
        ]
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix(k_border)

    def test_s11_asymmetric_and_non_unit_diagonal_matrices(self) -> None:
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix([[1.0, 0.9], [0.1, 1.0]])
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix([[2.0, 0.0], [0.0, 2.0]])
        with self.assertRaises(ValueError):
            mod.validate_correlation_matrix([[0.5, 0.0], [0.0, 0.5]])

    def test_s12_extreme_diversity_weight_low_quality_poisoning(self) -> None:
        cands = [
            mod.CandidateProgram("elite_1", "x + y", quality=0.98, valid=True),
            mod.CandidateProgram("elite_2", "x * y + 2", quality=0.94, valid=True),
            mod.CandidateProgram("elite_3", "x - y", quality=0.91, valid=True),
            mod.CandidateProgram(
                "poison_lowq",
                "(a + b) if False else (c * d / e ** f - g)",
                quality=1e-6,
                valid=True,
            ),
        ]
        res = mod.greedy_vendi_creative_select_hardened(
            cands, k=2, diversity_weight=100.0, min_quality_floor=0.5
        )
        self.assertNotIn("poison_lowq", res.selected_ids)
        self.assertIn("poison_lowq", res.rejected_ids)
        self.assertTrue(all(cid.startswith("elite_") for cid in res.selected_ids))

    def test_centered_residual_vs2_six_distinct_candidates_above_3(self) -> None:
        pool = [
            "a + b",
            "a * b - c",
            "max(a, b) if a > 0 else abs(c)",
            "(a ** 2 + b ** 2) / (1 + c)",
            "len(a) + min(b, c) * 3",
            "(a == b) or (c != 0 and a < c)",
        ]
        vs2, k_mat = mod.centered_residual_vendi_vs2(pool)
        self.assertEqual(len(k_mat), 6)
        self.assertGreaterEqual(vs2, 3.0)

    def test_kural3_zero_chr36_hygiene(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        targets = [
            repo_root / "src" / "alplab_vendi_ast_synth" / "hardened_canonical_vendi_ast.py",
            repo_root / "formal" / "HardenedCanonicalVendiSoundness.lean",
            pathlib.Path(__file__).resolve(),
        ]
        for path in targets:
            self.assertEqual(path.read_text(encoding="utf-8").count(chr(36)), 0, str(path))


if __name__ == "__main__":
    unittest.main()
