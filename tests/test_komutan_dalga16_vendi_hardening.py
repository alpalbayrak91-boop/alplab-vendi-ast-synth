# SPDX-License-Identifier: MIT
"""Regression tests for KOMUTAN-DALGA-20261205-16-fsporkulubu9 Vendi AST Splicer hardening.

Covers seven edge-case & spec-gaming vulnerabilities in vendi_ast_splicer and
renyi_vendi_alpha_ast_splicer:
  1. BULGU-1 (Full Sybil cloning): identical vectors must yield rank-1 Gram (VS=1.0), not I_n (VS=n).
  2. BULGU-2 (Silent NaN/Inf): NaN/Inf matrices and vectors must raise ValueError.
  3. BULGU-3 (Empty/singleton/zero-trace): clean ValueError or valid singleton [[1.0]].
  4. BULGU-4 (bool-int leak & alpha_den<=0): reject bool/non-positive denominators.
  5. BULGU-5 (Partial Sybil cloning): k clones + 1 distinct vector must keep VS_q <= distinct count (2.0).
  6. BULGU-6 (Indefinite kernel matrix): negative eigenvalues must raise ValueError instead of silent clip.
  7. BULGU-7 (Asymmetric kernel matrix): non-symmetric matrices must raise ValueError.
"""
from __future__ import annotations

import ast
import math
import unittest

from alplab_vendi_ast_synth.renyi_vendi_alpha_ast_splicer import _fold_const_binop
from alplab_vendi_ast_synth.vendi_ast_splicer import (
    compute_vendi_metrics,
    jacobi_eigen_decomp,
    orthocore_projective_schur_gram,
    splice_incumbent_with_ingredient,
)


class TestVendiAstSplicerHardening(unittest.TestCase):
    def test_bulgu1_sybil_clones_yield_vendi_one(self) -> None:
        k_mat, max_off = orthocore_projective_schur_gram([[1.0, 2.0], [1.0, 2.0], [1.0, 2.0]])
        self.assertEqual(max_off, 1.0)
        self.assertEqual(k_mat, [[1.0, 1.0, 1.0], [1.0, 1.0, 1.0], [1.0, 1.0, 1.0]])
        metrics = compute_vendi_metrics(k_mat)
        self.assertAlmostEqual(metrics["vs05"], 1.0, places=4)
        self.assertAlmostEqual(metrics["vs10"], 1.0, places=4)
        self.assertAlmostEqual(metrics["vs20"], 1.0, places=4)
        self.assertEqual(metrics["trace_err_ubps"], 0)

    def test_bulgu2_nan_and_inf_rejected(self) -> None:
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[1.0, float("nan")], [float("nan"), 1.0]])
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[float("nan"), 0.0], [0.0, 1.0]])
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[1.0, float("inf")], [float("inf"), 1.0]])
        with self.assertRaises(ValueError):
            jacobi_eigen_decomp([[1.0, float("nan")], [float("nan"), 1.0]])
        with self.assertRaises(ValueError):
            orthocore_projective_schur_gram([[1.0, float("nan")], [2.0, 3.0]])

    def test_bulgu3_empty_singleton_zero_trace(self) -> None:
        with self.assertRaises(ValueError):
            orthocore_projective_schur_gram([])
        k_single, off_single = orthocore_projective_schur_gram([[1.0, 2.0]])
        self.assertEqual(k_single, [[1.0]])
        self.assertEqual(off_single, 0.0)
        m_single = compute_vendi_metrics(k_single)
        self.assertAlmostEqual(m_single["vs10"], 1.0, places=4)
        with self.assertRaises(ValueError):
            compute_vendi_metrics([])
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[0.0, 0.0], [0.0, 0.0]])

    def test_bulgu4_bool_int_leak_and_invalid_alpha_den(self) -> None:
        self.assertIsNone(_fold_const_binop(True, False, ast.BitOr()))
        self.assertIsNone(_fold_const_binop(True, 1, ast.Add()))
        self.assertEqual(_fold_const_binop(3, 4, ast.Add()), 7)
        inc = "def h(x):\n    return x\n"
        with self.assertRaises(ValueError):
            splice_incumbent_with_ingredient(inc, "x + 1", True, False)
        with self.assertRaises(ValueError):
            splice_incumbent_with_ingredient(inc, "x + 1", 1, 0)
        with self.assertRaises(ValueError):
            splice_incumbent_with_ingredient(inc, "x + 1", -1, 2)
        out = splice_incumbent_with_ingredient(inc, "x + 1", 1, 2)
        self.assertIn("def h(x):", out)

    def test_bulgu5_partial_sybil_clones_bounded_by_distinct_count(self) -> None:
        k3, off3 = orthocore_projective_schur_gram(
            [[1.0, 0.0], [1.0, 0.0], [1.0, 0.0], [2.0, 0.0]]
        )
        self.assertAlmostEqual(off3, 1.0, places=6)
        m3 = compute_vendi_metrics(k3)
        self.assertLessEqual(m3["vs05"], 2.0)
        self.assertLessEqual(m3["vs10"], 2.0)
        self.assertLessEqual(m3["vs20"], 2.0)
        self.assertEqual(m3["trace_err_ubps"], 0)
        k10, _ = orthocore_projective_schur_gram([[1.0, 0.0]] * 10 + [[2.0, 0.0]])
        m10 = compute_vendi_metrics(k10)
        self.assertLessEqual(m10["vs05"], 2.0)
        self.assertLessEqual(m10["vs10"], m3["vs10"])

    def test_bulgu6_indefinite_matrix_rejected(self) -> None:
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[1.0, 2.0], [2.0, 1.0]])
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[-1.0, 0.0], [0.0, 3.0]])

    def test_bulgu7_asymmetric_matrix_rejected(self) -> None:
        with self.assertRaises(ValueError):
            compute_vendi_metrics([[1.0, 0.99], [0.0, 1.0]])
        with self.assertRaises(ValueError):
            jacobi_eigen_decomp([[1.0, 0.5], [-0.5, 1.0]])

    def test_non_sybil_diverse_vectors_preserve_high_vendi(self) -> None:
        vecs = [
            [1.0, 0.0, 0.0, 0.0],
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]
        k_mat, _ = orthocore_projective_schur_gram(vecs)
        metrics = compute_vendi_metrics(k_mat)
        self.assertGreaterEqual(metrics["vs10"], 3.0)
        self.assertTrue(math.isfinite(metrics["vs20"]))


if __name__ == "__main__":
    unittest.main()
