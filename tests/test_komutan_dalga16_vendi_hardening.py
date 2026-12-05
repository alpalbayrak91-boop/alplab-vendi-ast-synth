# SPDX-License-Identifier: MIT
"""Regression tests for KOMUTAN-DALGA-20261205-16-fsporkulubu9 Vendi AST Splicer hardening.

Covers four edge-case & spec-gaming vulnerabilities in vendi_ast_splicer and
renyi_vendi_alpha_ast_splicer:
  1. BULGU-1 (Sybil cloning): identical vectors must yield rank-1 Gram (VS=1.0), not I_n (VS=n).
  2. BULGU-2 (Silent NaN/Inf): NaN/Inf matrices and vectors must raise ValueError.
  3. BULGU-3 (Empty/singleton/zero-trace): clean ValueError or valid singleton [[1.0]].
  4. BULGU-4 (bool-int leak & alpha_den<=0): reject bool/non-positive denominators.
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
