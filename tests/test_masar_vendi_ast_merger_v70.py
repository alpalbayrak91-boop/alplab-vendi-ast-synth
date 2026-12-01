# SPDX-License-Identifier: MIT
"""Unit tests for MASAR-Vendi Margin-Aware Spectral AST-Operator Merger (v70)."""

from __future__ import annotations

import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.masar_vendi_ast_merger_v70 import (
    adaptive_alpha_bps,
    build_gram_matrix,
    extract_ast_signature,
    jacobi_eigen_symmetric,
    margin_bps_from_scores,
    masar_vendi_pure_ast_gate,
    run_masar_vendi_benchmark,
    vendi_scores_from_probs,
)


class TestMasarVendiAstMergerV70(unittest.TestCase):
    def test_margin_and_alpha_monotonicity(self) -> None:
        self.assertEqual(margin_bps_from_scores([0.9, 0.1]), 8000)
        self.assertEqual(margin_bps_from_scores([0.5, 0.5]), 0)
        self.assertEqual(adaptive_alpha_bps(0), 2000)
        self.assertEqual(adaptive_alpha_bps(10000), 10000)
        prev = adaptive_alpha_bps(0)
        for m in range(0, 10001, 250):
            cur = adaptive_alpha_bps(m)
            self.assertGreaterEqual(cur, prev)
            self.assertGreaterEqual(cur, 2000)
            self.assertLessEqual(cur, 10000)
            prev = cur

    def test_vendi_invariants(self) -> None:
        vs1_c, vs2_c = vendi_scores_from_probs([1.0, 0.0, 0.0, 0.0])
        self.assertAlmostEqual(vs1_c, 1.0, places=9)
        self.assertAlmostEqual(vs2_c, 1.0, places=9)
        vs1_o, vs2_o = vendi_scores_from_probs([0.25, 0.25, 0.25, 0.25])
        self.assertAlmostEqual(vs1_o, 4.0, places=9)
        self.assertAlmostEqual(vs2_o, 4.0, places=9)

    def test_jacobi_reconstruction_exact(self) -> None:
        sigs = [
            extract_ast_signature("def f(x): return x + 1"),
            extract_ast_signature("def g(xs): return [x * 2 for x in xs]"),
            extract_ast_signature("def h(a, b): return a if a > b else b"),
        ]
        gram = build_gram_matrix(sigs)
        vals, vecs = jacobi_eigen_symmetric(gram)
        self.assertAlmostEqual(sum(vals), 3.0, places=9)
        for i in range(3):
            for j in range(3):
                rec = sum(vecs[i][k] * vals[k] * vecs[j][k] for k in range(3))
                self.assertAlmostEqual(rec, gram[i][j], places=9)

    def test_pure_ast_gate_invariants(self) -> None:
        self.assertEqual(masar_vendi_pure_ast_gate.__code__.co_names, ())
        self.assertEqual(masar_vendi_pure_ast_gate(True, 80, 80, 80, 80), -38000)
        self.assertEqual(masar_vendi_pure_ast_gate(101, 80, 80, 80, 80), -34000)
        self.assertEqual(masar_vendi_pure_ast_gate(-1, 80, 80, 80, 80), -34000)
        self.assertEqual(masar_vendi_pure_ast_gate(59, 80, 80, 80, 80), -30000)
        self.assertEqual(masar_vendi_pure_ast_gate(60, 60, 60, 60, 60), 7000)
        self.assertEqual(masar_vendi_pure_ast_gate(100, 100, 100, 100, 100), 91000)
        self.assertEqual(
            masar_vendi_pure_ast_gate(71, 83, 64, 92, 77),
            masar_vendi_pure_ast_gate(83, 64, 92, 77, 71),
        )
        a, b, c, d, e = 72, 81, 68, 90, 75
        adj_h = (
            masar_vendi_pure_ast_gate(a + 1, b + 1, c, d, e)
            - masar_vendi_pure_ast_gate(a + 1, b, c, d, e)
            - masar_vendi_pure_ast_gate(a, b + 1, c, d, e)
            + masar_vendi_pure_ast_gate(a, b, c, d, e)
        )
        nonadj_h = (
            masar_vendi_pure_ast_gate(a + 1, b, c + 1, d, e)
            - masar_vendi_pure_ast_gate(a + 1, b, c, d, e)
            - masar_vendi_pure_ast_gate(a, b, c + 1, d, e)
            + masar_vendi_pure_ast_gate(a, b, c, d, e)
        )
        self.assertEqual(adj_h, 2)
        self.assertEqual(nonadj_h, 0)

    def test_benchmark_runs_and_beats_baselines(self) -> None:
        rep = run_masar_vendi_benchmark()
        regimes = rep["regimes"]
        self.assertGreaterEqual(regimes["masar_adaptive"]["merged_vs1"], 2.50)
        self.assertGreater(regimes["masar_adaptive"]["merged_vs1"], regimes["unflattened"]["merged_vs1"])
        self.assertGreater(
            regimes["masar_adaptive"]["specialist_retention"],
            regimes["uniform_flat"]["specialist_retention"],
        )
        self.assertLess(rep["max_jacobi_recon_error"], 1e-10)
        self.assertEqual(rep["pure_ast_gate_co_names"], [])
        self.assertGreaterEqual(rep["pure_ast_gate_bps"], 7000)

    def test_zero_chr36_hygiene(self) -> None:
        mod_path = SRC_DIR / "alplab_vendi_ast_synth" / "masar_vendi_ast_merger_v70.py"
        lean_path = REPO_ROOT / "formal" / "MasarVendiAstMergerV70Soundness.lean"
        for p in (mod_path, lean_path, pathlib.Path(__file__)):
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) found in {p}")


if __name__ == "__main__":
    unittest.main()
