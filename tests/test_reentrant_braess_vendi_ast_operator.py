# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 Re-Entrant Spectral Braess + CreativeDC + Vendi AST Operator."""
from __future__ import annotations

import pathlib
import unittest
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
if (REPO_ROOT / "src").is_dir() and str(REPO_ROOT / "src") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "src"))

try:
    from alplab_vendi_ast_synth.reentrant_braess_vendi_ast_operator import (
        BOOL_ERROR_BPS,
        LOCK_80_BPS,
        NON_INT_ERROR_BPS,
        OOD_ERROR_BPS,
        ast_to_dependency_tree,
        canonical_topologies,
        compute_schur_psd_vendi,
        evaluate_chord_reentrant_profile,
        reentrant_braess_vendi_gate_bps,
        run_benchmark,
        synthesize_reentrant_chord_portfolio,
    )
except ImportError:
    from reentrant_braess_vendi_ast_operator import (
        BOOL_ERROR_BPS,
        LOCK_80_BPS,
        NON_INT_ERROR_BPS,
        OOD_ERROR_BPS,
        ast_to_dependency_tree,
        canonical_topologies,
        compute_schur_psd_vendi,
        evaluate_chord_reentrant_profile,
        reentrant_braess_vendi_gate_bps,
        run_benchmark,
        synthesize_reentrant_chord_portfolio,
    )


class TestReentrantBraessVendiAstOperator(unittest.TestCase):
    def test_01_pure_ast_zero_call_co_names_invariant(self) -> None:
        self.assertEqual(reentrant_braess_vendi_gate_bps.__code__.co_names, ())

    def test_02_bool_non_int_ood_and_sub60_rejections(self) -> None:
        self.assertEqual(reentrant_braess_vendi_gate_bps(True, 80, 80, 80, 80, 80), BOOL_ERROR_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps(80, False, 80, 80, 80, 80), BOOL_ERROR_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps("80", 80, 80, 80, 80, 80), NON_INT_ERROR_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps(80.5, 80, 80, 80, 80, 80), NON_INT_ERROR_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps(-1, 80, 80, 80, 80, 80), OOD_ERROR_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps(101, 80, 80, 80, 80, 80), OOD_ERROR_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps(59, 60, 60, 60, 60, 60), -10050)

    def test_03_admissible_floor_lock80_and_ceiling(self) -> None:
        self.assertEqual(reentrant_braess_vendi_gate_bps(60, 60, 60, 60, 60, 60), 800)
        self.assertEqual(reentrant_braess_vendi_gate_bps(80, 80, 80, 80, 80, 80), LOCK_80_BPS)
        self.assertEqual(reentrant_braess_vendi_gate_bps(100, 100, 100, 100, 100, 100), 24800)

    def test_04_adjacent_supermodularity_plus_two_and_non_adjacent_zero(self) -> None:
        base = [68, 74, 81, 85, 79, 90]
        for i in range(6):
            j = (i + 1) % 6
            b00 = list(base)
            b10 = list(base); b10[i] += 1
            b01 = list(base); b01[j] += 1
            b11 = list(base); b11[i] += 1; b11[j] += 1
            hess = (
                reentrant_braess_vendi_gate_bps(*b11)
                - reentrant_braess_vendi_gate_bps(*b10)
                - reentrant_braess_vendi_gate_bps(*b01)
                + reentrant_braess_vendi_gate_bps(*b00)
            )
            self.assertEqual(hess, 2)
        for i, k in ((0, 2), (0, 3), (1, 4)):
            b00 = list(base)
            b10 = list(base); b10[i] += 1
            b01 = list(base); b01[k] += 1
            b11 = list(base); b11[i] += 1; b11[k] += 1
            hess0 = (
                reentrant_braess_vendi_gate_bps(*b11)
                - reentrant_braess_vendi_gate_bps(*b10)
                - reentrant_braess_vendi_gate_bps(*b01)
                + reentrant_braess_vendi_gate_bps(*b00)
            )
            self.assertEqual(hess0, 0)

    def test_05_s321_single_chord_reentrant_phase_reversal(self) -> None:
        n, edges = canonical_topologies()["S(3,2,1)"]
        prof = evaluate_chord_reentrant_profile(n, edges, (0, 5), grid_steps=60)
        self.assertTrue(prof.is_braess_at_unit)
        self.assertTrue(prof.is_single_edge_reentrant)
        self.assertLess(prof.q_opt, prof.q_base)
        self.assertGreater(prof.q_unit, prof.q_base)
        self.assertGreater(prof.w_crit, prof.w_opt)

    def test_06_s222_nine_braess_chords_at_unit_weight(self) -> None:
        n, edges = canonical_topologies()["S(2,2,2)"]
        adj = {(min(u, v), max(u, v)) for u, v, _ in edges}
        chords = [(u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in adj]
        b_cnt = sum(1 for c in chords if evaluate_chord_reentrant_profile(n, edges, c).is_braess_at_unit)
        self.assertEqual(b_cnt, 9)

    def test_07_schur_psd_gram_matrix_and_vendi_bounds(self) -> None:
        n, edges = canonical_topologies()["Forked-AST-16"]
        sample_chords = [(0, 5), (0, 10), (2, 8), (4, 14), (7, 15)]
        vs1, qvs2, min_eig, gram = compute_schur_psd_vendi(n, edges, sample_chords)
        self.assertGreaterEqual(min_eig, -1e-11)
        self.assertGreaterEqual(vs1, 1.0)
        self.assertLessEqual(vs1, float(len(sample_chords)) + 1e-9)
        self.assertGreaterEqual(vs1, qvs2 - 1e-9)
        self.assertEqual(len(gram), 5)

    def test_08_canonical_benchmark_lock80_and_vendi_targets(self) -> None:
        bench = run_benchmark()
        self.assertEqual(set(bench.keys()), {"S(2,2,2)", "S(3,2,1)", "Forked-AST-16"})
        for name, row in bench.items():
            self.assertGreaterEqual(row["vs1"], 3.20, name)
            self.assertGreaterEqual(row["qvs2"], 2.80, name)
            self.assertLess(row["q_reentrant"], row["q_base"], name)
            self.assertTrue(row["lock_80_certified"], name)
            self.assertGreaterEqual(row["gate_bps"], LOCK_80_BPS, name)
            self.assertEqual(len(row["receipt_sha256"]), 64)

    def test_09_ast_to_dependency_tree_deterministic_and_zero_chr36(self) -> None:
        sample_src = "def f(x, y):\n    z = x + y\n    return z * 2\n"
        n, edges = ast_to_dependency_tree(sample_src, max_nodes=10)
        self.assertGreaterEqual(n, 5)
        self.assertEqual(len(edges), n - 1)
        res1 = synthesize_reentrant_chord_portfolio("AST-Sample", n, edges, portfolio_size=3, min_vs1=1.8)
        res2 = synthesize_reentrant_chord_portfolio("AST-Sample", n, edges, portfolio_size=3, min_vs1=1.8)
        self.assertEqual(res1.receipt_sha256, res2.receipt_sha256)


if __name__ == "__main__":
    unittest.main()
