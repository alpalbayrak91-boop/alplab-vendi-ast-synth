# SPDX-License-Identifier: MIT
"""Tests for KONU-4 v7.7 Semantic FaithCheck AST Guard & Dual-Algorithm Weak-Delta Solver."""
from __future__ import annotations

from pathlib import Path
import unittest

from alplab_vendi_ast_synth.faithcheck_semantic_weak_delta_v77 import (
    WEAK_DELTA_VERIFIED_SLICES,
    compute_weak_delta_dual_verified,
    evaluate_faithcheck_benchmark,
    konu4_faithcheck_semantic_guard_bps,
    verify_pure_ast_gate,
)


class TestFaithCheckSemanticWeakDeltaV77(unittest.TestCase):
    def test_pure_ast_gate_and_hostile_probes(self) -> None:
        res = verify_pure_ast_gate()
        self.assertEqual(res["co_names"], ())
        self.assertEqual(res["banned_ast_nodes"], 0)
        self.assertEqual(res["dunder_names"], 0)
        self.assertEqual(res["evil_dunder_calls"], 0)
        self.assertEqual(res["hostile_probes"], "65/65")
        self.assertTrue(res["all_rejected"])
        self.assertEqual(konu4_faithcheck_semantic_guard_bps(60, 60, 60, 60, 60), 4500)
        self.assertEqual(konu4_faithcheck_semantic_guard_bps(59, 100, 100, 100, 100), -26000)

    def test_semantic_faithcheck_beats_syntactic_baseline_and_vendi_ge_3(self) -> None:
        bench = evaluate_faithcheck_benchmark()
        self.assertEqual(bench["syntactic_baseline_tp"], 0)
        self.assertEqual(bench["syntactic_baseline_f1"], 0.0)
        self.assertEqual(bench["semantic_v77_tp"], 5)
        self.assertEqual(bench["semantic_v77_fp"], 0)
        self.assertEqual(bench["semantic_v77_f1"], 1.0)
        self.assertGreaterEqual(bench["channel_vendi_vs2"], 5.0)

    def test_weak_delta_dual_algorithms_and_trt_e9d0106c(self) -> None:
        wd = compute_weak_delta_dual_verified(4)
        self.assertTrue(wd["method_a_vs_method_b_match"])
        self.assertEqual(wd["k3"]["weak_max_0_to_4"], [1, 2, 3, 5, 7])
        self.assertEqual(wd["k3"]["strong_tot_0_to_4"], [2, 4, 14, 116, 3628])
        self.assertEqual(wd["k3"]["full_weak_total"], [2, 4, 14, 112, 2576, 184076, 43146524])
        self.assertEqual(wd["k4"]["weak_max_0_to_4"], [1, 2, 4, 7, 11])
        self.assertEqual(wd["k4"]["strong_tot_0_to_4"], [2, 4, 16, 240, 38592])
        self.assertEqual(wd["k4"]["full_weak_total"], [2, 4, 16, 240, 32512, 97589018])
        self.assertEqual(len(WEAK_DELTA_VERIFIED_SLICES[3]), 7)
        self.assertEqual(len(WEAK_DELTA_VERIFIED_SLICES[4]), 6)

    def test_zero_dollar_symbol_kural3(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        targets = [
            repo_root / "src" / "alplab_vendi_ast_synth" / "faithcheck_semantic_weak_delta_v77.py",
            repo_root / "formal" / "Konu4FaithCheckSemanticAndWeakDeltaSoundness.lean",
            Path(__file__).resolve(),
        ]
        for p in targets:
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
