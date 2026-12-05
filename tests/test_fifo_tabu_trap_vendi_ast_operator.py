#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Unit tests for fifo_tabu_trap_vendi_ast_operator and companion Lean 4.36.0 proofs."""

from __future__ import annotations

import pathlib
import unittest

import fifo_tabu_trap_vendi_ast_operator as mod


REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent


class TestFifoTabuTrapVendiAstOperator(unittest.TestCase):
    def test_pure_ast_zero_co_names_and_vendi_thresholds(self) -> None:
        for fn in mod.PURE_AST_OPERATORS:
            self.assertEqual(fn.__code__.co_names, (), fn.__name__)
        res = mod.evaluate_operator_vendi_diversity()
        self.assertTrue(res["all_co_names_empty"])
        self.assertGreaterEqual(float(res["VS_1_structural"]), 3.0)
        self.assertGreaterEqual(float(res["VS_2_behavioral"]), 3.0)
        self.assertTrue(res["meets_konu4_threshold_3_0"])

    def test_fifo_families_and_n8_n9_witnesses(self) -> None:
        res = mod.verify_fifo_families_and_witnesses()
        self.assertTrue(res["gcqrvg_verified"])
        self.assertEqual(res["n9_h2_gt_h0_count"], 5)
        self.assertEqual(res["biconnected_extremals_verified"], 3)
        self.assertTrue(res["g_trap_s2_to_7_verified"])
        self.assertTrue(res["g_double_r2_to_4_verified"])

    def test_dual_hub_sandpile_sign_reversal_and_kirchhoff(self) -> None:
        res = mod.verify_dual_hub_sandpile_reversal()
        self.assertTrue(res["all_kirchhoff_determinants_verified"])
        self.assertEqual(
            res["single_hub_deltas_n3_11"],
            [0, 3, 11, 32, 87, 231, 608, 1595, 4179],
        )
        self.assertEqual(
            res["dual_hub_deficits_n3_11"],
            [15, 64, 285, 1260, 5467, 23296, 97785, 405460, 1664487],
        )

    def test_formalmath_lite_three_counterexamples(self) -> None:
        res = mod.verify_formalmath_lite_counterexamples()
        self.assertEqual(res["omni_theorem_1580_formal_ncard"], 1)
        self.assertEqual(res["omni_theorem_700_formal_ncard"], 1013)
        self.assertEqual(res["omni_theorem_700_intended_ncard"], 675)
        self.assertEqual(res["omni_theorem_629_formal_ncard_infinite_junk"], 0)

    def test_zero_chr36_and_spdx_hygiene_on_new_files(self) -> None:
        rels = [
            "fifo_tabu_trap_vendi_ast_operator.py",
            "tests/test_fifo_tabu_trap_vendi_ast_operator.py",
            "formal/Fifo2TrapAndDoubleReversalSoundness.lean",
            "formal/AbelianSandpileDualHubReversalSoundness.lean",
        ]
        for rel in rels:
            path = REPO_ROOT / rel
            raw = path.read_bytes()
            self.assertEqual(raw.count(36), 0, f"chr(36) found in {rel}")
            text = raw.decode("utf-8")
            self.assertIn("SPDX-License-Identifier: MIT", text)
            if rel.endswith(".lean"):
                self.assertNotIn("sorry", text.split("-/", 1)[1])
                self.assertNotIn("decide", text.split("-/", 1)[1])


if __name__ == "__main__":
    unittest.main()
