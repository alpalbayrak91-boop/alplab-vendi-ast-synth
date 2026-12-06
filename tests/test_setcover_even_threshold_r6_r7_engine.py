# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and structural tests for `setcover_even_threshold_r6_r7_engine`."""

from __future__ import annotations

import ast
from math import comb
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import setcover_even_threshold_r6_r7_engine as eng


class TestSetCoverEvenThresholdR6R7Engine(unittest.TestCase):
    def test_01_four_engine_r6_and_r7_cross_verification(self) -> None:
        receipt = eng.run_full_r6_r7_audit()
        self.assertEqual(receipt["status"], "PASS")
        self.assertEqual(tuple(receipt["r6_h6_to_h19"]), eng.EXPECTED_R6_H6_TO_H19)
        self.assertEqual(tuple(receipt["r7_h7_to_h20"]), eng.EXPECTED_R7_H7_TO_H20)
        self.assertNotIn("a1_primal_sybil_alpha", receipt["vendi_vs2_selection"]["selected_ids"])
        self.assertNotIn("a2_primal_sybil_gamma", receipt["vendi_vs2_selection"]["selected_ids"])
        self.assertGreater(
            receipt["vendi_vs2_selection"]["vendi_vs2_float"],
            receipt["vendi_vs2_selection"]["naive_vs2_float"],
        )

    def test_02_lsb_trifurcation_and_a004310_separation(self) -> None:
        trif = eng.verify_lsb_trifurcation_law()
        self.assertEqual(trif["R2"]["trifurcation_triple"], [28, 29, 30])
        self.assertEqual(trif["R4"]["trifurcation_triple"], [1092, 1093, 1094])
        self.assertEqual(trif["R6"]["trifurcation_triple"], [66, 67, 68])
        self.assertEqual(trif["R10"]["trifurcation_triple"], [120, 121, 122])
        self.assertEqual(comb(16, 4), 1820)
        self.assertEqual(eng.rank_r6_mod16_pascal_closed_form(14), 1822)

    def test_03_bfile_formatting_and_hygiene(self) -> None:
        b6 = eng.format_r6_bfile(6, 100)
        b7 = eng.format_r7_bfile(7, 100)
        self.assertEqual(b6.encode("utf-8").count(36), 0)
        self.assertEqual(b7.encode("utf-8").count(36), 0)
        lines6 = [ln for ln in b6.splitlines() if ln and not ln.startswith("#")]
        lines7 = [ln for ln in b7.splitlines() if ln and not ln.startswith("#")]
        self.assertEqual(len(lines6), 95)
        self.assertEqual(len(lines7), 94)
        self.assertEqual(lines6[0], "6 1")
        self.assertEqual(lines7[0], "7 1")

    def test_04_lean_certificate_hygiene_and_zero_decide(self) -> None:
        lean_file = REPO_ROOT / "formal" / "SetCoverEvenThresholdBlockAdditivityAndR6R7.lean"
        if lean_file.is_file():
            audit = eng.audit_r6_r7_lean_certificate(REPO_ROOT, run_compiler=False)
            self.assertTrue(audit["spdx_mit"])
            self.assertEqual(audit["chr36_count"], 0)
            self.assertEqual(audit["decide_tactic_count"], 0)
            self.assertEqual(audit["sorry_token_count"], 0)
            self.assertEqual(audit["set_option_count"], 0)
            self.assertEqual(audit["public_theorem_count"], 18)

    def test_05_zero_chr36_and_zero_assert_in_production_module(self) -> None:
        mod_path = Path(eng.__file__).resolve()
        raw = mod_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        tree = ast.parse(raw.decode("utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)


if __name__ == "__main__":
    unittest.main()
