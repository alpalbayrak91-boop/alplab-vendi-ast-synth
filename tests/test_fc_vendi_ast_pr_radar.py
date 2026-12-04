#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for FormalConjectures Vendi AST + Open-PR Collision Radar."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(ROOT / "tools"))

import fc_vendi_ast_pr_radar as radar


class TestFcVendiAstPrRadar(unittest.TestCase):
    def test_guillemet_and_unicode_identifier_parsing(self) -> None:
        src = (
            "namespace Arxiv.\u00ab0805.3777\u00bb\n"
            "@[category textbook, AMS 15]\n"
            "theorem \u03c4_two : True := by\n  sorry\n"
            "@[category API, AMS 15]\n"
            "theorem already_proved : True := by\n  trivial\n"
        )
        recs = radar.scan_lean_file("Arxiv/0805.3777/TensorRank.lean", src)
        self.assertEqual(len(recs), 1)
        self.assertEqual(recs[0].namespace, "Arxiv.\u00ab0805.3777\u00bb")
        self.assertEqual(recs[0].name, "\u03c4_two")
        self.assertFalse(recs[0].has_transitive_helper_sorry)

    def test_transitive_epsilon_sorry_trap_detected(self) -> None:
        src = (
            "namespace OeisA396843\n"
            "@[category research solved, AMS 11]\n"
            "theorem source_existence : Nonempty Nat := by sorry\n"
            "noncomputable def series_spec : Nat := Classical.epsilon (fun _ => True) + (let _ := source_existence; 0)\n"
            "@[category test, AMS 11]\n"
            "theorem a_2 : series_spec = 0 := by sorry\n"
        )
        recs = radar.scan_lean_file("OEIS/396843.lean", src)
        by_name = {r.name: r for r in recs}
        self.assertIn("a_2", by_name)
        self.assertTrue(by_name["a_2"].has_transitive_helper_sorry)

    def test_vendi_orthogonal_diversity_exceeds_gate(self) -> None:
        samples = [
            ("Wikipedia/RamanujanTau.lean", "namespace RamanujanTau\n@[category test, AMS 11]\ntheorem \u03c4_two : PowerSeries.coeff 1 0 = (0 : Nat) := by sorry\n"),
            ("Books/Equidistribution.lean", "namespace Equidistribution\n@[category research solved, AMS 11]\ntheorem equidist : Tendsto Int.fract atTop (nhds 0) := by sorry\n"),
            ("Arxiv/0805.3777/TensorRank.lean", "namespace Arxiv.\u00ab0805.3777\u00bb\n@[category textbook, AMS 15]\ntheorem isGenericRank_matrix : Holor.cprank (Matrix.det 0) Dense IsOpen := by sorry\n"),
            ("Arxiv/1609.08688/sIncreasingrTuples.lean", "namespace Arxiv.\u00ab1609.08688\u00bb\n@[category research solved, AMS 5]\ntheorem maximalLength_pow : SimpleGraph Finset maximalLength sSup := by sorry\n"),
            ("Wikipedia/LeinsterGroup.lean", "namespace LeinsterGroup\n@[category API, AMS 20]\ntheorem cyc : Subgroup IsCyclic Semiring Ideal := by sorry\n"),
        ]
        all_recs = []
        for rel, code in samples:
            all_recs.extend(radar.scan_lean_file(rel, code))
        chosen, vs1, vs2 = radar.greedy_vendi_select(all_recs, 5)
        self.assertEqual(len(chosen), 5)
        self.assertGreaterEqual(vs1, 4.9)
        self.assertGreaterEqual(vs2, 4.9)

    def test_zero_ascii36_policy(self) -> None:
        mod_path = Path(radar.__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_path)


if __name__ == "__main__":
    unittest.main()
