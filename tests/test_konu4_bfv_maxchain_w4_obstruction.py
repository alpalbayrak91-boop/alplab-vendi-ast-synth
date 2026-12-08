#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 Multi-Commodity Maximal-Chain Obstruction Theory at n = 180."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT_DIR / "tools"))

import konu4_bfv_maxchain_w4_obstruction as w4obs


class TestKonu4BfvMaxchainW4Obstruction(unittest.TestCase):
    def test_w3_constructive_simplex_domination_all_54450(self) -> None:
        res = w4obs.verify_w3_simplex_domination()
        self.assertEqual(res["w3_triples_verified"], 54450)
        self.assertEqual(res["w3_exceptions"], 0)

    def test_w4_unique_exception_orbit_all_2202200(self) -> None:
        res = w4obs.verify_w4_unique_exception_orbit()
        self.assertEqual(res["w4_canonical_checked"], 314600)
        self.assertEqual(res["w4_total_triples"], 2202200)
        self.assertEqual(
            res["w4_unique_canonical_exception"],
            ((2, 1, 1, 0), (4, 2, 2, 1), (5, 2, 2, 1)),
        )
        self.assertEqual(res["w4_full_exception_orbit_size"], 12)

    def test_four_single_cut_roundings_structure(self) -> None:
        r_c = sorted(w4obs.fractional_roundings_to_15((15, 6, 6, 3), 2))
        self.assertEqual(r_c, [(7, 3, 3, 2), (8, 3, 3, 1)])
        r_b = sorted(w4obs.fractional_roundings_to_15((20, 10, 10, 5), 3))
        self.assertIn((7, 3, 4, 1), r_b)
        self.assertIn((7, 4, 3, 1), r_b)

    def test_templates_eliminated_by_w_le_4(self) -> None:
        res = w4obs.classify_templates_eliminated_by_w_le_4()
        by_g = res["by_g"]
        for g in (1, 2, 3, 4):
            self.assertEqual(by_g[g][0], by_g[g][1], f"Not 100% covered at G={g}")
        self.assertEqual(res["total_w_le_4"], 132)
        self.assertEqual(res["total_templates_le_6"], 251)

    def test_kural3_zero_dollar_signs(self) -> None:
        for rel in [
            "formal/Konu4BfvMaximalChainObstruction180.lean",
            "tools/konu4_bfv_maxchain_w4_obstruction.py",
            "tests/test_konu4_bfv_maxchain_w4_obstruction.py",
            "docs/konu4_bfv_maxchain_w4_obstruction_report.md",
        ]:
            txt = (ROOT_DIR / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), txt, f"Dollar sign found in {rel}")


if __name__ == "__main__":
    unittest.main()
