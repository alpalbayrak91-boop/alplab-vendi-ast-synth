#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 Bouvel-Fertin-Vialette Bezout Y-fork converse and r(1..200) verifier."""
from __future__ import annotations

import math
from pathlib import Path
import sys
import unittest

ROOT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT_DIR / "tools"))

import konu4_bfv_bezout_yfork_r200 as bfv200


class TestKonu4BfvBezoutYForkR200(unittest.TestCase):
    def test_bezout_yfork_exact_all_pairs_up_to_90(self) -> None:
        checked = 0
        for n in range(6, 91):
            divs = bfv200.proper_divisors(n)
            for i, a in enumerate(divs):
                for b in divs[i:]:
                    pi = bfv200.bezout_yfork_permutation(n, a, b)
                    prof = bfv200.compute_profile_pure_stdlib(pi)
                    reach = [False] * (n + 1)
                    for g in (a, b):
                        reach[g] = True
                        for v in range(g, n + 1):
                            if reach[v - g]:
                                reach[v] = True
                    expected = tuple(d for d in divs if reach[d])
                    self.assertEqual(prof, expected, f"Mismatch at n={n}, a={a}, b={b}")
                    checked += 1
        self.assertGreater(checked, 600)

    def test_frobenius_105_surjective_resolution(self) -> None:
        pi_105 = bfv200.bezout_yfork_permutation(105, 3, 5)
        self.assertEqual(bfv200.to_rle(pi_105), [[1, 7], [71, 35], [8, 63]])
        prof = bfv200.compute_profile_pure_stdlib(pi_105)
        self.assertEqual(prof, (3, 5, 15, 21, 35))
        self.assertNotIn(7, prof)

    def test_odd_nonsurjective_milestones_165_and_195(self) -> None:
        u165 = bfv200.upward_closed_subsets(165)
        s165 = bfv200.full_semigroup_closed_subsets(165)
        self.assertEqual(len(u165), 18)
        self.assertEqual(len(s165), 17)
        u195 = bfv200.upward_closed_subsets(195)
        s195 = bfv200.full_semigroup_closed_subsets(195)
        self.assertEqual(len(u195), 18)
        self.assertEqual(len(s195), 17)

    def test_n180_p2_surgical_witness_and_ceiling_barrier(self) -> None:
        pi_p2 = bfv200.from_rle([[89, 89], [180, 1], [37, 43], [178, 2], [1, 36], [80, 9]])
        prof_p2 = bfv200.compute_profile_pure_stdlib(pi_p2)
        self.assertEqual(prof_p2, (4, 10, 12, 18, 20, 30, 36, 45, 60, 90))
        for c in range(0, 361):
            lhs = 3 * math.ceil(c / 12)
            rhs = 2 * math.ceil(c / 45) + 2 * math.ceil(c / 20) + 2 * math.ceil(c / 18)
            self.assertLessEqual(lhs, rhs)

    def test_full_database_1_to_200_verification(self) -> None:
        summary = bfv200.verify_database_1_to_200()
        self.assertEqual(summary["verified_profiles"], 2094)
        self.assertEqual(summary["semigroup_closed_profiles"], 2095)
        self.assertEqual(summary["exact_closed_n_count"], 199)
        self.assertEqual(summary["n180_bounds"], [144, 145, 173])
        self.assertEqual(summary["negative_impossibilities_verified"], 8574)

    def test_kural3_zero_dollar_signs(self) -> None:
        for rel in [
            "formal/Konu4BfvBezoutYForkConverseSoundness.lean",
            "tools/konu4_bfv_bezout_yfork_r200.py",
            "tests/test_konu4_bfv_bezout_yfork_r200.py",
            "docs/konu4_bfv_bezout_yfork_r200_report.md",
        ]:
            content = (ROOT_DIR / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content, f"Dollar character found in {rel}")


if __name__ == "__main__":
    unittest.main()
