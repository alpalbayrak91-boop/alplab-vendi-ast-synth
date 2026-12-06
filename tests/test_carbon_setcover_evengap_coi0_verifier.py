#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for COI=0 Carbon clean-room Set Cover even-gap GF(2) rank/corank verifier."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
if str(REPO_ROOT / "tools") not in sys.path:
    sys.path.insert(0, str(REPO_ROOT / "tools"))

import carbon_setcover_evengap_coi0_verifier as mod  # noqa: E402


class TestCarbonSetCoverEvenGapCoi0Verifier(unittest.TestCase):
    def test_oeis_54720_4e904a_1_rank_r4_even(self) -> None:
        seq = mod.mod8_pell_ogf_rank_r4_even(10)
        self.assertEqual(seq[:7], [1, 8, 46, 232, 1092, 4928, 21624])
        self.assertEqual(seq[7:9], [93024, 394384])
        self.assertEqual(
            mod.canonical_terms_sha256(seq[:7]),
            "d742dd7d00ee40f727517200d9443e0187dadeeb0c711492b5ae59c3e2993322",
        )

    def test_oeis_54720_4e904a_2_corank_r2_even(self) -> None:
        seq = mod.closed_form_corank_r2_even(8)
        self.assertEqual(seq[:6], [5, 29, 127, 517, 2067, 8241])
        self.assertEqual(seq[6:8], [32879, 131309])
        for m in range(4):
            lhs = seq[m + 4] + 21 * seq[m + 2] + 8 * seq[m]
            rhs = 8 * seq[m + 3] + 22 * seq[m + 1]
            self.assertEqual(lhs, rhs)
        self.assertEqual(
            mod.canonical_terms_sha256(seq[:6]),
            "b2a3401b2fb2862738dd06416073ad9a4788850e4edb159555115c290cd0518d",
        )

    def test_oeis_23652_08c4a6_1_and_2_hashes(self) -> None:
        r3 = mod.mod8_pell_ogf_rank_r3_all(15)
        r4 = mod.mod8_pell_ogf_rank_r4_all(14)
        self.assertEqual(r3, mod.TARGET_OEIS_23652_08C4A6_1)
        self.assertEqual(r4, mod.TARGET_OEIS_23652_08C4A6_2)
        self.assertEqual(
            mod.canonical_terms_sha256(r3),
            "04436de36d2f42acf12c5266d13ca7347fd0ce955d9a8c54e4cb3bd5f9b22c7f",
        )
        self.assertEqual(
            mod.canonical_terms_sha256(r4),
            "71e3da4c7607ae71c8ccd75da013932242b8cb5326f14a53e93e7a9cbf2f95ba",
        )

    def test_primal_and_grassmann_engines_agree(self) -> None:
        for r_val in (2, 3, 4):
            for h_val in range(r_val, 10):
                self.assertEqual(
                    mod.primal_full_cube_gf2_echelon(h_val, r_val),
                    mod.exterior_grassmann_column_gf2(h_val, r_val),
                )

    def test_full_cleanroom_audit_and_zero_chr36(self) -> None:
        report = mod.run_cleanroom_audit(use_c99=False)
        self.assertEqual(report["chr36_count"], 0)
        self.assertEqual(report["primal_vs_grassmann_pairs_checked"], 24)
        test_bytes = Path(__file__).read_bytes()
        self.assertEqual(test_bytes.count(36), 0)


if __name__ == "__main__":
    unittest.main()
