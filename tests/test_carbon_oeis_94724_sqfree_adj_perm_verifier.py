#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for COI=0 Carbon clean-room OEIS-94724-542AD2-1 squarefree-sum verifier."""

from __future__ import annotations

from pathlib import Path
import sys
from typing import Any
import unittest

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
for cand in (REPO_ROOT / "tools", THIS_DIR):
    if cand.is_dir() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))

import carbon_oeis_94724_sqfree_adj_perm_verifier as mod  # noqa: E402


class TestCarbonOeis94724SqfreeAdjPermVerifier(unittest.TestCase):
    report: dict[str, Any] = {}

    @classmethod
    def setUpClass(cls) -> None:
        cls.report = mod.run_cleanroom_audit(max_mitm_n=17, live_oeis=False)

    def test_four_independent_engines_match_claimed_terms(self) -> None:
        self.assertEqual(
            self.report["verified_16_terms"],
            mod.CLAIMED_OEIS_94724_542AD2_1,
        )
        self.assertEqual(
            self.report["mitm_verified_terms"][:16],
            mod.CLAIMED_OEIS_94724_542AD2_1,
        )
        for n in (1, 4, 7, 10):
            _, cyc_n = mod.mitm_half_cube_perms_and_cycles(n)
            self.assertEqual(
                cyc_n, mod.CERTIFIED_SQFREE_CYCLES_UP_TO_ROT_N1_TO_24[n - 1]
            )

    def test_mitm_extension_n17_and_reversal_parity(self) -> None:
        self.assertEqual(self.report["mitm_verified_terms"][16], 111687036040)
        for idx, val in enumerate(mod.CERTIFIED_SQFREE_ADJ_PERMS_N1_TO_24, start=1):
            if idx >= 2:
                self.assertEqual(val % 2, 0)
        for idx, val in enumerate(
            mod.CERTIFIED_SQFREE_CYCLES_UP_TO_ROT_N1_TO_24, start=1
        ):
            if idx >= 3:
                self.assertEqual(val % 2, 0)
                self.assertEqual(
                    val // 2,
                    mod.CERTIFIED_SQFREE_UNDIR_HAM_CYCLES_N1_TO_24[idx - 1],
                )

    def test_zn_quotient_factor_n_refutation_of_oeis_30929_2a91a6_2(self) -> None:
        self.assertTrue(self.report["oeis_30929_2a91a6_2_factor_n_bug_verified"])
        self.assertEqual(mod.CERTIFIED_SQFREE_CYCLES_UP_TO_ROT_N1_TO_24[1], 1)
        self.assertNotEqual(
            mod.CERTIFIED_SQFREE_CYCLES_UP_TO_ROT_N1_TO_24[1],
            mod.BUGGY_UNQUOTIENTED_OEIS_30929_2A91A6_2[1],
        )
        for n in range(2, 17):
            self.assertEqual(
                mod.BUGGY_UNQUOTIENTED_OEIS_30929_2A91A6_2[n - 1],
                n * mod.CERTIFIED_SQFREE_CYCLES_UP_TO_ROT_N1_TO_24[n - 1],
            )

    def test_dirac_ore_thresholds_and_telescoping_bound(self) -> None:
        self.assertEqual(
            self.report["dirac_exceptions"], [5, 6, 7, 9, 11, 13, 15, 17, 21]
        )
        self.assertEqual(self.report["dirac_threshold"], 22)
        self.assertEqual(self.report["ore_exceptions"], [5, 6, 7, 15])
        self.assertEqual(self.report["ore_threshold"], 16)
        self.assertTrue(mod.verify_sub_dirac_hamiltonian_witnesses())

    def test_cleanroom_audit_and_zero_chr36_hygiene(self) -> None:
        self.assertEqual(self.report["karar"], "ONAY")
        self.assertEqual(self.report["chr36_count"], 0)
        self.assertEqual(
            self.report["verified_16_terms_sha256"],
            mod.canonical_terms_sha256(mod.CLAIMED_OEIS_94724_542AD2_1),
        )
        self.assertEqual(Path(__file__).read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
