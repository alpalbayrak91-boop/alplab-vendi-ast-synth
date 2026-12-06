#!/usr/bin/env python3
"""Unit tests for independent NEON verifier tools/oeis_23652_08c4a6_2_neon_keremp309.py."""
import math
import pathlib
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parent.parent / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import oeis_23652_08c4a6_2_neon_keremp309 as v


class TestSetCoverNeonVerifier(unittest.TestCase):
    def test_zero_chr36_in_verifier(self) -> None:
        raw = pathlib.Path(v.__file__).read_bytes()
        self.assertNotIn(36, raw)

    def test_m1_m2_m3_agree_r4_small(self) -> None:
        for h in range(0, 9):
            rx, rim = v.rank_m1_original_swap_basis(h, 4)
            self.assertEqual(rx, rim)
            self.assertEqual(rx, v.rank_m2_nilpotent_sos_dp(h, 4))
            self.assertEqual(rx, v.rank_m3_complement_duality(h, 4))
            self.assertEqual(rx, v.r4_closed_form(h))

    def test_r4_claimed_terms_and_sha(self) -> None:
        got = [v.rank_m3_complement_duality(h, 4) for h in range(4, 15)]
        self.assertEqual(got, v.CLAIMED_R4)
        self.assertEqual(v.terms_sha256(got), v.CLAIMED_R4_SHA256)

    def test_r4_pascal_mod8_and_a003480_closed_form_up_to_h60(self) -> None:
        for h in range(4, 61):
            self.assertEqual(v.r4_closed_form(h), v.r4_pascal_mod8(h))

    def test_r4_three_term_recurrence_and_corrected_ogf(self) -> None:
        ev = [v.r4_closed_form(2 * m) for m in range(2, 25)]
        for i in range(3, len(ev)):
            self.assertEqual(ev[i], 8 * ev[i - 1] - 18 * ev[i - 2] + 8 * ev[i - 3])
        den = v.poly_mul([1, -2], [1, 0, -4, 0, 2])
        self.assertEqual(v.expand_ogf([1], den, 30), [v.r4_closed_form(h) for h in range(4, 34)])

    def test_carbon_498_ogf_typo_witness(self) -> None:
        bad_den = v.poly_mul([1, -2], [1, 0, -8, 0, 18, 0, -8])
        bad = v.expand_ogf([1], bad_den, 6)
        self.assertEqual(bad[2], 12)
        self.assertNotEqual(bad[2], v.r4_closed_form(6))

    def test_a182542_and_a055022_near_collisions(self) -> None:
        for k in range(4):
            self.assertEqual(v.r4_closed_form(4 + 2 * k), v.sym_ceiling(4, k))
        self.assertEqual(v.sym_ceiling(4, 4) - v.r4_closed_form(12), 1)
        c3 = v.chebyshev_tower_poly(3)
        r8 = v.expand_ogf([1], v.poly_mul([1, -4], c3), 10)
        for k in range(8):
            self.assertEqual(r8[k], v.sym_ceiling(8, k))
        self.assertEqual(v.sym_ceiling(8, 8) - r8[8], 1)

    def test_schur_block_matches_full_elimination_gap8(self) -> None:
        for r_val in range(1, 6):
            tot, _, _, _ = v.rank_m4_symmetric_schur_block(r_val + 8, r_val)
            self.assertEqual(tot, v.rank_m3_complement_duality(r_val + 8, r_val))
            self.assertEqual(tot, v.CLAIMED_GAP8[r_val - 1])

    def test_wilson_lucas_first_drop_r2_to_r32(self) -> None:
        for m in (1, 2, 3, 4, 5):
            r_val = 1 << m
            for k in range(r_val):
                self.assertEqual(v.wilson_kneser_gf2_rank(r_val + 2 * k, k), math.comb(r_val + 2 * k, k))
            self.assertEqual(
                v.wilson_kneser_gf2_rank(3 * r_val, r_val),
                math.comb(3 * r_val, r_val) - 1,
            )


if __name__ == "__main__":
    unittest.main()
