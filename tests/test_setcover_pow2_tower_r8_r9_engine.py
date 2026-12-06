# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Set Cover Power-of-Two Chebyshev Tower & R=8 / R=9 Mod-32 Engine."""

from __future__ import annotations

from pathlib import Path
import unittest

from alplab_vendi_ast_synth.setcover_pow2_tower_r8_r9_engine import (
    EXPECTED_R8_H8_TO_H27,
    EXPECTED_R9_H9_TO_H28,
    audit_r8_r9_lean_certificate,
    chebyshev_tower_poly,
    format_r8_bfile,
    format_r9_bfile,
    rank_c3_carry_general,
    rank_pow2_mod4r_pascal_closed_form,
    rank_r8_even_ogf_recurrence,
    rank_r8_mod32_pascal_closed_form,
    rank_r9_even_ogf_recurrence,
    rank_r9_mod32_pascal_closed_form,
    run_full_r8_r9_audit,
)


REPO_ROOT = Path(__file__).resolve().parents[1]


class TestSetCoverPow2TowerR8R9Engine(unittest.TestCase):
    def test_full_4engine_r8_r9_and_pow2_duality_breakdown_audit(self) -> None:
        receipt = run_full_r8_r9_audit()
        self.assertEqual(receipt["status"], "PASS")
        self.assertEqual(tuple(receipt["r8_h8_to_h27"]), EXPECTED_R8_H8_TO_H27)
        self.assertEqual(tuple(receipt["r9_h9_to_h28"]), EXPECTED_R9_H9_TO_H28)
        self.assertEqual(receipt["d16_trifurcation_triple"], [1807780, 1807781, 1807782])
        self.assertEqual(receipt["pow2_duality_breakdown"]["R2"]["k_duality_breakdown"], 6)
        self.assertEqual(receipt["pow2_duality_breakdown"]["R4"]["k_duality_breakdown"], 12)
        self.assertEqual(receipt["pow2_duality_breakdown"]["R8"]["k_duality_breakdown"], 24)

    def test_chebyshev_squaring_tower_c1_to_c5(self) -> None:
        for m in range(1, 5):
            cm = chebyshev_tower_poly(m)
            cm1 = chebyshev_tower_poly(m + 1)
            self.assertEqual(len(cm) - 1, 1 << (m - 1))
            self.assertEqual(len(cm1) - 1, 1 << m)
            self.assertEqual(cm[0], 1)
            self.assertEqual(cm[-1], -2 if m == 1 else 2)

    def test_r8_r9_ogf_recurrences_match_pascal_to_h100(self) -> None:
        r8_ogf = rank_r8_even_ogf_recurrence(46)
        r9_ogf = rank_r9_even_ogf_recurrence(45)
        for k, val in enumerate(r8_ogf):
            self.assertEqual(val, rank_r8_mod32_pascal_closed_form(8 + 2 * k))
        for k, val in enumerate(r9_ogf):
            self.assertEqual(val, rank_r9_mod32_pascal_closed_form(9 + 2 * k))

    def test_r16_r17_mod64_matches_c3_carry(self) -> None:
        for k in range(5):
            self.assertEqual(
                rank_c3_carry_general(16 + 2 * k, 16),
                rank_pow2_mod4r_pascal_closed_form(16 + 2 * k, 4, odd_shift=False),
            )
            self.assertEqual(
                rank_c3_carry_general(17 + 2 * k, 17),
                rank_pow2_mod4r_pascal_closed_form(17 + 2 * k, 4, odd_shift=True),
            )

    def test_bfiles_on_disk_match_generators_and_zero_chr36(self) -> None:
        b8 = REPO_ROOT / "data" / "b_setcover_r8_h8_100.txt"
        b9 = REPO_ROOT / "data" / "b_setcover_r9_h9_100.txt"
        self.assertTrue(b8.is_file(), "Missing b_setcover_r8_h8_100.txt")
        self.assertTrue(b9.is_file(), "Missing b_setcover_r9_h9_100.txt")
        raw8 = b8.read_bytes()
        raw9 = b9.read_bytes()
        self.assertEqual(raw8.count(36), 0)
        self.assertEqual(raw9.count(36), 0)
        self.assertEqual(raw8.decode("utf-8"), format_r8_bfile(8, 100))
        self.assertEqual(raw9.decode("utf-8"), format_r9_bfile(9, 100))

    def test_lean_certificate_hygiene_and_trust0_build(self) -> None:
        audit = audit_r8_r9_lean_certificate(REPO_ROOT, run_compiler=True)
        self.assertTrue(audit["spdx_mit"])
        self.assertEqual(audit["chr36_count"], 0)
        self.assertEqual(audit["decide_tactic_count"], 0)
        self.assertEqual(audit["sorry_token_count"], 0)
        self.assertEqual(audit["set_option_count"], 0)
        self.assertGreaterEqual(audit["public_theorem_count"], 16)
        if audit["compiler_checked"]:
            self.assertEqual(audit["compiler_returncode"], 0, audit.get("compiler_stderr", ""))
            self.assertEqual(audit["sorry_ax_in_output"], 0)


if __name__ == "__main__":
    unittest.main()
