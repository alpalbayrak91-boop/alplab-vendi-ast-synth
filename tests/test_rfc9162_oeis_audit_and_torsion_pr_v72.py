# SPDX-License-Identifier: MIT
"""Unit tests for RFC 9162 K_RFC9162/F_RFC9162 n=1..4096 audit, OEIS draft, and TorsionInvolution PR kit."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth.rfc9162_oeis_audit_and_torsion_pr_v72 import (
    audit_torsion_involution_pr_bundle,
    ceil_log2,
    frfc9162_setbit_closed_form,
    krfc9162_and_frfc9162_fast_recurrence,
    krfc9162_setbit_closed_form,
    sackin_a396769_setbit_closed_form,
    subproof_len_iterative_lsb_sec2142,
    subproof_len_recursive_sec212,
    terms_sha256,
    verify_krfc9162_and_frfc9162_range,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestRfc9162OeisAuditAndTorsionPrV72(unittest.TestCase):
    """End-to-end verification of K_RFC9162, F_RFC9162, OEIS Style Sheet, and Lean 4 PR bundle."""

    def test_n_1_to_4096_closed_form_recurrence_and_digests(self) -> None:
        report = verify_krfc9162_and_frfc9162_range(max_n=4096, exhaustive_pair_limit=64)
        self.assertEqual(len(report.k_terms), 4096)
        self.assertEqual(
            list(report.k_terms[:20]),
            [0, 1, 3, 6, 10, 13, 17, 21, 29, 32, 36, 40, 46, 50, 55, 60, 76, 79, 83, 87],
        )
        self.assertEqual(
            list(report.f_terms[:20]),
            [1, 3, 6, 9, 14, 17, 21, 25, 34, 37, 41, 45, 51, 55, 60, 65, 82, 85, 89, 93],
        )
        self.assertEqual(report.k_terms[999], 9974)
        self.assertEqual(report.f_terms[999], 9985)
        self.assertEqual(report.i_terms[999], 9984)
        self.assertEqual(report.k_terms[4095], 49140)
        self.assertEqual(report.f_terms[4095], 49153)
        self.assertEqual(
            terms_sha256(report.k_terms[:64]),
            "8986ea60480f13623f474961fd792588725c77dec533a5230bec2458c3b6c099",
        )
        self.assertEqual(
            report.k_sha256,
            "b59f886fdb4e1515bd430f384726666815622dd72586ea3ca8c5690f428f9431",
        )
        self.assertEqual(
            report.f_sha256,
            "83f75e8cf33010bb05a63e4766d25143ab7275f163ab6fb8b208405f2bb330f2",
        )

    def test_high_n_iterative_lsb_sec2142_checkpoints_1000_and_4096(self) -> None:
        for n, expected_k in ((1000, 9974), (1025, 11254), (4095, 49127), (4096, 49140)):
            total_lsb = sum(subproof_len_iterative_lsb_sec2142(m, n) for m in range(1, n + 1))
            total_rec = sum(subproof_len_recursive_sec212(m, n, True) for m in range(1, n + 1))
            self.assertEqual(total_lsb, expected_k)
            self.assertEqual(total_rec, expected_k)
            self.assertEqual(krfc9162_setbit_closed_form(n), expected_k)

    def test_pow2_closed_form_and_boundary_jump_identities(self) -> None:
        for d in range(0, 12):
            p2 = 1 << d
            self.assertEqual(krfc9162_setbit_closed_form(p2), d * (p2 - 1))
            self.assertEqual(frfc9162_setbit_closed_form(p2), d * p2 + 1)
            self.assertEqual(
                krfc9162_setbit_closed_form(p2 + 1) - krfc9162_setbit_closed_form(p2),
                p2,
            )
            k_rec, f_rec = krfc9162_and_frfc9162_fast_recurrence(p2 + 1)
            self.assertEqual(k_rec, d * (p2 - 1) + p2)
            self.assertEqual(f_rec, sackin_a396769_setbit_closed_form(p2 + 1) + 1)
            self.assertEqual(k_rec + ceil_log2(p2 + 1), sackin_a396769_setbit_closed_form(p2 + 1))

    def test_lean_patch_and_oeis_draft_bundle_integrity(self) -> None:
        bundle = audit_torsion_involution_pr_bundle(REPO_ROOT)
        self.assertTrue(bundle["oeis_validation"]["valid"])
        self.assertEqual(bundle["oeis_validation"]["issue_count"], 0)
        self.assertGreaterEqual(bundle["oeis_validation"]["data_term_count"], 60)
        self.assertEqual(bundle["oeis_validation"]["h_link_count"], 3)


if __name__ == "__main__":
    unittest.main()
