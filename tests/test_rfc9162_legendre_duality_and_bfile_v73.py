# SPDX-License-Identifier: MIT
import unittest
from alplab_vendi_ast_synth.rfc9162_legendre_duality_and_bfile_v73 import (
    build_a396769_comment_contribution,
    build_corrected_oeis_krfc9162_draft,
    consistency_len_via_pointwise_duality,
    format_oeis_bfile_krfc9162,
    inclusion_path_len_sec213,
    krfc9162_setbit_closed_form,
    krfc9162_streaming_ruler_popcount,
    run_legendre_duality_and_16384_audit,
    verify_oeis_draft_and_citations,
)


class TestRfc9162LegendreDualityAndBfileV73(unittest.TestCase):
    def test_01_initial_20_and_landmarks(self) -> None:
        k_list, f_list, s_list = krfc9162_streaming_ruler_popcount(16384)
        self.assertEqual(
            k_list[:20],
            [0, 1, 3, 6, 10, 13, 17, 21, 29, 32, 36, 40, 46, 50, 55, 60, 76, 79, 83, 87],
        )
        self.assertEqual(
            f_list[:20],
            [1, 3, 6, 9, 14, 17, 21, 25, 34, 37, 41, 45, 51, 55, 60, 65, 82, 85, 89, 93],
        )
        self.assertEqual(k_list[999], 9974)
        self.assertEqual(k_list[4095], 49140)
        self.assertEqual(k_list[8191], 106483)
        self.assertEqual(k_list[9999], 136306)
        self.assertEqual(k_list[16383], 229362)
        self.assertEqual(f_list[4094], 49140)
        self.assertEqual(f_list[16382], 229362)
        self.assertEqual(s_list[999], 9984)

    def test_02_pointwise_legendre_and_16384_audit(self) -> None:
        rec = run_legendre_duality_and_16384_audit(max_n_sequence=16384, max_n_pointwise=256)
        self.assertEqual(rec.pointwise_mismatches, 0)
        self.assertEqual(rec.right_spine_popcount_mismatches, 0)
        self.assertEqual(rec.legendre_factorial_mismatches, 0)
        self.assertEqual(rec.mersenne_resonance_mismatches, 0)
        self.assertEqual(rec.sequence_mismatches_1_to_max_n, 0)
        self.assertEqual(rec.sum_k_1_to_16384, 1811787775)
        self.assertEqual(rec.sum_f_1_to_16384, 1812017152)
        self.assertEqual(
            rec.sha256_k_1_to_4096,
            "b59f886fdb4e1515bd430f384726666815622dd72586ea3ca8c5690f428f9431",
        )
        self.assertEqual(
            rec.sha256_k_1_to_16384,
            "2092ff8a2e5d706cbb55d31403ac99494c37dc9dcc53c4bf29e4faadcacb1a9f",
        )

    def test_03_pointwise_and_closed_form_spotchecks(self) -> None:
        for n in (7, 16, 37, 129, 1000):
            k_cf, f_cf, s_cf = krfc9162_setbit_closed_form(n)
            k_pw = sum(consistency_len_via_pointwise_duality(m, n) for m in range(1, n))
            s_inc = sum(inclusion_path_len_sec213(i, n) for i in range(n))
            self.assertEqual(k_cf, k_pw)
            self.assertEqual(s_cf, s_inc)
            self.assertEqual(f_cf, s_inc + 1)

    def test_04_oeis_draft_citations_and_bfile_hygiene(self) -> None:
        draft = build_corrected_oeis_krfc9162_draft()
        audit = verify_oeis_draft_and_citations(draft)
        self.assertTrue(audit["valid"], msg=str(audit))
        self.assertIn("Linda Knuver and Mareike Fischer", draft)
        self.assertIn("Ben Laurie, Eran Messeri, and Rob Stradling", draft)
        self.assertNotIn("Cleary", draft)
        self.assertNotIn("Erkki", draft)
        self.assertNotIn(chr(36), draft)

        bfile = format_oeis_bfile_krfc9162(10000)
        lines = [ln for ln in bfile.splitlines() if ln and not ln.startswith("#")]
        self.assertEqual(len(lines), 10000)
        self.assertEqual(lines[0], "1 0")
        self.assertEqual(lines[999], "1000 9974")
        self.assertEqual(lines[4095], "4096 49140")
        self.assertEqual(lines[9999], "10000 136306")
        self.assertNotIn(chr(36), bfile)

        comment_a396769 = build_a396769_comment_contribution()
        self.assertIn("A006520(n - 1) + A000788(n - 1)", comment_a396769)
        self.assertNotIn(chr(36), comment_a396769)


if __name__ == "__main__":
    unittest.main()
