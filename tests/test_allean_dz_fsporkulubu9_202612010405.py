"""Unit tests for ALLEAN-DZ-SAAT-fsporkulubu9-202612010405 audit & KONU-4 exact verifiers."""
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src" / "alplab_vendi_ast_synth"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

import allean_dz_fsporkulubu9_202612010405_audit as mod


class TestAlleanDzFsporkulubu9Audit(unittest.TestCase):
    def test_01_commit_provenance_records(self) -> None:
        rec = mod.COMMIT_PROVENANCE["d005ab102755140e6eb02fcad787bd833a6b3764"]
        self.assertEqual(rec["repo"], "alpalbayrak91-boop/extraction-gym")
        self.assertEqual(rec["current_status"], "ORPHANED_ON_GITHUB_AFTER_REWRITE")
        self.assertEqual(rec["additions"], 2761)

    def test_02_oqp23_d2_tetrahedral_sic_povm(self) -> None:
        res = mod.verify_d2_tetrahedral_sic_povm()
        self.assertEqual(res["num_vectors"], 4)
        self.assertEqual(res["ordered_distinct_pairs"], 12)
        self.assertTrue(res["all_normalized"])
        self.assertTrue(res["all_pairwise_one_third"])
        self.assertEqual(res["tight_frame_total_scaled9"], 72)
        self.assertTrue(res["tight_frame_exact"])

    def test_03_oqp23_d3_hesse_sic_povm(self) -> None:
        res = mod.verify_d3_hesse_sic_povm()
        self.assertEqual(res["num_vectors"], 9)
        self.assertEqual(res["ordered_distinct_pairs"], 72)
        self.assertTrue(res["all_normalized"])
        self.assertTrue(res["all_pairwise_one_fourth"])
        self.assertEqual(res["tight_frame_total_scaled4"], 108)
        self.assertTrue(res["tight_frame_exact"])

    def test_04_welch_universal_d2_to_d20(self) -> None:
        res = mod.verify_welch_universal_range(2, 20)
        self.assertEqual(res["count"], 19)
        self.assertTrue(res["all_match_1_over_d_plus_1"])

    def test_05_erdos210_n6_and_n7_exact(self) -> None:
        q6 = mod.count_ordinary_and_rich_lines([(0, 0), (4, 0), (6, 0), (0, 6), (0, 8), (2, 4)])
        self.assertEqual(q6["ordinary_lines"], 3)
        self.assertEqual(q6["rich_lines"], 4)
        self.assertTrue(q6["pair_sum_matches_nC2"])
        km7 = mod.count_ordinary_and_rich_lines([(0, 0), (6, 0), (0, 6), (3, 0), (3, 3), (0, 3), (2, 2)])
        self.assertEqual(km7["ordinary_lines"], 3)
        self.assertEqual(km7["rich_lines"], 6)
        self.assertTrue(km7["pair_sum_matches_nC2"])

    def test_06_no_dollar_sign_in_deliverables(self) -> None:
        for rel in (
            "formal/Oqp23WelchUniversalAndD2D3SicPovm.lean",
            "src/alplab_vendi_ast_synth/allean_dz_fsporkulubu9_202612010405_audit.py",
            "tests/test_allean_dz_fsporkulubu9_202612010405.py",
        ):
            p = ROOT / rel
            if p.is_file():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
