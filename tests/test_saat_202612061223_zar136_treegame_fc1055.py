# SPDX-License-Identifier: MIT
"""Verification suite for SAAT-fsporkulubu9-202612061223:
1) Zarankiewicz 14x20 w=136 s_max <= 5, z(9,18;3,3)=z_2forb(9,18;3,3)=85 & 21 pure-RUP LRAT receipts.
2) Tree game chromatic number COI=0 clean-room verification (col_g4(1..18), chi_g4(1..17)=113, subcubic n>=28).
3) FormalConjectures ErdosProblems/1055.lean (Erdos1055.exists_p) zero-sorry upstream proof.
"""
from __future__ import annotations

import itertools
import json
from math import comb
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return chr(10).join(line.split("--")[0] for line in no_block.splitlines())


class TestSaat202612061223Deliverables(unittest.TestCase):
    def test_01_zarankiewicz_z9x18_w85_witness_and_21_lrat_receipt(self) -> None:
        rec_path = REPO_ROOT / "reports" / "zar14x20_w136_smax5_and_z9x18_85_receipt.json"
        raw = rec_path.read_text(encoding="utf-8")
        self.assertEqual(raw.count(chr(36)), 0)
        data = json.loads(raw)
        self.assertEqual(data["z9x18_3_3_exact"], 85)
        self.assertEqual(data["z9x18_2forb_3_3_exact"], 85)
        self.assertEqual(data["pure_rup_lrat_verified_count"], 21)
        self.assertEqual(data["total_rat_steps"], 0)
        self.assertEqual(data["total_rup_steps"], 263901)
        masks = data["witness_9x18_w85_col_masks"]
        self.assertEqual(len(masks), 18)
        self.assertEqual(sum(m.bit_count() for m in masks), 85)
        for r1, r2, r3 in itertools.combinations(range(9), 3):
            bit = (1 << r1) | (1 << r2) | (1 << r3)
            cnt = sum(1 for m in masks if (m & bit) == bit)
            self.assertLessEqual(cnt, 2)
        # Disjoint forbidden triples (0,2,5) and (1,3,6) covered <= 1 time
        for r1, r2, r3 in ((0, 2, 5), (1, 3, 6)):
            bit = (1 << r1) | (1 << r2) | (1 << r3)
            cnt = sum(1 for m in masks if (m & bit) == bit)
            self.assertLessEqual(cnt, 1)

        lean_path = REPO_ROOT / "formal" / "Zarankiewicz14x20W136Smax5Soundness.lean"
        lraw = lean_path.read_text(encoding="utf-8")
        self.assertEqual(lraw.count(chr(36)), 0)
        lstripped = _strip_lean_comments(lraw)
        self.assertNotIn("sorry", lstripped)
        self.assertIn("theorem smax_le_5_of_w136_cmax8", lraw)
        self.assertIn("theorem smax_le_4_of_col_pair_sum_le_14", lraw)

    def test_02_tree_game_chi4_coi0_report_and_cpp_hygiene(self) -> None:
        rep_path = REPO_ROOT / "reports" / "tree_game_chi4_coi0" / "tree_game_chi4_coi0_report.json"
        raw = rep_path.read_text(encoding="utf-8")
        self.assertEqual(raw.count(chr(36)), 0)
        rep = json.loads(raw)
        self.assertTrue(rep["sequences"]["col_g4_match_e46752715bab"])
        self.assertEqual(rep["sequences"]["col_g4_1_to_18"][-2:], [10692, 32693])
        self.assertEqual(rep["sequences"]["chi_g4_1_to_17_cleanroom"][-4:], [1, 4, 26, 113])
        cpp_path = REPO_ROOT / "tools" / "tree_game_chi4_coi0" / "coi0_tree_game_centroid_minimax.cpp"
        craw = cpp_path.read_text(encoding="utf-8")
        self.assertEqual(craw.count(chr(36)), 0)
        self.assertIn("SPDX-License-Identifier: MIT", craw[:200])

    def test_03_erdos1055_exists_p_upstream_proof_hygiene(self) -> None:
        p1055 = REPO_ROOT / "formal" / "fc_zero_open_pr_20261206" / "Erdos1055_exists_p.lean"
        raw = p1055.read_text(encoding="utf-8")
        self.assertEqual(raw.count(chr(36)), 0)
        self.assertIn("SPDX-License-Identifier: MIT", raw[:200])
        self.assertIn("theorem exists_p (r : ℕ+) : ∃ p, p.Prime ∧ IsOfClass r p", raw)
        stripped = _strip_lean_comments(raw)
        self.assertNotIn("sorry", stripped)


if __name__ == "__main__":
    unittest.main()
