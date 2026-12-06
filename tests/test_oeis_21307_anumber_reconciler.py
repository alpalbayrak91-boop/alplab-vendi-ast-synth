# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for `oeis_21307_anumber_reconciler` and dual-table PG17 reconciliation plan."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import oeis_21307_anumber_reconciler as rec


class TestOeis21307ANumberReconciler(unittest.TestCase):
    def test_01_readme_showcase_sync_and_terms_sha256(self) -> None:
        if (REPO_ROOT / "README.md").is_file():
            audit = rec.audit_readme_setcover_r5_vitrin_sync(REPO_ROOT)
            self.assertTrue(audit["readme_synced"])
            self.assertEqual(audit["chr36_count"], 0)
        self.assertEqual(rec.canonical_terms_sha256(), rec.EXPECTED_TERMS_SHA256)

    def test_02_rejects_null_neighbor_and_unpublished_draft_keywords(self) -> None:
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(None))
        a182542_payload = [{"number": 182542, "data": "1,8,46,232,1093,4944,21778", "keyword": "nonn"}]
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(a182542_payload))
        wrong_1092_payload = [{"number": 403999, "data": "1,2,8,16,46,92,232,464,1092,2184,4928,9856", "keyword": "nonn"}]
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(wrong_1092_payload))
        allocated_payload = [{"number": 402994, "data": "", "keyword": "allocated"}]
        self.assertEqual(rec.classify_oeis_json_payload(allocated_payload), (None, "PENDING_OEIS_SUBMISSION"))
        draft_payload = [
            {
                "number": 403501,
                "data": "1,2,8,16,46,92,232,464,1094,2188,4960,9920,21932",
                "keyword": "nonn,draft",
            }
        ]
        self.assertEqual(rec.classify_oeis_json_payload(draft_payload), ("A403501", "DRAFT_IN_REVIEW"))
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(draft_payload))
        self.assertFalse(rec.is_valid_assigned_anumber("A000000"))
        self.assertFalse(rec.is_valid_assigned_anumber("A182542"))

    def test_03_accepts_published_json_draft_text_and_builds_dual_table_sql(self) -> None:
        valid_payload = [
            {
                "number": 403501,
                "data": "1,2,8,16,46,92,232,464,1094,2188,4960,9920,21932,43864",
                "keyword": "nonn,easy",
            }
        ]
        self.assertEqual(rec.classify_oeis_json_payload(valid_payload), ("A403501", "PUBLISHED"))
        self.assertEqual(rec.extract_verified_anumber_from_oeis_json(valid_payload), "A403501")

        draft_txt = "%I A403501\n%S A403501 1,2,8,16,46,92,232,464,1094,2188,4960,9920,21932\n"
        self.assertEqual(rec.extract_verified_anumber_from_draft_text(draft_txt), "A403501")

        (sql_aday, params_aday), (sql_yayin, params_yayin) = rec.build_pg17_full_reconciliation_plan("A403501")
        self.assertIn("UPDATE public.alplab_oeis_adaylari", sql_aday)
        self.assertIn("gonderim_tarihi = COALESCE(gonderim_tarihi, NOW())", sql_aday)
        self.assertEqual(params_aday, ("A403501", "OEIS-21307-BBE819-1", "A403501"))
        self.assertIn("INSERT INTO public.alplab_dis_yayin_kapisi", sql_yayin)
        self.assertIn("YAYIMLANDI", sql_yayin)
        self.assertEqual(params_yayin[0], "YAYIN-OEIS-21307-BBE819-1")
        self.assertEqual(params_yayin[-1], "https://oeis.org/A403501")
        self.assertNotEqual(rec.CARBON_REFEREE_SHA256, rec.NEON_REFEREE_SHA256)

    def test_04_zero_chr36_and_zero_assert_in_production_module(self) -> None:
        mod_path = Path(rec.__file__).resolve()
        raw = mod_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        tree = ast.parse(raw.decode("utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)


if __name__ == "__main__":
    unittest.main()
