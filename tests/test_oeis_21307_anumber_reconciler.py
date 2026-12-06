# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for `oeis_21307_anumber_reconciler` and `README.md` SetCover-R5 showcase parity."""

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
        audit = rec.audit_readme_setcover_r5_vitrin_sync(REPO_ROOT)
        self.assertTrue(audit["readme_synced"])
        self.assertEqual(audit["chr36_count"], 0)
        self.assertEqual(audit["terms_sha256"], rec.EXPECTED_TERMS_SHA256)

    def test_02_rejects_null_and_neighbor_a182542_and_r4(self) -> None:
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(None))
        a182542_payload = [
            {
                "number": 182542,
                "data": "1,8,46,232,1093,4944,21778",
            }
        ]
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(a182542_payload))
        wrong_1092_payload = [
            {
                "number": 403999,
                "data": "1,2,8,16,46,92,232,464,1092,2184,4928,9856",
            }
        ]
        self.assertIsNone(rec.extract_verified_anumber_from_oeis_json(wrong_1092_payload))
        self.assertFalse(rec.is_valid_assigned_anumber("A000000"))
        self.assertFalse(rec.is_valid_assigned_anumber("A182542"))

    def test_03_accepts_exact_verified_json_and_draft_and_builds_sql(self) -> None:
        valid_payload = [
            {
                "number": 403501,
                "data": "1,2,8,16,46,92,232,464,1094,2188,4960,9920,21932,43864",
            }
        ]
        a_num = rec.extract_verified_anumber_from_oeis_json(valid_payload)
        self.assertEqual(a_num, "A403501")

        draft_txt = "%I A403501\n%S A403501 1,2,8,16,46,92,232,464,1094,2188,4960,9920,21932\n"
        self.assertEqual(rec.extract_verified_anumber_from_draft_text(draft_txt), "A403501")

        sql, params = rec.build_pg17_anumber_update_plan("A403501")
        self.assertIn("UPDATE public.alplab_oeis_adaylari", sql)
        self.assertEqual(params, ("A403501", "OEIS-21307-BBE819-1", "A403501"))

    def test_04_zero_chr36_and_zero_assert_in_production_module(self) -> None:
        mod_path = Path(rec.__file__).resolve()
        raw = mod_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        tree = ast.parse(raw.decode("utf-8"))
        asserts = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(asserts), 0)


if __name__ == "__main__":
    unittest.main()
