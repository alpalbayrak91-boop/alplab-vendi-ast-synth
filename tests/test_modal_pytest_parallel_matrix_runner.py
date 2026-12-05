#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit tests for STRAT-31C8ED8F41 Modal 1.7.0 Parallel Pytest Matrix Runner & Root-Cause Auditor."""
from __future__ import annotations

import json
import pathlib
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "tools"
SRC_DIR = REPO_ROOT / "src"
for d in (TOOLS_DIR, SRC_DIR):
    if str(d) not in sys.path:
        sys.path.insert(0, str(d))

import modal_pytest_parallel_matrix_runner as m  # noqa: E402


class TestModalPytestParallelMatrixRunner(unittest.TestCase):
    def test_01_zero_chr36_across_runner_and_test(self) -> None:
        self.assertEqual(pathlib.Path(m.__file__).read_bytes().count(36), 0)
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)

    def test_02_root_cause_catalog_covers_all_10_pre_repair_categories(self) -> None:
        self.assertEqual(len(m.PRE_REPAIR_ROOT_CAUSES), 10)
        tags = {v["root_cause_tag"] for v in m.PRE_REPAIR_ROOT_CAUSES.values()}
        for expected_tag in (
            "RC-01-PEP562-LAZY-EXPORT-G69-MISSING",
            "RC-01-PEP562-LAZY-EXPORT-G70-MISSING",
            "RC-02-PYPROJECT-SCRIPTS-G70-MISSING",
            "RC-03-MISSING-SUBMODULE-TRIAD-3SIMPLEX",
            "RC-04-MODAL-COMPOUND-TRAP-MEM-RATIO",
            "RC-05-ROVER-SINGLE-ROOT-BACKEDGE-AND-CERT",
            "RC-06-MOUNTED-PRODUCTS-V2-MANIFEST-DRIFT",
            "RC-07-PEP420-NAMESPACE-SHADOWING-IN-LPT",
            "RC-08-OPTIONAL-FASTAPI-DEPENDENCY-SKIP",
        ):
            self.assertIn(expected_tag, tags)

    def test_03_modal_app_builder_and_parse_pytest_counts(self) -> None:
        p, f, e, s = m._parse_pytest_counts("==== 16 passed, 1 skipped in 2.10s ====")
        self.assertEqual((p, f, e, s), (16, 0, 0, 1))
        p2, f2, e2, s2 = m._parse_pytest_counts("==== 2 failed, 14 passed, 3 errors in 5.20s ====")
        self.assertEqual((p2, f2, e2, s2), (14, 2, 3, 0))
        bundle = m.build_modal_pytest_matrix_app()
        if bundle is not None:
            self.assertIn("pytest_worker", bundle)
            self.assertTrue(hasattr(bundle["pytest_worker"], "local"))

    def test_04_two_file_subset_parallel_matrix_execution(self) -> None:
        rep = m.run_modal_parallel_pytest_matrix(
            repo_root=REPO_ROOT,
            max_workers=2,
            timeout_sec=30,
            selected_files=[
                "tests/test_fc_vendi_ast_pr_radar.py",
                "tests/test_v630_g70_eg_residue_lev_dissent_sarif_router.py",
            ],
        )
        self.assertEqual(rep["actual_billed_cost_usd"], 0.0)
        self.assertEqual(rep["chr36_bytes"], 0)
        self.assertEqual(rep["summary_all_files"]["file_count"], 2)
        self.assertEqual(rep["summary_all_files"]["PASS"], 2)
        self.assertEqual(rep["summary_all_files"]["FAIL"], 0)
        self.assertEqual(len(rep["receipt_sha256"]), 64)


if __name__ == "__main__":
    unittest.main()
