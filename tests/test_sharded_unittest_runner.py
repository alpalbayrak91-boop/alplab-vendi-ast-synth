# SPDX-FileCopyrightText: 2026 AlpLab Research (gugilokan7@gmail.com)
# SPDX-License-Identifier: MIT
"""Unit tests for tools/sharded_unittest_runner.py (STRAT-96DCF3C26E)."""

from __future__ import annotations

import io
import json
import pathlib
import sys
import unittest
from contextlib import redirect_stdout

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
TOOLS_DIR = REPO_ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

import sharded_unittest_runner as runner  # noqa: E402


class TestShardedUnittestRunner(unittest.TestCase):
    def test_01_partition_groups_exact_coverage_no_duplicates(self) -> None:
        files = runner.discover_test_files()
        self.assertGreaterEqual(len(files), 105)
        groups = runner.partition_groups(files, group_size=3)
        flattened = [f for g in groups for f in g]
        self.assertEqual(flattened, files)
        self.assertEqual(len(set(flattened)), len(files))
        self.assertTrue(all(1 <= len(g) <= 3 for g in groups))
        with self.assertRaises(ValueError):
            runner.partition_groups(files, group_size=0)

    def test_02_isolated_three_file_target_group_15_of_15_pass(self) -> None:
        target = [
            "test_fifo_tabu_trap_vendi_ast_operator.py",
            "test_hensel_klein4_bitvec_vendi_ast_v80.py",
            "test_semantic_axis_vendi_ast_v81.py",
        ]
        summary = runner.run_file_group(target, preload_pkg=False, workers=1)
        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["total_run"], 15)
        self.assertEqual(summary["total_pass"], 15)
        self.assertEqual(summary["total_fail"], 0)
        self.assertEqual(summary["total_err"], 0)

    def test_03_fork_preloaded_parallel_matches_sequential(self) -> None:
        target = [
            "test_fifo_tabu_trap_vendi_ast_operator.py",
            "test_hensel_klein4_bitvec_vendi_ast_v80.py",
            "test_semantic_axis_vendi_ast_v81.py",
        ]
        summary = runner.run_file_group(target, preload_pkg=False, workers=3)
        self.assertEqual(summary["status"], "PASS")
        self.assertEqual(summary["total_run"], 15)
        self.assertEqual(summary["total_pass"], 15)
        self.assertEqual(len(summary["records"]), 3)

    def test_04_cli_list_groups_json_schema(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = runner.main(["--list-groups", "--group-size", "3"])
        self.assertEqual(rc, 0)
        data = json.loads(buf.getvalue())
        self.assertEqual(data["group_size"], 3)
        self.assertGreaterEqual(data["total_files"], 105)
        self.assertEqual(data["group_count"], (data["total_files"] + 2) // 3)

    def test_05_zero_chr36_and_spdx_hygiene(self) -> None:
        for rel in (
            "tools/sharded_unittest_runner.py",
            "tests/test_sharded_unittest_runner.py",
        ):
            raw = (REPO_ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"chr(36) found in {rel}")
            self.assertIn("SPDX-License-Identifier: MIT", raw.decode("utf-8"))


if __name__ == "__main__":
    unittest.main()
