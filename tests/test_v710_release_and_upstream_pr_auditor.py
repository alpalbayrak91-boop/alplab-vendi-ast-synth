# SPDX-License-Identifier: MIT
"""Unit tests for v7.1.0 release hygiene and extraction-gym upstream PR auditor."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth.v710_release_and_upstream_pr_auditor import (
    BOX4_CERTIFIED_OPTIMUM,
    BOX4_CROSS_CONE_CONFLICT_DELTA,
    BOX4_LAGRANGIAN_LB35,
    BOX4_LAGRANGIAN_LB49,
    CANONICAL_V710_BENCHMARKS,
    audit_v710_repository_release,
    verify_v710_benchmark_table,
)


class TestV710ReleaseAndUpstreamPrAuditor(unittest.TestCase):
    def test_canonical_10_dataset_zero_gap_table(self) -> None:
        summary = verify_v710_benchmark_table()
        self.assertEqual(summary["dataset_count"], 10)
        self.assertEqual(summary["zero_gap_count"], 10)
        self.assertEqual(summary["strict_wins_vs_greedy_dag"], 5)
        self.assertEqual(summary["total_faster_greedy_dag_cost"], 32318)
        self.assertEqual(summary["total_tw4_dp_primal_cost"], 31005)
        self.assertEqual(summary["total_certified_dual_lb"], 31005)
        self.assertEqual(summary["total_cost_reduction_vs_greedy_dag"], 1313)

    def test_box4_lagrangian_shared_bus_identity(self) -> None:
        self.assertEqual(BOX4_LAGRANGIAN_LB35 + BOX4_LAGRANGIAN_LB49, 1598)
        self.assertEqual(
            BOX4_LAGRANGIAN_LB35 + BOX4_LAGRANGIAN_LB49 + BOX4_CROSS_CONE_CONFLICT_DELTA,
            BOX4_CERTIFIED_OPTIMUM,
        )
        self.assertEqual(BOX4_CERTIFIED_OPTIMUM, 1635)

    def test_repository_release_hygiene_and_pr_spec(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        report = audit_v710_repository_release(repo_root)
        self.assertEqual(report["version"], "7.1.0")
        self.assertTrue(report["grant_text_free"])
        self.assertEqual(report["chr36_count"], 0)
        self.assertEqual(len(report["rust_sha256"]), 64)
        self.assertEqual(len(report["patch_sha256"]), 64)
        self.assertEqual(len(report["pr_spec_sha256"]), 64)
        self.assertEqual(len(CANONICAL_V710_BENCHMARKS), 10)


if __name__ == "__main__":
    unittest.main()
