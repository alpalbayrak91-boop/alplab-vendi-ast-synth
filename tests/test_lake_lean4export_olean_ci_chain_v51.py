# SPDX-License-Identifier: MIT
"""Unit and adversarial tests for the chained LakeComparator v5.1 + Lean4Export + OleanMmap CI gate."""

from __future__ import annotations

import json
import pathlib
import tempfile
import unittest

from alplab_vendi_ast_synth.lake_lean4export_olean_ci_chain_v51 import (
    COST_BUDGET_USD,
    audit_formal_lean_zero_sorry_v51,
    audit_workflow_zero_cost_policy_v51,
    main,
    run_lake_lean4export_olean_ci_chain_v51,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestLakeLean4ExportOleanCiChainV51(unittest.TestCase):
    def test_full_chain_passes_on_live_repo(self) -> None:
        result = run_lake_lean4export_olean_ci_chain_v51(repo_root=REPO_ROOT)
        self.assertTrue(result["all_passed"], result)
        self.assertEqual(result["sorry_ax_count"], 0)
        self.assertEqual(result["estimated_cost_usd"], COST_BUDGET_USD)
        self.assertEqual(result["cost_budget_usd"], 0.0)
        self.assertEqual(result["failures"], [])
        self.assertEqual(len(result["receipt_sha256"]), 64)

        stages = result["stages"]
        self.assertTrue(stages["stage1_lake_comparator_v51"]["passed"])
        self.assertEqual(stages["stage1_lake_comparator_v51"]["v51_caught"], 20)
        self.assertEqual(stages["stage1_lake_comparator_v51"]["v51_recall_bps"], 10000)
        self.assertGreaterEqual(
            stages["stage1_lake_comparator_v51"]["formal_zero_sorry_audit"]["files_scanned"],
            1,
        )
        self.assertTrue(stages["stage2_lean4export_ndjson_and_susz"]["passed"])
        self.assertTrue(stages["stage3_olean_mmap_v51"]["passed"])
        self.assertTrue(stages["stage4_zero_cost_and_hygiene_guard"]["passed"])
        self.assertEqual(
            stages["stage4_zero_cost_and_hygiene_guard"]["self_chr36_bytes"], 0
        )

    def test_formal_audit_rejects_sorry_and_trust_escapes_but_ignores_comments(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            formal_dir = pathlib.Path(tmp)
            (formal_dir / "Clean.lean").write_text(
                "-- sorryAx in comment must not trigger\n"
                "def label : String := \"sorry and admit inside string\"\n"
                "theorem ok : 1 + 1 = 2 := rfl\n",
                encoding="utf-8",
            )
            clean_res = audit_formal_lean_zero_sorry_v51(formal_dir)
            self.assertTrue(clean_res["passed"], clean_res)
            self.assertEqual(clean_res["sorry_ax_count"], 0)

            (formal_dir / "InjectedSorry.lean").write_text(
                "theorem bad1 : False := sorryAx False false\n"
                "theorem bad2 : True := by sorry\n"
                "theorem bad3 : True := by admit\n"
                "theorem bad4 : 1 = 1 := by native_decide\n",
                encoding="utf-8",
            )
            bad_res = audit_formal_lean_zero_sorry_v51(formal_dir)
            self.assertFalse(bad_res["passed"])
            self.assertEqual(bad_res["sorry_ax_count"], 3)
            self.assertEqual(bad_res["trust_escape_count"], 1)
            codes = {v["code"] for v in bad_res["violations"]}
            self.assertIn("SORRY_AX_DETECTED", codes)
            self.assertIn("COMPILER_TRUST_ESCAPE", codes)

    def test_formal_audit_rejects_custom_axiom_and_chr36(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            formal_dir = pathlib.Path(tmp)
            bad_char = chr(36)
            (formal_dir / "CustomAxiom.lean").write_text(
                "axiom custom_escape : False\n"
                f"def op_use : Nat := id {bad_char} 1\n",
                encoding="utf-8",
            )
            res = audit_formal_lean_zero_sorry_v51(formal_dir)
            self.assertFalse(res["passed"])
            self.assertEqual(res["custom_axiom_count"], 1)
            self.assertEqual(res["chr36_violation_count"], 1)

    def test_workflow_policy_rejects_paid_runner_missing_timeout_and_chr36(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            wf_paid = pathlib.Path(tmp) / "paid.yml"
            wf_paid.write_text(
                "name: Paid\n"
                "permissions:\n"
                "  contents: write\n"
                "jobs:\n"
                "  build:\n"
                "    runs-on: macos-14\n"
                "    steps:\n"
                "      - run: echo ok\n",
                encoding="utf-8",
            )
            res_paid = audit_workflow_zero_cost_policy_v51(wf_paid)
            self.assertFalse(res_paid["passed"])
            self.assertIsNone(res_paid["estimated_cost_usd"])
            codes = {v["code"] for v in res_paid["violations"]}
            self.assertIn("NON_FREE_OR_UNAPPROVED_RUNNER", codes)
            self.assertIn("MISSING_TIMEOUT_MINUTES", codes)
            self.assertIn("EXCESSIVE_WORKFLOW_PERMISSION", codes)

            wf_chr36 = pathlib.Path(tmp) / "chr36.yml"
            bad_char = chr(36)
            wf_chr36.write_text(
                "name: Hygiene\n"
                "permissions:\n"
                "  contents: read\n"
                "jobs:\n"
                "  build:\n"
                "    runs-on: ubuntu-latest\n"
                "    timeout-minutes: 5\n"
                "    steps:\n"
                f"      - run: echo {bad_char}HOME\n",
                encoding="utf-8",
            )
            res_chr36 = audit_workflow_zero_cost_policy_v51(wf_chr36)
            self.assertFalse(res_chr36["passed"])
            self.assertEqual(res_chr36["chr36_bytes"], 1)

    def test_cli_main_returns_zero_and_writes_receipt_json(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            out_json = pathlib.Path(tmp) / "chain_receipt.json"
            exit_code = main(
                ["--repo-root", str(REPO_ROOT), "--json-out", str(out_json)]
            )
            self.assertEqual(exit_code, 0)
            self.assertTrue(out_json.exists())
            parsed = json.loads(out_json.read_text(encoding="utf-8"))
            self.assertTrue(parsed["all_passed"])
            self.assertEqual(parsed["sorry_ax_count"], 0)
            self.assertEqual(parsed["estimated_cost_usd"], 0.0)


if __name__ == "__main__":
    unittest.main()
