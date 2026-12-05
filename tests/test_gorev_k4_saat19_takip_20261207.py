#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for GOREV-K4-SAAT19-TAKIP-20261207 (Formal-Conjectures PR Audit, Zarankiewicz 15x20/16x20, Bach OT)."""
from __future__ import annotations

import os
import sys
import unittest

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TOOLS_DIR = os.path.join(REPO_ROOT, "tools")
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

import bach_chorale_polyphonic_ot_vendi as bach_ot
import fc_is_gundem_02_pr_auditor as fc_audit
import zarankiewicz_15x20_16x20_extender as zar_ext


class TestGorevK4Saat19Takip20261207(unittest.TestCase):
    def test_fc_is_gundem_02_audit_and_patch_roundtrip(self) -> None:
        summary = fc_audit.summarize_audit(open_account_prs_on_upstream=12)
        self.assertEqual(summary["total_candidates_audited"], 13)
        self.assertEqual(summary["already_proved_on_main_count"], 1)
        self.assertEqual(summary["already_linked_on_main_count"], 1)
        self.assertEqual(summary["open_pr_collision_count"], 10)
        self.assertEqual(
            summary["eligible_single_file_pr_candidates"],
            ["EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty"],
        )
        self.assertEqual(
            summary["single_open_pr_discipline_gate"],
            "HOLD_SUBMISSION_UNTIL_EXISTING_OPEN_PRS_CLOSED",
        )
        sample_upstream = (
            "theorem harmonicNumDivisibleSet_two_small : True := by trivial\n\n"
            "/-- Every H_n with n >= 1 has odd reduced numerator. -/\n"
            "@[category textbook, AMS 11]\n"
            "theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = \u2205 := by\n"
            "  sorry\n"
        )
        ext_url = "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/blob/f55b7aa941b8/upstream_pr_formal_conjectures/FcEswarathasanLevineTwoEmpty.lean#L56"
        patch = fc_audit.build_exact_patch_against_upstream_lines(sample_upstream, ext_url)
        patched = fc_audit.apply_single_hunk_patch(sample_upstream, patch)
        self.assertIn("formal_proof using lean4 at", patched)
        self.assertIn(ext_url, patched)
        self.assertIn("theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = \u2205 := by", patched)

    def test_zarankiewicz_15x20_and_16x20_dual_k33_free(self) -> None:
        rep = zar_ext.build_frontier_report()
        w15 = rep["witness_15x20"]
        w16 = rep["witness_16x20"]
        self.assertEqual(w15["dims"], [15, 20])
        self.assertEqual(w15["ones"], 139)
        self.assertEqual(w15["kr"], 0)
        self.assertEqual(w15["kc"], 0)
        self.assertEqual(w15["afrasyab_deletion_ub"], 146)
        self.assertEqual(w15["roman_ub"], 150)
        self.assertEqual(rep["exact_1row_bnb_14x20_to_15x20"]["added_ones"], 8)

        self.assertEqual(w16["dims"], [16, 20])
        self.assertEqual(w16["ones"], 146)
        self.assertEqual(w16["kr"], 0)
        self.assertEqual(w16["kc"], 0)
        self.assertEqual(w16["afrasyab_deletion_ub"], 154)
        self.assertEqual(w16["roman_ub"], 160)

    def test_bach_chorale_polyphonic_ot_and_vendi(self) -> None:
        res = bach_ot.evaluate_bach_corpus()
        self.assertEqual(res["chorale_count"], 12)
        self.assertEqual(res["git_blob_sha_verified_count"], 12)
        self.assertGreaterEqual(res["total_4voice_salami_slices"], 950)
        self.assertGreaterEqual(res["harmonic_multiset_transitions"], 850)
        self.assertLess(res["birkhoff_4x_cemd_eq_dt4_max_abs_err"], 1e-12)
        self.assertAlmostEqual(res["pearson_vs_d_T4_min"]["CEMD_multiset"], 1.0, places=6)
        self.assertGreater(
            res["pearson_vs_d_SATB_mod12"]["CEMD_multiset"],
            res["pearson_vs_d_SATB_mod12"]["L2"],
        )
        self.assertGreater(
            res["pearson_vs_d_SATB_mod12"]["CEMD_multiset"],
            res["pearson_vs_d_SATB_mod12"]["CEMD_set_unweighted"],
        )
        cad_sig = res["counterpoint_cadential_signature"]
        self.assertGreater(cad_sig["cadential_to_interior_excess_ratio"], 3.0)
        cemd_prof = res["vendi_top64_profiles"]["CEMD"]
        self.assertFalse(cemd_prof["1.0"]["is_psd"])
        self.assertTrue(cemd_prof["2.0"]["is_psd"])
        self.assertTrue(res["vendi_top64_profiles"]["L1"]["1.0"]["is_psd"])

    def test_zero_dollar_and_spdx_headers_across_deliverables(self) -> None:
        rel_paths = [
            "tools/fc_is_gundem_02_pr_auditor.py",
            "tools/zarankiewicz_15x20_16x20_extender.py",
            "tools/bach_chorale_polyphonic_ot_vendi.py",
            "tests/test_gorev_k4_saat19_takip_20261207.py",
            "upstream_pr_formal_conjectures/FcEswarathasanLevineTwoEmpty.lean",
            "upstream_pr_formal_conjectures/0001-feat-Wikipedia-EswarathasanLevineConjecture-link-formal-proof.patch",
            "upstream_pr_formal_conjectures/IS_GUNDEM_02_UPSTREAM_AUDIT_20261205.json",
            "artifacts/bach_chorales_12_corpus.json",
            "artifacts/bach_chorale_polyphonic_ot_20261205.json",
            "artifacts/zarankiewicz_15x20_16x20_witnesses_20261205.json",
        ]
        for rp in rel_paths:
            full = os.path.join(REPO_ROOT, rp)
            with open(full, "r", encoding="utf-8") as f:
                txt = f.read()
            self.assertNotIn(chr(36), txt, f"Forbidden chr(36) found in {rp}")
            if rp.endswith((".py", ".lean")):
                head15 = "\n".join(txt.splitlines()[:15])
                self.assertIn("SPDX-License-Identifier: MIT", head15, f"Missing SPDX in {rp}")
        lean_full = os.path.join(REPO_ROOT, "upstream_pr_formal_conjectures/FcEswarathasanLevineTwoEmpty.lean")
        with open(lean_full, "r", encoding="utf-8") as fh:
            lean_lines = fh.read().splitlines()
        self.assertTrue(lean_lines[55].startswith("theorem harmonicNumDivisibleSet_two_empty"))


if __name__ == "__main__":
    unittest.main()
