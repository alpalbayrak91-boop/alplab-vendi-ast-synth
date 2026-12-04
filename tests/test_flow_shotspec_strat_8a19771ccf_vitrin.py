#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""CI-safe unit tests for STRAT-8A19771CCF zero-bot/CDP Flow ShotSpec Vitrin Uclusu & EYLEM-62017 receipt."""
from __future__ import annotations

import hashlib
import json
import pathlib
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
PKG_DIR = REPO_ROOT / "konu4_strat_8a19771ccf"
FLOW_DIR = PKG_DIR / "ws_google_flow_havuz"
SPEC_PATH = FLOW_DIR / "flow_shotspec_konu4_vitrin_uclusu_v1.json"
SEC_PATH = FLOW_DIR / "guvenlik_onayi_ve_kullanim_kaniti.json"
RECEIPT_PATH = PKG_DIR / "run_log_STRAT-8A19771CCF_eylem_62017.json"
FORBIDDEN_CHR36 = bytes([36])

WORKSPACE_ROOT = next(
    (
        cand
        for cand in (REPO_ROOT, REPO_ROOT.parent.parent)
        if (cand / "products_v2" / "manifest_v2_hardened_20261203.json").is_file()
    ),
    None,
)


class FlowShotSpecVitrinUclusuTests(unittest.TestCase):
    def test_zero_chr36_and_usd_policy(self) -> None:
        for fp in (SPEC_PATH, SEC_PATH, RECEIPT_PATH, pathlib.Path(__file__)):
            self.assertTrue(fp.is_file(), f"Missing file: {fp}")
            raw = fp.read_bytes()
            self.assertEqual(raw.count(FORBIDDEN_CHR36), 0, f"chr(36) found in {fp}")

        spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        sec = json.loads(SEC_PATH.read_text(encoding="utf-8"))
        receipt = json.loads(RECEIPT_PATH.read_text(encoding="utf-8"))

        self.assertEqual(spec["package_code"], "STRAT-8A19771CCF")
        self.assertEqual(spec["pool_id"], "GOOGLE_FLOW_HAVUZ")
        self.assertEqual(spec["currency"], "USD")
        self.assertEqual(spec["estimated_cost_usd"], 0.0)
        self.assertTrue(spec["policy"]["zero_bot_cdp"])
        self.assertTrue(spec["policy"]["official_ui_api_only"])
        self.assertTrue(sec["security_approval"]["zero_bot_cdp"])
        self.assertFalse(sec["usage_proof"]["live_web_render_executed"])
        self.assertEqual(
            sec["usage_proof"]["shot_spec_sha256"],
            hashlib.sha256(SPEC_PATH.read_bytes()).hexdigest(),
        )

        self.assertEqual(receipt["durum"], "KANITLI")
        self.assertEqual(receipt["paket_kodu"], "STRAT-8A19771CCF")
        self.assertTrue(receipt["segmented_execution"])
        self.assertTrue(receipt["hub_sandbox_python_120s"]["passed"])
        self.assertEqual(len(receipt["hub_sandbox_python_120s"]["segments"]), 3)
        self.assertEqual(receipt["pytest_full_suite"]["exit_code"], 0)
        self.assertEqual(receipt["pytest_full_suite"]["failed_count"], 0)
        self.assertGreaterEqual(receipt["pytest_full_suite"]["passed_count"], 160)

    def test_dialogue_pacing_strictly_2_5_wps(self) -> None:
        spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        target = spec["policy"]["dialogue_pacing_target_wps"]
        tol = spec["policy"]["dialogue_pacing_tolerance_wps"]
        self.assertEqual(len(spec["scenes"]), 6)
        for scene in spec["scenes"]:
            words = scene["dialogue_tr"].split()
            self.assertEqual(len(words), scene["word_count"])
            actual_wps = len(words) / float(scene["duration_sec"])
            self.assertLessEqual(abs(actual_wps - target), tol)
            self.assertAlmostEqual(actual_wps, scene["measured_wps"], places=4)

    def test_live_workspace_sha256_parity_when_mounted(self) -> None:
        if WORKSPACE_ROOT is None:
            self.skipTest("Standalone GitHub Actions CI without workspace products_v2")
        spec = json.loads(SPEC_PATH.read_text(encoding="utf-8"))
        for item in spec["verified_source_artifacts"]:
            fp = WORKSPACE_ROOT / item["path"]
            self.assertTrue(fp.is_file())
            raw = fp.read_bytes()
            self.assertEqual(len(raw), item["bytes"])
            self.assertEqual(hashlib.sha256(raw).hexdigest(), item["sha256"])
            self.assertEqual(raw.count(FORBIDDEN_CHR36), 0)

    def test_opsec_zero_host_path_leak_and_pytest_log_sha256_parity(self) -> None:
        forbidden_host_prefix = "/" + "home" + "/" + "alp"
        manifest_path = PKG_DIR / "sha256_parcali_kanit_manifest.json"
        log_path = PKG_DIR / "canli_pytest_parcali_cikti.log"
        for p in sorted(PKG_DIR.rglob("*")):
            if p.is_file() and "__pycache__" not in p.parts and not p.name.endswith(".pyc"):
                raw = p.read_bytes()
                self.assertEqual(raw.count(FORBIDDEN_CHR36), 0, f"chr(36) in {p.name}")
                txt = raw.decode("utf-8")
                self.assertNotIn(forbidden_host_prefix, txt, f"Host path leak in {p.name}")
        man = json.loads(manifest_path.read_text(encoding="utf-8"))
        log_raw = log_path.read_bytes()
        self.assertEqual(man["pytest_log_file"]["bytes"], len(log_raw))
        self.assertEqual(man["pytest_log_file"]["sha256"], hashlib.sha256(log_raw).hexdigest())


if __name__ == "__main__":
    unittest.main()
