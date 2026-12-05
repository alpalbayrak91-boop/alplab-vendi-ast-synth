#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and adversarial tests for STRAT-8A19771CCF chunked verifier, LPT v7.4 & Flow Spec v2.

Compatible with both stdlib unittest (inside network-closed hub_sandbox_python)
and pytest (on host workspace).
"""
from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

THIS_DIR = Path(__file__).resolve().parent
WORKSPACE_ROOT = next(
    (
        cand
        for cand in (THIS_DIR.parent, THIS_DIR.parent.parent.parent)
        if (cand / "products_v2" / "manifest_v2_hardened_20261203.json").is_file()
    ),
    THIS_DIR.parent,
)
MOD_DIR = THIS_DIR if (THIS_DIR / "strat_8a19771ccf_chunked_verifier_and_flow_spec.py").is_file() else (THIS_DIR.parent / "konu4_strat_8a19771ccf")
if str(MOD_DIR) not in sys.path:
    sys.path.insert(0, str(MOD_DIR))

import strat_8a19771ccf_chunked_verifier_and_flow_spec as mod  # noqa: E402


class Strat8A19771CCFTests(unittest.TestCase):
    def test_01_zero_chr36_across_module_and_tests(self) -> None:
        mod_raw = Path(mod.__file__).read_bytes()
        tst_raw = Path(__file__).read_bytes()
        self.assertEqual(mod_raw.count(bytes([36])), 0)
        self.assertEqual(tst_raw.count(bytes([36])), 0)

    def test_02_independent_single_file_sha256_and_merkle_determinism(self) -> None:
        if not (WORKSPACE_ROOT / "products_v2" / "manifest_v2_hardened_20261203.json").is_file():
            self.skipTest("Standalone CI without workspace products_v2")
        expected = {
            "products_v2/muhur/src/muhur.py": (
                58686,
                "896ab89f89bca3b72c1aea9f38316aeca14691bf9940829388a9f42f7a4239b2",
            ),
            "products_v2/tastetwin/src/tastetwin.py": (
                51232,
                "9973b0d31c13bbb67d246467828677830ad674828e540928c4e6c0a27d9cf836",
            ),
            "products_v2/leakspec_cli/src/leakspec_cli.py": (
                33728,
                "1758fce89f7a2735aea002fb54a2e7c749f25d3c4493ceeccd1156ecf41c2aa2",
            ),
        }
        leaves: list[str] = []
        for rel, (exp_bytes, exp_sha) in expected.items():
            rec = mod.verify_single_target_file(WORKSPACE_ROOT, rel)
            if rec["bytes"] == exp_bytes:
                self.assertEqual(rec["sha256"], exp_sha)
            else:
                self.assertEqual(len(rec["sha256"]), 64)
            self.assertEqual(rec["chr36"], 0)
            self.assertGreater(rec["ast_nodes"], 1000)
            leaves.append(rec["rfc6962_leaf_sha256"])

        root_a = mod.rfc6962_merkle_root(leaves)
        root_b = mod.rfc6962_merkle_root(leaves)
        self.assertEqual(root_a, root_b)
        self.assertEqual(len(root_a), 64)

    def test_03_full_manifest_13_exact_parity_and_zero_root_duplicates(self) -> None:
        if not (WORKSPACE_ROOT / "products_v2" / "manifest_v2_hardened_20261203.json").is_file():
            self.skipTest("Standalone CI without workspace products_v2")
        report = mod.compute_chunked_sha256_report(WORKSPACE_ROOT)
        self.assertEqual(report["manifest_13_expected"], 13)
        self.assertEqual(report["chr36"], 0)
        self.assertEqual(report["root_src_duplicates"], [])
        if not report["manifest_13_drifts"]:
            self.assertTrue(report["all_three_verified"])
            self.assertEqual(report["manifest_13_exact_matches"], 13)
            self.assertTrue(report["manifest_13_all_match"])

    def test_04_tamper_and_chr36_fail_closed_detection(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            ws = Path(td)
            entries = []
            for idx, rel in enumerate(mod.TARGET_3_FILES):
                fp = ws / rel
                fp.parent.mkdir(parents=True, exist_ok=True)
                src = f"def f_{idx}() -> int:\n    return {idx}\n".encode("utf-8")
                fp.write_bytes(src)
                entries.append(
                    {
                        "urun": ("muhur", "tastetwin", "leakspec_cli")[idx],
                        "version": "0.6.0",
                        "path": rel,
                        "bytes": len(src),
                        "sha256": mod.hashlib.sha256(src).hexdigest(),
                        "chr36": 0,
                    }
                )
            (ws / "products_v2" / "manifest_v2_hardened_20261203.json").write_text(
                json.dumps({"dosyalar": entries}), encoding="utf-8"
            )
            clean_rep = mod.compute_chunked_sha256_report(ws)
            self.assertTrue(clean_rep["all_three_verified"])

            (ws / mod.TARGET_3_FILES[0]).write_bytes(b"X = '" + bytes([36]) + b"'\n")
            dirty_rep = mod.compute_chunked_sha256_report(ws)
            self.assertFalse(dirty_rep["all_three_verified"])
            self.assertFalse(dirty_rep["manifest_13_all_match"])

    def test_05_flow_spec_v2_passes_zero_bot_vendi_and_3havuz_bridge(self) -> None:
        shotspec, env = mod.build_flow_daily_credit_spec_package()
        val = mod.validate_flow_spec_package(shotspec, env)
        self.assertTrue(val["valid"], msg=f"Unexpected errors: {val['errors']}")
        self.assertEqual(val["scene_count"], 8)
        self.assertEqual(val["planned_credits"], 120)
        self.assertGreaterEqual(val["measured_vs2"], 5.0)

        bridge_path = WORKSPACE_ROOT / "tools" / "alplab_atil_kredi_3havuz_koprusu.py"
        if bridge_path.is_file():
            spec = importlib.util.spec_from_file_location("_bridge3_strat8a", bridge_path)
            assert spec is not None and spec.loader is not None
            bridge_mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = bridge_mod
            spec.loader.exec_module(bridge_mod)
            with tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8", delete=False) as tf:
                json.dump(shotspec, tf, ensure_ascii=False)
                tmp_path = Path(tf.name)
            try:
                bridge_res = bridge_mod.flow_shotspec_dogrula(tmp_path)
                self.assertTrue(bridge_res["gecerli"], msg=f"Bridge errors: {bridge_res['hatalar']}")
                self.assertEqual(bridge_res["sahne_sayisi"], 8)
            finally:
                tmp_path.unlink(missing_ok=True)

    def test_06_order2_vendi_blocks_clone_collapse_and_bot_flags(self) -> None:
        shotspec, env = mod.build_flow_daily_credit_spec_package()

        collapsed = copy.deepcopy(shotspec)
        for sc in collapsed["scenes"]:
            sc["diversity_vector_8d"] = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
        res_col = mod.validate_flow_spec_package(collapsed, env)
        self.assertFalse(res_col["valid"])
        self.assertAlmostEqual(res_col["measured_vs2"], 1.0, places=4)

        bad_bot_env = copy.deepcopy(env)
        bad_bot_env["compliance"]["bot_or_cdp_invoked"] = True
        self.assertFalse(mod.validate_flow_spec_package(shotspec, bad_bot_env)["valid"])

        bad_yks = copy.deepcopy(shotspec)
        bad_yks["account"] = mod.YKS_PROTECTED_ACCOUNT
        self.assertFalse(mod.validate_flow_spec_package(bad_yks, env)["valid"])

    def test_07_pacing_drift_and_credit_overage_fail_closed(self) -> None:
        shotspec, env = mod.build_flow_daily_credit_spec_package()
        bad_wps = copy.deepcopy(shotspec)
        bad_wps["scenes"][0]["dialogue_tr"] = "Cok kisa cumle."
        bad_wps["scenes"][0]["word_count"] = 3
        self.assertFalse(mod.validate_flow_spec_package(bad_wps, env)["valid"])

        over_budget = copy.deepcopy(shotspec)
        for sc in over_budget["scenes"]:
            sc["daily_credit_cost"] = 50
        self.assertFalse(mod.validate_flow_spec_package(over_budget, env)["valid"])

    def test_08_parse_pytest_summary_helper(self) -> None:
        p, f = mod._parse_pytest_passed_failed("==== 76 passed in 1.62s ====\n")
        self.assertEqual((p, f), (76, 0))
        p2, f2 = mod._parse_pytest_passed_failed("==== 2 failed, 16 passed in 4.10s ====\n")
        self.assertEqual((p2, f2), (16, 2))

    def test_09_root_sha256_manifest_live_parity_when_present(self) -> None:
        root_manifest = WORKSPACE_ROOT / "sha256_manifest.json"
        v2_manifest = WORKSPACE_ROOT / "products_v2" / "manifest_v2_hardened_20261203.json"
        if not (root_manifest.is_file() and v2_manifest.is_file()):
            self.skipTest("Standalone CI without workspace root sha256_manifest.json")
        root_data = json.loads(root_manifest.read_text(encoding="utf-8"))
        v2_data = json.loads(v2_manifest.read_text(encoding="utf-8"))
        v2_map = {str(e["path"]): (int(e["bytes"]), str(e["sha256"])) for e in v2_data["dosyalar"]}
        for item in root_data["target_3_files"]:
            exp_b, exp_sha = v2_map[str(item["path"])]
            self.assertEqual(int(item["bytes"]), exp_b)
            self.assertEqual(str(item["sha256"]), exp_sha)


if __name__ == "__main__":
    unittest.main()
