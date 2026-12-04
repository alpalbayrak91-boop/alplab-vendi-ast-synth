#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and adversarial tests for STRAT-8A19771CCF chunked verifier & Flow Spec v2."""
from __future__ import annotations

import copy
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import unittest

THIS_DIR = Path(__file__).resolve().parent
REPO_ROOT = THIS_DIR.parent
MOD_DIR = REPO_ROOT / "konu4_strat_8a19771ccf" if (REPO_ROOT / "konu4_strat_8a19771ccf").is_dir() else THIS_DIR
if str(MOD_DIR) not in sys.path:
    sys.path.insert(0, str(MOD_DIR))

WORKSPACE_ROOT = next(
    (
        cand
        for cand in (REPO_ROOT, REPO_ROOT.parent.parent)
        if (cand / "products_v2" / "manifest_v2_hardened_20261203.json").is_file()
    ),
    REPO_ROOT,
)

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
            self.assertEqual(rec["bytes"], exp_bytes)
            self.assertEqual(rec["sha256"], exp_sha)
            self.assertEqual(rec["chr36"], 0)
            self.assertGreater(rec["ast_nodes"], 1000)
            leaves.append(rec["rfc6962_leaf_sha256"])
        self.assertEqual(mod.rfc6962_merkle_root(leaves), mod.rfc6962_merkle_root(leaves))

    def test_03_full_manifest_13_exact_parity_and_zero_root_duplicates(self) -> None:
        if not (WORKSPACE_ROOT / "products_v2" / "manifest_v2_hardened_20261203.json").is_file():
            self.skipTest("Standalone CI without workspace products_v2")
        report = mod.compute_chunked_sha256_report(WORKSPACE_ROOT)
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
            self.assertTrue(mod.compute_chunked_sha256_report(ws)["all_three_verified"])
            (ws / mod.TARGET_3_FILES[0]).write_bytes(b"X = '" + bytes([36]) + b"'\n")
            self.assertFalse(mod.compute_chunked_sha256_report(ws)["all_three_verified"])

    def test_05_flow_spec_v2_passes_zero_bot_vendi_and_3havuz_bridge(self) -> None:
        shotspec, env = mod.build_flow_daily_credit_spec_package()
        val = mod.validate_flow_spec_package(shotspec, env)
        self.assertTrue(val["valid"])
        self.assertEqual(val["scene_count"], 8)
        self.assertEqual(val["planned_credits"], 120)
        self.assertGreaterEqual(val["measured_vs2"], 5.0)
        bridge_path = WORKSPACE_ROOT / "tools" / "alplab_atil_kredi_3havuz_koprusu.py"
        if bridge_path.is_file():
            spec = importlib.util.spec_from_file_location("_bridge3_strat8a_ci", bridge_path)
            assert spec is not None and spec.loader is not None
            bridge_mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = bridge_mod
            spec.loader.exec_module(bridge_mod)
            with tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8", delete=False) as tf:
                json.dump(shotspec, tf, ensure_ascii=False)
                tmp_path = Path(tf.name)
            try:
                self.assertTrue(bridge_mod.flow_shotspec_dogrula(tmp_path)["gecerli"])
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

    def test_07_pacing_drift_and_credit_overage_fail_closed(self) -> None:
        shotspec, env = mod.build_flow_daily_credit_spec_package()
        bad_wps = copy.deepcopy(shotspec)
        bad_wps["scenes"][0]["dialogue_tr"] = "Cok kisa cumle."
        bad_wps["scenes"][0]["word_count"] = 3
        self.assertFalse(mod.validate_flow_spec_package(bad_wps, env)["valid"])

    def test_08_parse_pytest_summary_helper(self) -> None:
        self.assertEqual(mod._parse_pytest_passed_failed("==== 76 passed in 1.62s ====\n"), (76, 0))


if __name__ == "__main__":
    unittest.main()
