# SPDX-License-Identifier: MIT
"""Unit tests for `tools/lean_on_kontrol.py` pre-flight verifier."""
from __future__ import annotations

import importlib.util
import json
import pathlib
import sys
import tempfile
import unittest


def _load_lean_on_kontrol():
    root = pathlib.Path(__file__).resolve().parents[1]
    candidates = [
        root / "tools" / "lean_on_kontrol.py",
        root / "src" / "alplab_vendi_ast_synth" / "lean_on_kontrol.py",
    ]
    for cand in candidates:
        if cand.is_file():
            spec = importlib.util.spec_from_file_location("lean_on_kontrol", cand)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            spec.loader.exec_module(mod)
            return mod, cand
    raise FileNotFoundError("lean_on_kontrol.py not found.")


_MOD, _MOD_PATH = _load_lean_on_kontrol()


class TestLeanOnKontrol(unittest.TestCase):
    def test_01_live_ready_lean_lake_and_mcp(self) -> None:
        res = _MOD.run_preflight(
            quota_pct=40.0,
            mcp_tools=[
                "custom_mcp__x:alplab_oku_kapi",
                "custom_mcp__x:alplab_yaz_kapi",
                "custom_mcp__x:hub_sandbox_lean",
                "custom_mcp__x:hub_sandbox_python",
            ],
            paket_kodu="STRAT-ED52289B7D",
            current_status="RAPORDA_KALDI",
        )
        if res["lean_version"] and res["lake_version"]:
            self.assertEqual(res["status"], "DOGRULANMIS")
            self.assertIsNone(res["alp_tek_satir_bildirim"])
        self.assertTrue(res["mcp_tools_ready"])
        self.assertEqual(res["mcp_missing_required"], [])
        self.assertTrue(res["raporda_kaldi_korundu_mu"])
        self.assertEqual(len(str(res["receipt_sha256"])), 64)

    def test_02_zero_quota_replaces_raporda_kaldi_with_kota_bekliyor(self) -> None:
        res = _MOD.run_preflight(
            quota_pct=0.0,
            paket_kodu="KIMI-AA257E2BF9",
            current_status="RAPORDA_KALDI",
        )
        self.assertEqual(res["status"], "KOTA_BEKLIYOR")
        self.assertNotEqual(res["status"], "RAPORDA_KALDI")
        notice = str(res["alp_tek_satir_bildirim"])
        self.assertIn("ALP_BILDIRIM [KOTA_BEKLIYOR]:", notice)
        self.assertIn("onceki_durum=RAPORDA_KALDI->KOTA_BEKLIYOR", notice)
        self.assertIn("USD", notice)
        self.assertEqual(notice.count("\n"), 0)

    def test_03_missing_mcp_tools_triggers_kota_bekliyor(self) -> None:
        res = _MOD.run_preflight(
            quota_pct=55.0,
            mcp_tools=["alplab_oku_kapi"],
            paket_kodu="STRAT-ED52289B7D",
            current_status="RAPORDA_KALDI",
        )
        self.assertEqual(res["status"], "KOTA_BEKLIYOR")
        self.assertFalse(res["mcp_tools_ready"])
        self.assertIn("alplab_yaz_kapi/alplab_islem", res["mcp_missing_required"])
        self.assertIn("hub_sandbox_lean", res["mcp_missing_required"])

    def test_04_alias_mcp_names_and_state_file_persist(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_file = pathlib.Path(td) / "preflight_receipt.json"
            rc = _MOD.main(
                [
                    "--paket-kodu",
                    "KIMI-AA257E2BF9",
                    "--current-status",
                    "RAPORDA_KALDI",
                    "--quota-pct",
                    "0",
                    "--mcp-tools",
                    "alplab_oku,alplab_islem,hub_sandbox_lean,hub_sandbox_python",
                    "--state-out",
                    str(out_file),
                ]
            )
            self.assertEqual(rc, 0)
            saved = json.loads(out_file.read_text(encoding="utf-8"))
            self.assertEqual(saved["status"], "KOTA_BEKLIYOR")
            self.assertTrue(saved["mcp_tools_ready"])
            self.assertEqual(saved["previous_status"], "RAPORDA_KALDI")

    def test_05_kural3_zero_dollar_sign(self) -> None:
        self.assertEqual(_MOD_PATH.read_text(encoding="utf-8").count(chr(36)), 0)
        self.assertEqual(pathlib.Path(__file__).read_text(encoding="utf-8").count(chr(36)), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
