#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Regression & packaging tests for the proofgate-live-tvg-sarif console entrypoint (EYLEM-489-12020750)."""
from __future__ import annotations

import importlib
import io
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from contextlib import redirect_stdout

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import proofgate_live_tvg_sarif_router as pkg_router  # noqa: E402


class TestProofGateLiveTvgSarifCliEntrypoint(unittest.TestCase):
    def test_01_pyproject_toml_registers_proofgate_live_tvg_sarif(self) -> None:
        pyproj_path = REPO_ROOT / "pyproject.toml"
        raw_bytes = pyproj_path.read_bytes()
        self.assertEqual(raw_bytes.count(36), 0)
        data = tomllib.loads(raw_bytes.decode("utf-8"))
        scripts = data.get("project", {}).get("scripts", {})
        self.assertIn("proofgate-live-tvg-sarif", scripts)
        spec = scripts["proofgate-live-tvg-sarif"]
        self.assertEqual(
            spec,
            "alplab_vendi_ast_synth.proofgate_live_tvg_sarif_router:main_cli_tvg_live",
        )
        mod_name, attr_name = spec.split(":", 1)
        mod = importlib.import_module(mod_name)
        fn = getattr(mod, attr_name)
        self.assertTrue(callable(fn))

    def test_02_zero_arg_default_showcase_corpus_runs_cleanly(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            j_out = td_p / "default_verdict.json"
            s_out = td_p / "default_verdict.sarif"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = pkg_router.main_cli_tvg_live(
                    [
                        "--policy-profile",
                        "v622_conformal_alpha005",
                        "--json-out",
                        str(j_out),
                        "--sarif-out",
                        str(s_out),
                    ]
                )
            self.assertEqual(rc, 0)
            self.assertTrue(j_out.is_file())
            self.assertTrue(s_out.is_file())
            verdict = json.loads(j_out.read_text(encoding="utf-8"))
            sarif = json.loads(s_out.read_text(encoding="utf-8"))
            self.assertEqual(verdict["policy_profile"], "v622_conformal_alpha005")
            self.assertEqual(sarif["version"], "2.1.0")
            self.assertEqual(j_out.read_bytes().count(36), 0)
            self.assertEqual(s_out.read_bytes().count(36), 0)

    def test_03_engine_v30_and_py_files_audit_and_wheel_fallback(self) -> None:
        sample_lines = [
            "def op_alpha(xs):",
            "    return sum(x * x for x in xs)",
            "",
            "def op_beta(mapping):",
            "    return {v: k for k, v in mapping.items()}",
            "",
            "def op_gamma(n):",
            "    acc = 1",
            "    for k in range(2, n + 1):",
            "        acc *= k",
            "    return acc",
            "",
        ]
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            sample_py = td_p / "sample_ops.py"
            sample_py.write_text("\n".join(sample_lines), encoding="utf-8")
            j_out = td_p / "v30_verdict.json"
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = pkg_router.main_cli_tvg_live(
                    ["--engine", "v30", "--py-files", str(sample_py), "--json-out", str(j_out)]
                )
            self.assertEqual(rc, 0)
            verdict = json.loads(j_out.read_text(encoding="utf-8"))
            self.assertEqual(verdict["engine"], "v30")
            self.assertEqual(len(verdict["attributions"]), 3)

            saved_cache = dict(pkg_router._MOD_CACHE)
            try:
                pkg_router._MOD_CACHE.clear()
                for fname, expected_pkg in pkg_router._PACKAGED_FALLBACK_MODULES.items():
                    mod = importlib.import_module(expected_pkg)
                    self.assertIsNotNone(mod, msg=f"Missing packaged fallback for {fname}")
            finally:
                pkg_router._MOD_CACHE.update(saved_cache)

    def test_04_installed_console_script_or_module_runs_outside_repo_cwd(self) -> None:
        cli_bin = shutil.which("proofgate-live-tvg-sarif")
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            j_out = td_p / "cwd_isolated.json"
            s_out = td_p / "cwd_isolated.sarif"
            if cli_bin is not None:
                cmd = [
                    cli_bin,
                    "--policy-profile",
                    "v622_loco_cv_cstrong",
                    "--json-out",
                    str(j_out),
                    "--sarif-out",
                    str(s_out),
                ]
                env = None
            else:
                cmd = [
                    sys.executable,
                    "-m",
                    "alplab_vendi_ast_synth.proofgate_live_tvg_sarif_router",
                    "--policy-profile",
                    "v622_loco_cv_cstrong",
                    "--json-out",
                    str(j_out),
                    "--sarif-out",
                    str(s_out),
                ]
                env = dict(os.environ)
                env["PYTHONPATH"] = str(SRC_DIR)
            proc = subprocess.run(cmd, cwd=str(td_p), env=env, capture_output=True, text=True, check=False)
            self.assertEqual(proc.returncode, 0, msg=f"STDERR: {proc.stderr}")
            self.assertTrue(j_out.is_file())
            self.assertTrue(s_out.is_file())
            doc = json.loads(j_out.read_text(encoding="utf-8"))
            self.assertEqual(doc["policy_profile"], "v622_loco_cv_cstrong")

    def test_05_kural3_and_spdx_headers_on_new_files(self) -> None:
        paths = [
            REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "proofgate_live_tvg_sarif_router.py",
            REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "_tvg_v30_triadic_iai_vendi_gap_gate.py",
            REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "_tvg_v31_psd_sn_pep634_gate.py",
            REPO_ROOT / "vitrin" / "proofgate_triadic_iai_vendi_gap_gate.py",
            pathlib.Path(__file__).resolve(),
        ]
        for p in paths:
            self.assertTrue(p.is_file(), msg=f"Missing {p}")
            b = p.read_bytes()
            self.assertEqual(b.count(36), 0, msg=f"ASCII-36 violation in {p}")
            head = "\n".join(b.decode("utf-8").splitlines()[:10])
            self.assertIn("SPDX-License-Identifier: MIT", head, msg=f"Missing SPDX header in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
