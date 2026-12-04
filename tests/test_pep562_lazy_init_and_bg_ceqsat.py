# SPDX-License-Identifier: MIT
"""Regression tests for PEP 562 lazy __init__.py loading and BG-CEqSat artifacts."""
from __future__ import annotations

import importlib
from pathlib import Path
import subprocess
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_ROOT = REPO_ROOT / "src"


class TestPep562LazyInitAndBgCeqSat(unittest.TestCase):
    def test_cold_import_is_lazy_and_under_100ms(self) -> None:
        probe = (
            "import sys, time; "
            f"sys.path.insert(0, {str(SRC_ROOT)!r}); "
            "t0 = time.perf_counter(); "
            "import alplab_vendi_ast_synth as pkg; "
            "dt_ms = (time.perf_counter() - t0) * 1000.0; "
            "loaded = [k for k in sys.modules if k.startswith('alplab_vendi_ast_synth.')]; "
            "print(f'{dt_ms:.3f}|{len(loaded)}|{len(pkg.__all__)}')"
        )
        proc = subprocess.run(
            [sys.executable, "-c", probe],
            check=True,
            capture_output=True,
            text=True,
        )
        dt_str, loaded_str, all_str = proc.stdout.strip().split("|")
        self.assertLess(float(dt_str), 100.0, f"Cold import too slow: {dt_str} ms")
        self.assertEqual(int(loaded_str), 0, f"Eager submodules loaded: {loaded_str}")
        self.assertGreaterEqual(int(all_str), 50)

    def test_all_exports_resolve_and_unknown_raises(self) -> None:
        if str(SRC_ROOT) not in sys.path:
            sys.path.insert(0, str(SRC_ROOT))
        pkg = importlib.import_module("alplab_vendi_ast_synth")
        for sym in pkg.__all__:
            val = getattr(pkg, sym)
            self.assertIsNotNone(val)
        with self.assertRaises(AttributeError):
            _ = getattr(pkg, "nonexistent_pep562_symbol_xyz")

    def test_bg_ceqsat_runner_and_lean_hygiene(self) -> None:
        tool_path = REPO_ROOT / "tools" / "bg_ceqsat_confluence_v1.py"
        lean_path = REPO_ROOT / "formal" / "BitmaskContextualEqSatLiftingSoundness.lean"
        self.assertTrue(tool_path.is_file())
        self.assertTrue(lean_path.is_file())
        self.assertEqual(tool_path.read_bytes().count(36), 0)
        lean_bytes = lean_path.read_bytes()
        self.assertEqual(lean_bytes.count(36), 0)
        self.assertNotIn("sorry", lean_bytes.decode("utf-8").split())

        proc = subprocess.run(
            [sys.executable, str(tool_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        self.assertIn("bg=0/24", proc.stdout)
        self.assertIn("bg=316", proc.stdout)


if __name__ == "__main__":
    unittest.main()
