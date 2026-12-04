# SPDX-License-Identifier: MIT
import importlib
import pathlib
import subprocess
import sys
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestPep562LazyInitAndBgCeqsat(unittest.TestCase):
    def test_01_cold_import_is_lazy_and_fast(self) -> None:
        probe = (
            "import time, sys; "
            "t0 = time.perf_counter(); "
            "import alplab_vendi_ast_synth as pkg; "
            "dt_ms = (time.perf_counter() - t0) * 1000.0; "
            "loaded = [m for m in sys.modules if m.startswith('alplab_vendi_ast_synth')]; "
            "assert len(loaded) == 1, loaded; "
            "assert pkg.__version__ == '7.3.0'; "
            "print(f'{dt_ms:.2f}')"
        )
        res = subprocess.run(
            [sys.executable, "-c", probe],
            cwd=str(REPO_ROOT),
            env={"PYTHONPATH": str(REPO_ROOT / "src")},
            capture_output=True,
            text=True,
            check=True,
        )
        dt_ms = float(res.stdout.strip())
        self.assertLess(dt_ms, 100.0, f"Cold import took {dt_ms:.2f} ms >= 100 ms")

    def test_02_all_lazy_exports_resolve_and_unknown_raises(self) -> None:
        import alplab_vendi_ast_synth as pkg
        for sym in pkg.__all__:
            val = getattr(pkg, sym)
            self.assertIsNotNone(val)
        self.assertIn("largest_pow2_lt", dir(pkg))
        with self.assertRaises(AttributeError):
            _ = getattr(pkg, "nonexistent_symbol_pep562_probe")

    def test_03_bg_ceqsat_confluence_zero_escapes(self) -> None:
        script = REPO_ROOT / "tools" / "bg_ceqsat_confluence_v1.py"
        self.assertTrue(script.is_file())
        res = subprocess.run(
            [sys.executable, str(script)],
            cwd=str(REPO_ROOT),
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn("cases=24 sem_checks=2880", res.stdout)
        self.assertIn("bg=0/24", res.stdout)
        self.assertIn("bg=316", res.stdout)

    def test_04_lean_soundness_file_exists_and_zero_chr36(self) -> None:
        lean_path = REPO_ROOT / "formal" / "BitmaskContextualEqSatLiftingSoundness.lean"
        self.assertTrue(lean_path.is_file())
        for p in (
            REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "__init__.py",
            REPO_ROOT / "tools" / "bg_ceqsat_confluence_v1.py",
            lean_path,
        ):
            self.assertEqual(p.read_bytes().count(36), 0, str(p))


if __name__ == "__main__":
    unittest.main()
