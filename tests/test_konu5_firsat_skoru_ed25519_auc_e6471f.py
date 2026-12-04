# SPDX-License-Identifier: MIT
"""Discoverable CI test suite for Konu 5 E6471F Ed25519/AUC verifier and Lean 4 weight parity."""
from __future__ import annotations

import importlib.util
import pathlib
import re
import sys
import unittest
from fractions import Fraction


_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_TOOL_PATH = _REPO_ROOT / "tools" / "konu5_firsat_skoru_ed25519_auc_e6471f.py"
_LEAN_PATH = _REPO_ROOT / "formal" / "Konu5FirsatSkoruE6471F.lean"


def _load_e6471f_module():
    spec = importlib.util.spec_from_file_location("konu5_firsat_skoru_ed25519_auc_e6471f", _TOOL_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


_MOD = _load_e6471f_module()
TestKonu5FirsatSkoruEd25519 = _MOD.TestKonu5FirsatSkoruEd25519


class TestKonu5FirsatSkoruE6471FLeanParity(unittest.TestCase):
    def test_01_lean_file_exists_with_spdx_and_no_sorry_or_axiom(self) -> None:
        self.assertTrue(_LEAN_PATH.is_file(), f"Missing Lean file: {_LEAN_PATH}")
        text = _LEAN_PATH.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), text)
        self.assertIn("SPDX-License-Identifier: MIT", text)
        for sym in (
            "def w1",
            "def w2",
            "def w3",
            "def w4",
            "def firsat_skoru",
            "theorem agirliklar_aralikta",
            "theorem agirliklar_toplami_bir",
            "theorem firsat_skoru_aralikta",
            "theorem firsat_skoru_monoton_rse",
        ):
            self.assertIn(sym, text)
        self.assertIsNone(re.search(r"\bsorry\b", text))
        self.assertIsNone(re.search(r"(?m)^\s*axiom\b", text))

    def test_02_python_lean_weight_parity(self) -> None:
        text = _LEAN_PATH.read_text(encoding="utf-8")
        expected = {"w1": _MOD.W1, "w2": _MOD.W2, "w3": _MOD.W3, "w4": _MOD.W4}
        for name, py_val in expected.items():
            m = re.search(rf"def\s+{name}\s*:\s*ℚ\s*:=\s*(\d+)\s*/\s*(\d+)", text)
            self.assertIsNotNone(m, f"Weight definition not found for {name}")
            assert m is not None
            lean_val = Fraction(int(m.group(1)), int(m.group(2)))
            self.assertEqual(lean_val, py_val)


if __name__ == "__main__":
    unittest.main(verbosity=2)
