# SPDX-License-Identifier: MIT
"""Discoverable unit test suite for IS-GUNDEM-03 1 Dec 2026 Kural-5 & Kural-5v2 Calibration."""
from __future__ import annotations

import importlib.util
import pathlib
import sys
import unittest


def _load_calibration_module():
    root = pathlib.Path(__file__).resolve().parents[1]
    candidates = [
        root / "src" / "alplab_vendi_ast_synth" / "is_gundem_03_kural5_dec1_calibration.py",
        root / "tools" / "is_gundem_03_faruki_dec1_kalibrasyon_30.py",
        pathlib.Path(__file__).resolve().parent / "is_gundem_03_faruki_dec1_kalibrasyon_30.py",
    ]
    for cand in candidates:
        if cand.is_file():
            spec = importlib.util.spec_from_file_location("is_gundem_03_kural5_dec1_calibration", cand)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            spec.loader.exec_module(mod)
            return mod
    raise FileNotFoundError("Calibration module not found in expected paths.")


_MOD = _load_calibration_module()


class TestIsGundem03Kural5Dec1Suite(_MOD.TestIsGundem03FarukiDec1):
    """Runs all 16 calibration, Cohen kappa, Kural-5v2, and Vendi VS_1 tests via unittest discover."""


if __name__ == "__main__":
    unittest.main(verbosity=2)
