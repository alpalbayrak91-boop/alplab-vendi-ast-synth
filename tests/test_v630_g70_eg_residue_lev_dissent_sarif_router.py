# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit Tests for ProofGate G70 v7.0.0 baseline (`v630_g70_eg_residue_lev_dissent_sarif`) & CLI registry."""
from __future__ import annotations

import contextlib
import io
import json
import pathlib
import sys
import tempfile
import tomllib
import unittest

_TESTS_DIR = pathlib.Path(__file__).resolve().parent
_PKG_ROOT = _TESTS_DIR.parent
_SRC_DIR = _PKG_ROOT / "src"
if _SRC_DIR.exists() and str(_SRC_DIR) not in sys.path:
    sys.path.insert(0, str(_SRC_DIR))

from alplab_vendi_ast_synth.v630_g70_eg_residue_lev_dissent_sarif import (
    CandidateFormula,
    EntailmentGraphFrontier,
    G70_RULE_CATALOG,
    ProofGateG70LeanAuditor,
    WORK_ITEM_ID_G70,
    build_g70_selftest_bundle,
    dispatch_g70_get,
    dispatch_g70_post,
    main_cli_g70,
    sherman_morrison_leverage_select,
    zero_preserving_vendi_vs2_and_dissent,
)


class TestProofGateG70BaselineV630(unittest.TestCase):
    def test_01_pyproject_cli_entrypoints_registered(self) -> None:
        pyproject_path = _PKG_ROOT / "pyproject.toml"
        data = tomllib.loads(pyproject_path.read_text(encoding="utf-8"))
        scripts = data["project"]["scripts"]
        self.assertEqual(
            scripts["proofgate-g70-v70-baseline-sarif"],
            "alplab_vendi_ast_synth.v630_g70_eg_residue_lev_dissent_sarif:main_cli_g70",
        )
        self.assertEqual(
            scripts["proofgate-g70-v71-scoped-sarif"],
            "alplab_vendi_ast_synth.v631_g70_scoped_charlex_eg_vendi_sarif:main_cli_g70_v71",
        )

    def test_02_baseline_auditor_and_eg(self) -> None:
        auditor = ProofGateG70LeanAuditor()
        bundle = build_g70_selftest_bundle()
        self.assertTrue(auditor.audit(bundle["lean_code"]).passed)

        eg = EntailmentGraphFrontier(8)
        tight = eg.evaluate(
            0b00001111,
            [
                CandidateFormula("s1", "m1", 0b00000011),
                CandidateFormula("s2", "m2", 0b00001100),
                CandidateFormula("n1", "m3", 0b00001111),
            ],
        )
        self.assertTrue(tight.is_tight)
        self.assertTrue(tight.is_sound_bracket)

    def test_03_vendi_vs2_jacobi_and_sherman_morrison(self) -> None:
        groups = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7]
        K20 = [[1.0 if groups[i] == groups[j] else 0.0 for j in range(20)] for i in range(20)]
        vrep = zero_preserving_vendi_vs2_and_dissent(K20)
        expected_vs2 = round((20.0 * 20.0) / (4 * 9.0 + 4 * 4.0), 6)
        self.assertAlmostEqual(vrep["vs2"], expected_vs2, places=6)
        feats = [[1.0, 0.0, 0.0], [0.99, 0.01, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
        sel, _ = sherman_morrison_leverage_select(feats, k=3, ridge=0.01)
        self.assertEqual(set(sel), {0, 2, 3})

    def test_04_baseline_dispatcher_and_cli(self) -> None:
        res_h = dispatch_g70_get("/v1/audit/g70/health")
        assert res_h is not None
        self.assertEqual(res_h[0], 200)
        self.assertEqual(res_h[1]["work_item_id"], WORK_ITEM_ID_G70)

        bundle = build_g70_selftest_bundle()
        res_s = dispatch_g70_post("/v1/audit/g70/sarif", bundle)
        assert res_s is not None
        self.assertEqual(res_s[0], 200)
        self.assertEqual(len(res_s[2]["runs"][0]["tool"]["driver"]["rules"]), len(G70_RULE_CATALOG))

        with tempfile.TemporaryDirectory() as td:
            sarif_out = pathlib.Path(td) / "g70.sarif"
            lean_bad = pathlib.Path(td) / "bad.lean"
            lean_bad.write_text("theorem z (x : Nat) : Real.log x = 0 := by sorry\n", encoding="utf-8")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = main_cli_g70(["--lean-file", str(lean_bad), "--format", "sarif", "--sarif-out", str(sarif_out)])
            self.assertEqual(rc, 1)
            self.assertNotIn(chr(36), sarif_out.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
