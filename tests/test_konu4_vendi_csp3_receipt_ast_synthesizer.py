#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN x EYLEM-21845-11301750
Unit & Adversarial Regression Suite for:
  - tools/k4_vendi_csp3_receipt_ast_synthesizer.py
  - formal/Konu4VendiCsp3ReceiptGateSoundness.lean

Compatible with both `python3 -m unittest` (with `-Werror`) and `python3 -m pytest`.
Zero chr(36) (KURAL-3). Currency strictly USD.
"""

from __future__ import annotations

import pathlib
import re
import subprocess
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
TOOLS = ROOT / "tools"
if str(TOOLS) not in sys.path:
    sys.path.insert(0, str(TOOLS))

import k4_vendi_csp3_receipt_ast_synthesizer as k4s  # noqa: E402


class TestKonu4VendiCsp3ReceiptAstSynthesizer(unittest.TestCase):
    def test_01_pure_ast_microkernels_zero_co_names(self) -> None:
        self.assertEqual(k4s.pure_ast_vitrin2_margin_guard.__code__.co_names, ())
        self.assertEqual(k4s.pure_ast_csp3_v210_12channel_guard.__code__.co_names, ())

        base = [
            6, 10, 500, 0, 0,
            375_909_090, 32_547_090, 343_362_000,
            45_000_000, 1_500_000, 43_500_000,
            90_000_000, 4_000_000, 86_000_000,
            120_000_000, 6_500_000, 113_500_000,
            65_000_000, 2_500_000, 62_500_000,
            55_909_090, 18_047_090, 37_862_000,
            9460, 800, 10260, 11000,
        ]
        self.assertTrue(k4s.pure_ast_vitrin2_margin_guard(*base))

        for bad_val in (True, False, None, -1, 6.0, "6"):
            mut = list(base)
            mut[0] = bad_val
            self.assertFalse(k4s.pure_ast_vitrin2_margin_guard(*mut))

        mut_tot = list(base)
        mut_tot[7] += 1
        self.assertFalse(k4s.pure_ast_vitrin2_margin_guard(*mut_tot))

        mut_srv = list(base)
        mut_srv[3] = 500_000
        self.assertFalse(k4s.pure_ast_vitrin2_margin_guard(*mut_srv))

        mut_cred = list(base)
        mut_cred[23] = 10760
        mut_cred[24] = 500
        mut_cred[25] = 11260
        self.assertFalse(k4s.pure_ast_vitrin2_margin_guard(*mut_cred))

        self.assertTrue(k4s.pure_ast_csp3_v210_12channel_guard(*(0,) * 12))
        for idx in range(12):
            vec = [0] * 12
            vec[idx] = 1
            self.assertFalse(k4s.pure_ast_csp3_v210_12channel_guard(*vec))
        self.assertFalse(k4s.pure_ast_csp3_v210_12channel_guard(False, *(0,) * 11))

    def test_02_iai_vendi_pareto_6_to_12_lift_and_duplicate_invariance(self) -> None:
        inc = list(k4s.INCUMBENT_6_CORPUS)
        dup12 = inc + inc
        pool = k4s.generate_iai_candidate_pool()
        splices = k4s.select_vendi_pareto_splices(inc, pool, budget_k=6)
        self.assertEqual(len(splices), 6)

        selected_names = [n for n, _ in splices]
        for name in selected_names:
            self.assertTrue(name.startswith("iai_d"), f"Decoy selected instead of orthogonal IaI splice: {name}")

        inc_p = [k4s.extract_12channel_profile(h) for _, h in inc]
        dup_p = [k4s.extract_12channel_profile(h) for _, h in dup12]
        iai_p = [k4s.extract_12channel_profile(h) for _, h in (inc + splices)]

        kc_inc, ks_inc = k4s.build_channel_and_schur_gram(inc_p)
        kc_dup, _ = k4s.build_channel_and_schur_gram(dup_p)
        kc_iai, ks_iai = k4s.build_channel_and_schur_gram(iai_p)

        self.assertAlmostEqual(k4s.compute_vendi_metrics(kc_inc)["vs1"], 6.0, places=5)
        self.assertAlmostEqual(k4s.compute_vendi_metrics(kc_dup)["vs1"], 6.0, places=5)
        self.assertAlmostEqual(k4s.compute_vendi_metrics(kc_iai)["vs1"], 12.0, places=5)
        self.assertGreater(k4s.compute_vendi_metrics(ks_iai)["vs1"], k4s.compute_vendi_metrics(ks_inc)["vs1"] * 1.95)

        legacy_caught = sum(1 for p in iai_p if not p["legacy_pass"])
        hardened_caught = sum(1 for p in iai_p if not p["hardened_pass"])
        self.assertEqual(legacy_caught, 6)
        self.assertEqual(hardened_caught, 12)

    def test_03_benchmark_self_test_and_kural3_hygiene(self) -> None:
        rep = k4s.run_benchmark_and_self_test(repo_root=ROOT)
        self.assertTrue(rep["self_test_pass"])
        self.assertEqual(rep["covered_channels_incumbent"], "6/12")
        self.assertEqual(rep["covered_channels_iai12"], "12/12")
        self.assertEqual(rep["legacy_csp3_recall_on_iai12"], "6/12")
        self.assertEqual(rep["hardened_csp3_recall_on_iai12"], "12/12")
        self.assertEqual(rep["clean_vitrin_false_positives"], 0)
        self.assertTrue(rep["kural3_zero_chr36"])
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)

    def test_04_lean4_zero_axiom_proof_artifact_and_optional_compiler_gate(self) -> None:
        lean_file = ROOT / "formal" / "Konu4VendiCsp3ReceiptGateSoundness.lean"
        self.assertTrue(lean_file.exists(), f"Missing Lean proof file: {lean_file}")
        raw = lean_file.read_bytes()
        self.assertEqual(raw.count(36), 0, "KURAL-3 violation in Lean file")
        txt = raw.decode("utf-8")
        no_block = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        joined_code = "\n".join(ln.split("--")[0] for ln in no_block.splitlines())
        self.assertIsNone(re.search(r"\bsorry\b", joined_code))
        self.assertIsNone(re.search(r"\bdecide\b", joined_code))
        print_ax_lines = [ln for ln in txt.splitlines() if ln.strip().startswith("#print axioms ")]
        self.assertEqual(len(print_ax_lines), 16)

        lean_bin = pathlib.Path.home() / ".elan" / "bin" / "lean"
        if lean_bin.exists():
            proc = subprocess.run(
                [str(lean_bin), "--trust=0", "-DwarningAsError=true", str(lean_file)],
                cwd=str(ROOT),
                capture_output=True,
                text=True,
                timeout=60,
            )
            self.assertEqual(proc.returncode, 0, msg=f"Lean compile failed:\n{proc.stdout}\n{proc.stderr}")
            zero_ax_hits = proc.stdout.count("does not depend on any axioms")
            self.assertEqual(zero_ax_hits, 16, msg=f"Expected 16 zero-axiom theorems, got {zero_ax_hits}:\n{proc.stdout}")


if __name__ == "__main__":
    unittest.main()
