#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and adversarial test suite for Zarankiewicz w=137 unconditional z(14,20;3,3) <= 136 closure."""
from __future__ import annotations

import ast
import inspect
from pathlib import Path
import unittest

from alplab_vendi_ast_synth import zarankiewicz_w137_farkas_lrat_closure as mod


class TestZarankiewiczW137Unconditional136Closure(unittest.TestCase):
    def test_01_pure_ast_gate_invariants_and_zero_chr36(self) -> None:
        fn = mod.zarankiewicz_w137_farkas_lrat_vendi_gate_bps
        self.assertEqual(fn.__code__.co_names, ())
        src_file = Path(inspect.getsourcefile(mod) or "")
        raw_text = src_file.read_text(encoding="utf-8")
        self.assertNotIn(chr(36), raw_text)

        tree = ast.parse(raw_text)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, ast.Assert)

        gate_nodes = [
            n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "zarankiewicz_w137_farkas_lrat_vendi_gate_bps"
        ]
        self.assertEqual(len(gate_nodes), 1)
        for sub in ast.walk(gate_nodes[0]):
            self.assertNotIsInstance(sub, (ast.Call, ast.Try, ast.Import, ast.ImportFrom))

    def test_02_gate_adversarial_type_and_domain_guards(self) -> None:
        fn = mod.zarankiewicz_w137_farkas_lrat_vendi_gate_bps
        self.assertEqual(fn(False, 1, 0, 0, 9701, 4509, 2824), -35000)
        self.assertEqual(fn(0, True, 0, 0, 9701, 4509, 2824), -35000)
        self.assertEqual(fn(None, 1, 0, 0, 9701, 4509, 2824), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn(0, 1, 0, 0, 9701.0, 4509, 2824), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn("0", 1, 0, 0, 9701, 4509, 2824), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn(-1, 1, 0, 0, 9701, 4509, 2824), -31000)
        self.assertEqual(fn(0, 2, 0, 0, 9701, 4509, 2824), -31000)
        self.assertEqual(fn(0, 1, 0, 0, 10001, 4509, 2824), -31000)
        self.assertEqual(fn(0, 1, 0, 0, 9701, 999, 2824), -31000)
        self.assertEqual(fn(1, 1, 0, 0, 9701, 4509, 2824), 0)
        self.assertEqual(fn(0, 0, 0, 0, 9701, 4509, 2824), 0)
        self.assertEqual(fn(0, 1, 1, 0, 9701, 4509, 2824), 0)
        self.assertEqual(fn(0, 1, 0, 1, 9701, 4509, 2824), 0)
        self.assertEqual(fn(0, 1, 0, 0, 8499, 4509, 2824), 0)
        self.assertEqual(fn(0, 1, 0, 0, 9701, 2800, 3000), 0)

    def test_03_gate_range_saturation_monotonicity_and_supermodularity(self) -> None:
        fn = mod.zarankiewicz_w137_farkas_lrat_vendi_gate_bps
        self.assertEqual(fn(0, 1, 0, 0, 8500, 2500, 2000), 62000)
        self.assertEqual(fn(0, 1, 0, 0, 10000, 20000, 20000), 76000)
        self.assertEqual(fn(0, 1, 0, 0, 9701, 4509, 2824), 67844)
        s_lo = fn(0, 1, 0, 0, 9200, 3100, 2500)
        s_hi = fn(0, 1, 0, 0, 9200, 4800, 2500)
        self.assertLessEqual(s_lo, s_hi)
        ll = fn(0, 1, 0, 0, 9000, 3000, 2400)
        lh = fn(0, 1, 0, 0, 9000, 4200, 2400)
        hl = fn(0, 1, 0, 0, 9700, 3000, 2400)
        hh = fn(0, 1, 0, 0, 9700, 4200, 2400)
        self.assertEqual(hh - hl - lh + ll, 2000)

    def test_04_exhaustive_440_farkas_and_6_pure_rup_lrat_closures(self) -> None:
        receipt = mod.build_w137_unconditional_136_receipt()
        fk = receipt["farkas_verification"]
        self.assertEqual(fk["verified_2col_certs"], 51)
        self.assertEqual(fk["verified_4col_deg6_certs"], 194)
        self.assertEqual(fk["verified_4col_deg7_certs"], 195)
        self.assertEqual(fk["total_verified_farkas_certs"], 440)
        self.assertEqual(fk["deg6_survivors_total"], 0)
        self.assertEqual(fk["contraction_gain_bps"], 9701)

        lr = receipt["lrat_pure_rup_verification"]
        self.assertEqual(lr["cases_verified"], 6)
        self.assertEqual(lr["total_rat_steps"], 0)
        self.assertEqual(lr["total_rup_steps"], 191)

        alg = receipt["algebraic_contracted_verification"]
        self.assertEqual(alg["s2_min_star_pairs_on_r13"], 165)
        self.assertGreater(alg["s2_min_star_pairs_on_r13"], alg["s2_star_claw_cap"])
        self.assertEqual(alg["s3_min_max_pair_load"], 25)
        self.assertGreater(alg["s3_min_max_pair_load"], alg["s3_pair_claw_cap"])

        vd = receipt["schur_vendi_diversity"]
        self.assertEqual(vd["vendi_vs1_milli"], 4509)
        self.assertEqual(vd["vendi_vs2_milli"], 2824)
        self.assertEqual(receipt["pure_ast_gate_score_bps"], 67844)

    def test_05_lrat_verifier_rejects_rat_hints_and_corrupted_clauses(self) -> None:
        init_cls = [[1], [-1]]
        ok = mod.verify_lrat_pure_rup_text(1, init_cls, "3 0 1 2 0\n")
        self.assertTrue(ok["empty_clause_verified"])
        with self.assertRaises(ValueError):
            mod.verify_lrat_pure_rup_text(1, init_cls, "3 0 1 -2 0\n")
        with self.assertRaises(ValueError):
            mod.verify_lrat_pure_rup_text(2, [[1, 2], [-1, 2]], "3 2 0 1 2 0\n")


if __name__ == "__main__":
    unittest.main()
