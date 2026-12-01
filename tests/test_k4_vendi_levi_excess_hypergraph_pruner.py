# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit and property-based tests for KONU-4 Levi-Excess Hypergraph Vendi Pruner."""

from __future__ import annotations

import ast
from pathlib import Path
import random
import unittest

from alplab_vendi_ast_synth.vendi_levi_excess_hypergraph_pruner import (
    build_8task_ast_rewrite_suite,
    cosine_gram_from_sparse,
    k4_levi_transversal_vendi_gate_bps,
    prune_ast_candidates_levi_vendi,
    run_suite_benchmark,
    symmetric_jacobi_eigenvalues,
    vendi_scores_from_gram,
)


class TestK4LeviExcessHypergraphVendiPruner(unittest.TestCase):
    def test_01_gate_pure_bytecode_zero_co_names(self) -> None:
        code = k4_levi_transversal_vendi_gate_bps.__code__
        self.assertEqual(code.co_names, ())
        src_path = Path(__file__).resolve().parents[1] / "src" / "alplab_vendi_ast_synth" / "vendi_levi_excess_hypergraph_pruner.py"
        raw = src_path.read_bytes()
        self.assertEqual(raw.count(36), 0)
        tree = ast.parse(raw.decode("utf-8"))
        gate_fn = next(
            n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "k4_levi_transversal_vendi_gate_bps"
        )
        for sub in ast.walk(gate_fn):
            self.assertNotIsInstance(sub, (ast.Call, ast.Attribute, ast.Subscript, ast.FloorDiv, ast.For, ast.While))

    def test_02_gate_lean436_parity_5000_trials(self) -> None:
        rng = random.Random(20261201)
        for _ in range(5000):
            vs1 = rng.randint(0, 5000)
            vs2 = rng.randint(0, 5000)
            rare = rng.randint(0, 10000)
            cost = rng.randint(0, 5000)
            ex = rng.randint(0, 6000)
            got = k4_levi_transversal_vendi_gate_bps(vs1, vs2, rare, cost, ex)
            if vs1 < 3000 or vs2 < 2500 or rare < 8000 or cost < 1500 or ex < 2500:
                self.assertEqual(got, 0)
            else:
                self.assertGreaterEqual(got, 60000)
                self.assertLessEqual(got, 68000)
                got_up = k4_levi_transversal_vendi_gate_bps(vs1 + 500, vs2 + 500, min(10000, rare + 500), cost + 500, ex + 500)
                self.assertGreaterEqual(got_up, got)

    def test_03_live_witness_and_supermodularity(self) -> None:
        self.assertEqual(k4_levi_transversal_vendi_gate_bps(4935, 4866, 10000, 3500, 4152), 68000)
        lhs = (
            k4_levi_transversal_vendi_gate_bps(2999, 4866, 10000, 3500, 4152)
            + k4_levi_transversal_vendi_gate_bps(4935, 2499, 10000, 3500, 4152)
        )
        rhs = (
            k4_levi_transversal_vendi_gate_bps(4935, 4866, 10000, 3500, 4152)
            + k4_levi_transversal_vendi_gate_bps(2999, 2499, 10000, 3500, 4152)
        )
        self.assertEqual(lhs, 0)
        self.assertEqual(rhs, 68000)
        self.assertLess(lhs, rhs)

    def test_04_psd_gram_and_vendi_identities(self) -> None:
        eye4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        vs1, vs2 = vendi_scores_from_gram(eye4)
        self.assertAlmostEqual(vs1, 4.0, places=9)
        self.assertAlmostEqual(vs2, 4.0, places=9)
        ones4 = [[1.0 for _ in range(4)] for _ in range(4)]
        vs1_c, vs2_c = vendi_scores_from_gram(ones4)
        self.assertAlmostEqual(vs1_c, 1.0, places=9)
        self.assertAlmostEqual(vs2_c, 1.0, places=9)

    def test_05_sparse_gram_positive_semidefinite(self) -> None:
        suite = build_8task_ast_rewrite_suite()
        _, _, cands = suite[0]
        vecs = [{f"f{i % 3}": 1.0, f"g{i}": 0.5} for i in range(len(cands))]
        gram = cosine_gram_from_sparse(vecs)
        eigs = symmetric_jacobi_eigenvalues(gram)
        self.assertTrue(all(ev >= -1e-12 for ev in eigs))
        self.assertAlmostEqual(sum(eigs), float(len(cands)), places=6)

    def test_06_8task_suite_vendi_transversal_and_excess_gains(self) -> None:
        report = run_suite_benchmark(beam_size=5)
        self.assertEqual(report["num_tasks"], 8)
        self.assertTrue(report["all_tasks_pass_gate"])
        self.assertLess(report["mean_raw_wl2_vs1"], 1.15)
        self.assertGreaterEqual(report["mean_levi_vs1"], 4.80)
        self.assertGreaterEqual(report["mean_levi_vs2"], 4.65)
        self.assertGreaterEqual(report["mean_levi_rare_v2_cov"], 0.99)
        self.assertGreater(report["mean_levi_rare_v2_cov"], report["mean_cost_only_rare_v2_cov"] + 0.50)
        self.assertGreaterEqual(report["mean_excess_drop_bps"], 3000)
        self.assertGreaterEqual(report["mean_cost_drop_bps"], 3000)
        self.assertGreaterEqual(report["min_gate_bps"], 66000)
        self.assertEqual(len(report["receipt_sha256"]), 64)

    def test_07_invalid_beam_size_rejected(self) -> None:
        suite = build_8task_ast_rewrite_suite()
        tid, inc, cands = suite[0]
        with self.assertRaises(ValueError):
            prune_ast_candidates_levi_vendi(tid, inc, cands, beam_size=0)
        with self.assertRaises(ValueError):
            prune_ast_candidates_levi_vendi(tid, inc, cands, beam_size=len(cands) + 1)

    def test_08_formal_lean_modules_zero_chr36_and_zero_sorry(self) -> None:
        repo_root = Path(__file__).resolve().parents[1]
        for fname in (
            "Erdos21V19N4FiveEliminationAndN4NineDualStar.lean",
            "Konu4LeviExcessVendiHypergraphPrunerSoundness.lean",
        ):
            fpath = repo_root / "formal" / fname
            self.assertTrue(fpath.is_file(), fname)
            data = fpath.read_bytes()
            self.assertEqual(data.count(36), 0, fname)
            txt = data.decode("utf-8")
            self.assertNotIn("sorry", txt)
            self.assertNotIn("admit", txt)


if __name__ == "__main__":
    unittest.main()
