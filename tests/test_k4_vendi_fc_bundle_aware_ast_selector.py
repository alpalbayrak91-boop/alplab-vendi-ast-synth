# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 Bundle-PR-Aware Ordered-WL Vendi AST Selector."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k4_vendi_fc_bundle_aware_ast_selector import (
    LeanDeclCandidate,
    build_bundle_pr_collision_map,
    build_schur_hadamard_kernel,
    compute_vendi_scores,
    default_live_audited_benchmark_corpus,
    jacobi_symmetric_eigenvalues,
    k4_vendi_fc_bundle_gate,
    ordered_wl_histogram,
    parse_lean_signature_tree,
    run_comparative_benchmark,
    scan_formal_conjectures_easy_sorries,
    strip_lean_comments,
)


class TestK4VendiFcBundleAwareAstSelector(unittest.TestCase):
    def test_01_pure_ast_gate_bytecode_and_rejection_boundaries(self) -> None:
        self.assertEqual(k4_vendi_fc_bundle_gate.__code__.co_names, ())
        self.assertEqual(k4_vendi_fc_bundle_gate(30000, 25000, 0, 0, 0), 1)
        self.assertEqual(k4_vendi_fc_bundle_gate(44500, 41200, 0, 0, 0), 1)
        self.assertEqual(k4_vendi_fc_bundle_gate(29999, 25000, 0, 0, 0), 0)
        self.assertEqual(k4_vendi_fc_bundle_gate(35000, 24999, 0, 0, 0), 0)
        self.assertEqual(k4_vendi_fc_bundle_gate(45000, 42000, 1, 0, 0), 0)
        self.assertEqual(k4_vendi_fc_bundle_gate(45000, 42000, 0, 1, 0), 0)
        self.assertEqual(k4_vendi_fc_bundle_gate(45000, 42000, 0, 0, 1), 0)
        self.assertEqual(k4_vendi_fc_bundle_gate(True, 35000, 0, 0, 0), 0)  # type: ignore[arg-type]
        self.assertEqual(k4_vendi_fc_bundle_gate(35000.0, 35000, 0, 0, 0), 0)  # type: ignore[arg-type]

    def test_02_opaque_bundle_pr_8821_collision_detection(self) -> None:
        corpus = default_live_audited_benchmark_corpus()
        esw = next(
            c
            for c in corpus
            if c.decl_id == "EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty"
        )
        self.assertEqual(esw.lexical_open_prs, ())
        self.assertEqual(esw.bundle_file_open_prs, (8821,))
        self.assertEqual(esw.all_open_prs, (8821,))
        self.assertFalse(esw.is_collision_free)

        bmap = build_bundle_pr_collision_map(
            {9999: [("FormalConjectures/Wikipedia/Foo.lean", "@@ -1,3 +1,4 @@ no decl line")]}
        )
        self.assertEqual(bmap[("Wikipedia/Foo.lean", "*")], (9999,))

    def test_03_strip_lean_comments_blocks_docstring_sorry_trap(self) -> None:
        sample = (
            "/- Note: upstream still has sorry in another file -/\n"
            "-- inline comment mentioning sorry\n"
            "@[category textbook, AMS 11]\n"
            "theorem real_proven : 1 + 1 = 2 := rfl\n"
        )
        cleaned = strip_lean_comments(sample)
        self.assertNotIn("sorry", cleaned)
        self.assertIn("theorem real_proven", cleaned)

    def test_04_ordered_wl_distinguishes_argument_order(self) -> None:
        t_ab = parse_lean_signature_tree("foo (G : SimpleGraph (Fin 3)) (x : ℚ)")
        t_ba = parse_lean_signature_tree("foo (x : ℚ) (G : SimpleGraph (Fin 3))")
        h_ab = ordered_wl_histogram(t_ab, rounds=2)
        h_ba = ordered_wl_histogram(t_ba, rounds=2)
        self.assertNotEqual(h_ab, h_ba)

    def test_05_psd_kernel_and_vendi_extremes(self) -> None:
        m = 4
        ident = [[1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
        vs1_id, vs2_id = compute_vendi_scores(ident, [0, 1, 2, 3])
        self.assertAlmostEqual(vs1_id, 4.0, places=7)
        self.assertAlmostEqual(vs2_id, 4.0, places=7)

        ones = [[1.0 for _ in range(m)] for _ in range(m)]
        vs1_one, vs2_one = compute_vendi_scores(ones, [0, 1, 2, 3])
        self.assertAlmostEqual(vs1_one, 1.0, places=7)
        self.assertAlmostEqual(vs2_one, 1.0, places=7)

        corpus = default_live_audited_benchmark_corpus()
        gram = build_schur_hadamard_kernel(corpus)
        eigs = jacobi_symmetric_eigenvalues(gram)
        self.assertTrue(all(ev >= -1e-9 for ev in eigs))
        for i in range(len(corpus)):
            self.assertAlmostEqual(gram[i][i], 1.0, places=9)

    def test_06_comparative_benchmark_beats_baselines_and_passes_gate(self) -> None:
        bench = run_comparative_benchmark()
        fifo = bench["fifo_lexical_only"]
        shrt = bench["greedy_shortest_collision_free"]
        k4 = bench["k4_iai_ordered_wl_vendi_pareto"]

        self.assertGreaterEqual(int(fifo["open_pr_collisions"]), 1)
        self.assertEqual(fifo["gate_pass"], 0)

        self.assertEqual(shrt["open_pr_collisions"], 0)
        self.assertLess(float(shrt["vs1"]), 3.0)
        self.assertEqual(shrt["gate_pass"], 0)

        self.assertEqual(k4["open_pr_collisions"], 0)
        self.assertEqual(k4["distinct_files"], 5)
        self.assertGreaterEqual(float(k4["vs1"]), 3.45)
        self.assertGreaterEqual(float(k4["vs2"]), 2.60)
        self.assertGreater(float(k4["vs1"]), float(shrt["vs1"]) + 1.0)
        self.assertEqual(k4["gate_pass"], 1)

    def test_07_live_upstream_corpus_and_zero_dollar_hygiene(self) -> None:
        mod_path = ROOT / "tools" / "k4_vendi_fc_bundle_aware_ast_selector.py"
        tst_path = pathlib.Path(__file__).resolve()
        self.assertNotIn(chr(36), mod_path.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), tst_path.read_text(encoding="utf-8"))

        fc_dir = ROOT / "github" / "formal-conjectures" / "FormalConjectures"
        if fc_dir.exists():
            cands = scan_formal_conjectures_easy_sorries(
                fc_dir / "Wikipedia",
                bundle_collision_map={
                    ("EswarathasanLevineConjecture.lean", "harmonicNumDivisibleSet_two_empty"): (
                        8821,
                    )
                },
            )
            ids = {c.decl_id for c in cands}
            self.assertIn("MinimalPrime.minimal_primes_finite_in_every_base", ids)
            self.assertIn("Algebra.isQuadraticExtension_iff_exists_quadraticAlgebra", ids)


if __name__ == "__main__":
    unittest.main()
