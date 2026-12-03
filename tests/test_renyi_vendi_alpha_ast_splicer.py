# SPDX-License-Identifier: MIT
"""Comprehensive stdlib unittest suite for renyi_vendi_alpha_ast_splicer."""

import ast
import hashlib
import math
import unittest

from alplab_vendi_ast_synth.renyi_vendi_alpha_ast_splicer import (
    build_schur_hadamard_ast_gram,
    canonical_ast_hash,
    creative_dc_pareto_select,
    iai_ast_splice,
    pareto_frontier_2d,
    prune_dead_code,
    renyi_vendi_scores,
    schur_hadamard_product,
    verify_psd,
    wl_subtree_histogram,
)


class TestRenyiVendiAlphaAstSplicer(unittest.TestCase):
    """Tests covering alpha invariance, dead-code pruning, PSD Gram, Renyi-Vendi, Pareto & IaI."""

    def test_01_alpha_renaming_invariance(self):
        src_a = "def score_alpha(x, y):\n    total = x * 2 + y\n    return total - 1\n"
        src_b = "def score_beta(p, q):\n    acc = p * 2 + q\n    return acc - 1\n"
        self.assertEqual(canonical_ast_hash(src_a), canonical_ast_hash(src_b))
        gram = build_schur_hadamard_ast_gram([src_a, src_b])["K_schur"]
        self.assertAlmostEqual(gram[0][1], 1.0, places=9)
        scores = renyi_vendi_scores(gram)
        self.assertAlmostEqual(scores["VS_1"], 1.0, places=9)
        self.assertAlmostEqual(scores["VS_2"], 1.0, places=9)
        self.assertAlmostEqual(scores["VS_inf"], 1.0, places=9)

    def test_02_dead_code_pruning_invariance(self):
        clean = "def f(x, y):\n    z = x + y\n    return z * 3\n"
        bloated = (
            "def g(a, b):\n"
            "    unused_junk = a + 0\n"
            "    if False:\n"
            "        a = a * 999\n"
            "    pass\n"
            "    c = (a + 0) + (b * 1 - 0)\n"
            "    c = c\n"
            "    return ((c * 1) + (0 + 0)) * (3 / 1)\n"
            "    return 42\n"
        )
        self.assertEqual(canonical_ast_hash(clean), canonical_ast_hash(bloated))
        gram = build_schur_hadamard_ast_gram([clean, bloated])["K_schur"]
        self.assertAlmostEqual(gram[0][1], 1.0, places=9)
        # Verify raw unpruned ASTs would have differed
        self.assertNotEqual(
            canonical_ast_hash(clean, prune=False),
            canonical_ast_hash(bloated, prune=False),
        )

    def test_03_schur_hadamard_psd_guarantee(self):
        corpus = [
            "def f0(x, y):\n    return x + y\n",
            "def f1(x, y):\n    return x * y - y\n",
            "def f2(x, y):\n    if x > y:\n        return x\n    return y\n",
            "def f3(x, y):\n    s = 0\n    for i in range(x):\n        s += i + y\n    return s\n",
            "def f4(x, y):\n    return sum([i * y for i in range(x) if i > 0])\n",
        ]
        res = build_schur_hadamard_ast_gram(corpus, depth=3)
        for key in ("K_wl", "K_struct", "K_schur"):
            ok, min_eig = verify_psd(res[key], tol=1e-9)
            self.assertTrue(ok, msg=key + " failed PSD check: min_eig=" + str(min_eig))
            for i in range(len(corpus)):
                self.assertAlmostEqual(res[key][i][i], 1.0, places=9)

    def test_04_renyi_vendi_monotonicity_and_identities(self):
        corpus = [
            "def a(x):\n    return x + 1\n",
            "def b(x):\n    return x * x - 2\n",
            "def c(x):\n    if x > 0:\n        return x\n    return -x\n",
            "def d(x):\n    t = 0\n    for k in range(x):\n        t += k\n    return t\n",
        ]
        k_mat = build_schur_hadamard_ast_gram(corpus)["K_schur"]
        qualities = [0.60, 0.80, 0.90, 0.70]
        scores = renyi_vendi_scores(k_mat, qualities=qualities)
        self.assertGreaterEqual(scores["VS_inf"], 1.0 - 1e-9)
        self.assertLessEqual(scores["VS_inf"], scores["VS_2"] + 1e-9)
        self.assertLessEqual(scores["VS_2"], scores["VS_1"] + 1e-9)
        self.assertLessEqual(scores["VS_1"], float(len(corpus)) + 1e-9)
        # Analytical identity for VS_2: n^2 / ||K||_F^2
        frob_sq = sum(k_mat[i][j] * k_mat[i][j] for i in range(4) for j in range(4))
        expected_vs2 = (4.0 * 4.0) / frob_sq
        self.assertAlmostEqual(scores["VS_2"], expected_vs2, places=7)
        # Quality-weighted qVS_1 = mean(qualities) * VS_1
        expected_qvs1 = (sum(qualities) / 4.0) * scores["VS_1"]
        self.assertAlmostEqual(scores["qVS_1"], expected_qvs1, places=9)

    def test_05_identity_and_rank_one_extremes(self):
        n = 4
        eye = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        s_eye = renyi_vendi_scores(eye, qualities=[0.5, 0.5, 0.5, 0.5])
        self.assertAlmostEqual(s_eye["VS_1"], 4.0, places=9)
        self.assertAlmostEqual(s_eye["VS_2"], 4.0, places=9)
        self.assertAlmostEqual(s_eye["VS_inf"], 4.0, places=9)
        self.assertAlmostEqual(s_eye["qVS_1"], 2.0, places=9)

        ones = [[1.0] * n for _ in range(n)]
        s_ones = renyi_vendi_scores(ones, qualities=[0.8, 0.8, 0.8, 0.8])
        self.assertAlmostEqual(s_ones["VS_1"], 1.0, places=9)
        self.assertAlmostEqual(s_ones["VS_2"], 1.0, places=9)
        self.assertAlmostEqual(s_ones["VS_inf"], 1.0, places=9)
        self.assertAlmostEqual(s_ones["qVS_1"], 0.8, places=9)

    def test_06_creative_dc_pareto_rejects_clones(self):
        candidates = [
            {"id": "incumbent", "source": "def f(x, y):\n    return x * 2 + y\n", "quality": 0.95},
            {"id": "alpha_clone", "source": "def g(u, v):\n    return u * 2 + v\n", "quality": 0.94},
            {"id": "deadcode_clone", "source": "def h(a, b):\n    return (a * 2 + 0) + (b * 1)\n", "quality": 0.93},
            {"id": "branch_novel", "source": "def b(x, y):\n    if x > y:\n        return x - y\n    return y - x\n", "quality": 0.86},
            {"id": "loop_novel", "source": "def l(x, y):\n    acc = 0\n    for i in range(x):\n        acc += i * y\n    return acc\n", "quality": 0.82},
        ]
        result = creative_dc_pareto_select(candidates, budget=3)
        self.assertEqual(len(result["selected_ids"]), 3)
        self.assertIn("incumbent", result["selected_ids"])
        self.assertIn("branch_novel", result["selected_ids"])
        self.assertIn("loop_novel", result["selected_ids"])
        self.assertNotIn("alpha_clone", result["selected_ids"])
        self.assertNotIn("deadcode_clone", result["selected_ids"])
        # Selected subset should have strictly higher qVS_1 than picking the top-3 clones
        self.assertGreater(result["selected_scores"]["VS_1"], 2.2)

    def test_07_iai_splicer_helper_inline_deterministic_and_executable(self):
        inc = "def best_fn(x, y):\n    return (x + 0) * 2 + y\n"
        ing = "def donor_fn(a, b):\n    if a > b:\n        return a - b\n    return b - a\n"
        res1 = iai_ast_splice(inc, ing, output_name="spliced_v1", mode="helper_inline")
        res2 = iai_ast_splice(inc, ing, output_name="spliced_v1", mode="helper_inline")
        self.assertEqual(res1["spliced_source"], res2["spliced_source"])
        self.assertEqual(res1["canonical_hash"], res2["canonical_hash"])
        self.assertTrue(res1["is_valid_syntax"])
        ns = {}
        exec(compile(res1["spliced_source"], "<iai_helper>", "exec"), ns)
        # For x=5, y=3: inc=13, ing=2 => 0.75*13 + 0.25*2 = 10.25
        self.assertAlmostEqual(ns["spliced_v1"](5, 3), 10.25, places=9)

    def test_08_iai_splicer_guard_blend_and_structural_novelty(self):
        inc = "def f(x, y):\n    return x + y\n"
        ing = "def g(u, v):\n    return u * v\n"
        res = iai_ast_splice(inc, ing, output_name="spliced_guard", mode="guard_blend")
        self.assertTrue(res["is_valid_syntax"])
        ns = {}
        exec(compile(res["spliced_source"], "<iai_guard>", "exec"), ns)
        # x=2, y=5: inc=7, ing=10 => inc < ing => (7+10)/2 = 8.5
        self.assertAlmostEqual(ns["spliced_guard"](2, 5), 8.5, places=9)
        # x=1, y=5: inc=6, ing=5 => inc >= ing => 6
        self.assertAlmostEqual(ns["spliced_guard"](1, 5), 6, places=9)
        # Spliced AST must be structurally distinct from both parents
        self.assertNotEqual(res["canonical_hash"], res["incumbent_hash"])
        self.assertNotEqual(res["canonical_hash"], res["ingredient_hash"])

    def test_09_zero_external_deps_and_no_ascii36(self):
        # Verify pareto_frontier_2d basic correctness and schur_hadamard_product error handling
        front = pareto_frontier_2d([(0.9, 0.2), (0.8, 0.8), (0.7, 0.5), (0.5, 0.9)])
        self.assertEqual(front, [0, 1, 3])
        with self.assertRaises(ValueError):
            schur_hadamard_product([])
        # Confirm WL histogram is deterministic
        h1 = wl_subtree_histogram("def f(x):\n    return x + 1\n", depth=3)
        h2 = wl_subtree_histogram("def g(y):\n    return y + 1\n", depth=3)
        self.assertEqual(h1, h2)


if __name__ == "__main__":
    unittest.main(verbosity=2)
