# SPDX-License-Identifier: MIT
"""22 Unit and Red-Team Counterexample Tests for Schur-Complement Conditional MAP k-DPP AST Operator."""

from __future__ import annotations

import math
import random
import sys
import unittest
from pathlib import Path

MOD_DIR = Path(__file__).resolve().parent
TOOLS_DIR = MOD_DIR.parent / "tools"
for _cand_dir in (MOD_DIR, TOOLS_DIR):
    if _cand_dir.is_dir() and str(_cand_dir) not in sys.path:
        sys.path.insert(0, str(_cand_dir))

import schur_conditional_kdpp_ast_operator as sck  # noqa: E402


class TestSchurConditionalKdppAstOperator(unittest.TestCase):
    def test_01_zero_chr36_compliance(self) -> None:
        for p in (Path(sck.__file__).resolve(), Path(__file__).resolve()):
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))

    def test_02_pure_ast_gate_strict_zero_co_names(self) -> None:
        self.assertEqual(sck.pure_ast_schur_rank1_gate_bps.__code__.co_names, ())
        self.assertEqual(sck.pure_ast_schur_rank1_gate_bps(True, 0, 10000, 10), -35000)
        self.assertEqual(sck.pure_ast_schur_rank1_gate_bps(10000, False, 10000, 10), -35000)
        self.assertEqual(sck.pure_ast_schur_rank1_gate_bps(5000, 8000, 5000, 10), -31000)
        self.assertEqual(sck.pure_ast_schur_rank1_gate_bps(10000, 0, 10000, 10), 10000)
        self.assertLess(sck.pure_ast_schur_rank1_gate_bps(10000, -10000, 10000, 10), 20)

    def test_03_ce1_tuzak5_pr8439_pr8792_escape_and_rescue(self) -> None:
        res = sck.run_redteam_counterexamples_and_benchmark(k_select=5)
        uncond = res["unconditional_id_filter"]
        schur = res["schur_conditional_kdpp"]
        self.assertEqual(uncond["collision_count"], 2)
        self.assertEqual(schur["collision_count"], 0)
        expected = {
            "Erdos554.erdos_554.variants.lower_bound",
            "Arxiv.2607.27197.maxwell_conjecture.variants.two_charges",
            "Erdos105.erdos_105.variants.hickerson",
            "AgohGiuga.isWeakGiuga_iff_prime_dvd",
            "AgohGiuga.isStrongGiuga_iff",
        }
        self.assertEqual(set(schur["selected_ids"]), expected)

    def test_04_ce2_sybil_10x_clone_invariance_vs_naive_flip(self) -> None:
        res = sck.run_redteam_counterexamples_and_benchmark(k_select=5)
        sybil = res["sybil_clone_invariance"]
        self.assertTrue(sybil["same_selection_under_10x_clone"])
        self.assertLess(sybil["max_kernel_drift_1x_vs_10x"], 1e-5)
        self.assertTrue(sybil["naive_additive_flips_under_10x"])

    def test_05_ce3_file_blanket_ban_false_positive_collapse(self) -> None:
        res = sck.run_redteam_counterexamples_and_benchmark(k_select=5)
        blanket = res["file_blanket_ban"]
        schur = res["schur_conditional_kdpp"]
        self.assertEqual(blanket["selected_count"], 2)
        self.assertLess(blanket["vendi_vs1"], 2.05)
        self.assertGreater(schur["vendi_vs1"], 4.40)
        self.assertGreater(schur["vendi_vs2"], 4.20)

    def test_06_ce4_psd_eigenvalues_and_variance_monotonicity(self) -> None:
        cands, incs, _ = sck.build_formal_conjectures_tuzak5_benchmark()
        c_vecs, i_vecs, _, _ = sck.build_multichannel_feature_vectors(cands, incs)
        k_cc = sck.compute_gram_matrix(c_vecs, c_vecs)
        k_ci = sck.compute_gram_matrix(c_vecs, i_vecs)
        k_ii = sck.compute_gram_matrix(i_vecs, i_vecs)
        k_cond = sck.compute_schur_conditional_kernel(k_cc, k_ci, k_ii, ridge=1e-6)
        evals = sck.jacobi_eigenvalues_symmetric(k_cond)
        self.assertGreaterEqual(min(evals), -1e-12)
        for idx in range(len(cands)):
            self.assertGreaterEqual(k_cond[idx][idx], 0.0)
            self.assertLessEqual(k_cond[idx][idx], k_cc[idx][idx] + 1e-12)

    def test_07_joint_gram_matrix_strictly_psd(self) -> None:
        cands, incs, _ = sck.build_formal_conjectures_tuzak5_benchmark()
        c_vecs, i_vecs, _, _ = sck.build_multichannel_feature_vectors(cands, incs)
        joint_vecs = list(c_vecs) + list(i_vecs)
        joint_gram = sck.compute_gram_matrix(joint_vecs, joint_vecs)
        evals = sck.jacobi_eigenvalues_symmetric(joint_gram)
        self.assertGreaterEqual(min(evals), -1e-12)

    def test_08_permutation_invariance_candidates_and_incumbents(self) -> None:
        cands, incs, _ = sck.build_formal_conjectures_tuzak5_benchmark()
        c_vecs, i_vecs, _, _ = sck.build_multichannel_feature_vectors(cands, incs)
        k_cond = sck.compute_schur_conditional_kernel(
            sck.compute_gram_matrix(c_vecs, c_vecs),
            sck.compute_gram_matrix(c_vecs, i_vecs),
            sck.compute_gram_matrix(i_vecs, i_vecs),
        )
        base_ids = [cands[i].cand_id for i in sck.select_conditional_map_kdpp(cands, k_cond, 5)]

        rng = random.Random(20261205)
        for _ in range(10):
            perm_c = list(range(len(cands)))
            perm_i = list(range(len(incs)))
            rng.shuffle(perm_c)
            rng.shuffle(perm_i)
            shuf_c = [cands[p] for p in perm_c]
            shuf_i = [incs[q] for q in perm_i]
            sc_v, si_v, _, _ = sck.build_multichannel_feature_vectors(shuf_c, shuf_i)
            sk_cond = sck.compute_schur_conditional_kernel(
                sck.compute_gram_matrix(sc_v, sc_v),
                sck.compute_gram_matrix(sc_v, si_v),
                sck.compute_gram_matrix(si_v, si_v),
            )
            shuf_ids = [shuf_c[i].cand_id for i in sck.select_conditional_map_kdpp(shuf_c, sk_cond, 5)]
            self.assertEqual(shuf_ids, base_ids)

    def test_09_exact_rank1_clone_formula(self) -> None:
        for ridge in (1e-2, 1e-4, 1e-6):
            k_cond = sck.compute_schur_conditional_kernel([[1.0]], [[1.0]], [[1.0]], ridge=ridge)
            expected = ridge / (1.0 + ridge)
            self.assertAlmostEqual(k_cond[0][0], expected, places=12)

    def test_10_exact_2x2_incumbent_schur_formula(self) -> None:
        r = 0.6
        c1, c2 = 0.5, 0.4
        lam = 0.05
        k_cond = sck.compute_schur_conditional_kernel([[1.0]], [[c1, c2]], [[1.0, r], [r, 1.0]], ridge=lam)
        det = (1.0 + lam) ** 2 - r * r
        quad = ((1.0 + lam) * c1 * c1 - 2.0 * r * c1 * c2 + (1.0 + lam) * c2 * c2) / det
        self.assertAlmostEqual(k_cond[0][0], 1.0 - quad, places=12)

    def test_11_empty_incumbents_equals_unconditional(self) -> None:
        k_cc = [[1.0, 0.25], [0.25, 1.0]]
        k_cond = sck.compute_schur_conditional_kernel(k_cc, [[], []], [], ridge=1e-6)
        self.assertEqual(k_cond, k_cc)

    def test_12_orthogonal_same_file_minimal_deflation(self) -> None:
        cands, incs, _ = sck.build_formal_conjectures_tuzak5_benchmark()
        c_vecs, i_vecs, _, _ = sck.build_multichannel_feature_vectors(cands, incs)
        k_cond = sck.compute_schur_conditional_kernel(
            sck.compute_gram_matrix(c_vecs, c_vecs),
            sck.compute_gram_matrix(c_vecs, i_vecs),
            sck.compute_gram_matrix(i_vecs, i_vecs),
        )
        # Candidate 0 collides with PR-8439; Candidate 2 is in same file 554.lean but orthogonal!
        self.assertLess(k_cond[0][0], 0.40)
        self.assertGreater(k_cond[2][2], 0.80)
        self.assertGreater(k_cond[2][2] - k_cond[0][0], 0.45)

    def test_13_vendi_orthonormal_exact_identity(self) -> None:
        for m in (1, 2, 4, 6):
            eye = [[1.0 if i == j else 0.0 for j in range(m)] for i in range(m)]
            vs1, vs2 = sck.compute_vendi_scores(eye)
            self.assertAlmostEqual(vs1, float(m), places=10)
            self.assertAlmostEqual(vs2, float(m), places=10)

    def test_14_vendi_complete_clone_collapse_is_one(self) -> None:
        ones = [[1.0 for _ in range(5)] for _ in range(5)]
        vs1, vs2 = sck.compute_vendi_scores(ones)
        self.assertAlmostEqual(vs1, 1.0, places=10)
        self.assertAlmostEqual(vs2, 1.0, places=10)

    def test_15_python_ast_wl2_extraction_distinguishes_calls(self) -> None:
        c1 = sck.extract_python_or_lean_wl2_tokens("def f(x):\n    return sin(x)\n")
        c2 = sck.extract_python_or_lean_wl2_tokens("def f(x):\n    return cos(x)\n")
        self.assertIn("py1:Call:sin", c1)
        self.assertIn("py1:Call:cos", c2)
        self.assertNotEqual(c1, c2)

    def test_16_lean_wl2_extraction_captures_quantifiers(self) -> None:
        ctr_ln = sck.extract_python_or_lean_wl2_tokens("∀ n : ℕ, 1 ≤ n → n + 1 ≥ 2")
        self.assertIn("ln1:∀", ctr_ln)
        self.assertIn("ln2:∀->≤", ctr_ln)

    def test_17_invalid_hyperparameters_rejected(self) -> None:
        cands, _, _ = sck.build_formal_conjectures_tuzak5_benchmark()
        eye = [[1.0 if i == j else 0.0 for j in range(len(cands))] for i in range(len(cands))]
        with self.assertRaises(ValueError):
            sck.compute_schur_conditional_kernel([[1.0]], [[0.0]], [[1.0]], ridge=0.0)
        with self.assertRaises(ValueError):
            sck.compute_schur_conditional_kernel([[1.0]], [[0.0]], [[1.0]], ridge=math.nan)
        with self.assertRaises(ValueError):
            sck.select_conditional_map_kdpp(cands, eye, k_select=-1)
        with self.assertRaises(ValueError):
            sck.select_conditional_map_kdpp(cands, eye, k_select=2, beta=-0.1)
        with self.assertRaises(ValueError):
            sck.select_conditional_map_kdpp(cands, eye, k_select=2, eps=math.inf)

    def test_18_non_psd_incumbent_matrix_rejected(self) -> None:
        with self.assertRaises(ValueError):
            sck.cholesky_lower([[1.0, 2.0], [2.0, 1.0]], jitter=0.0)

    def test_19_edge_k_zero_and_k_exceeds_n(self) -> None:
        cands, _, _ = sck.build_formal_conjectures_tuzak5_benchmark()
        eye = [[1.0 if i == j else 0.0 for j in range(len(cands))] for i in range(len(cands))]
        self.assertEqual(sck.select_conditional_map_kdpp(cands, eye, k_select=0), [])
        all_sel = sck.select_conditional_map_kdpp(cands, eye, k_select=99)
        self.assertEqual(len(all_sel), len(cands))

    def test_20_tie_breaking_deterministic_on_identical_scores(self) -> None:
        cands = [
            sck.CandidateSpec("Z_last", "f1", "x + 1", "item", cost=1.0),
            sck.CandidateSpec("A_first", "f2", "x + 2", "item", cost=1.0),
            sck.CandidateSpec("M_mid", "f3", "x + 3", "item", cost=1.0),
        ]
        eye = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
        sel = sck.select_conditional_map_kdpp(cands, eye, k_select=2)
        self.assertEqual([cands[i].cand_id for i in sel], ["A_first", "M_mid"])

    def test_21_anti_cone_collapse_ubiquitous_centering(self) -> None:
        shared = "def wrap(ctx0, ctx1, ctx2):\n    return "
        cands = [
            sck.CandidateSpec("core_sin", "m1", shared + "sin(x)", "trig harmonic wave"),
            sck.CandidateSpec("core_gcd", "m2", shared + "gcd(a, b) % p", "modular prime residue"),
            sck.CandidateSpec("core_mat", "m3", shared + "matmul(U, V)", "spectral matrix rank"),
            sck.CandidateSpec("core_bfs", "m4", shared + "bfs_queue(G, r)", "graph shortest path"),
        ]
        c_vecs, _, _, _ = sck.build_multichannel_feature_vectors(cands, [])
        k_cc = sck.compute_gram_matrix(c_vecs, c_vecs)
        vs1, vs2 = sck.compute_vendi_scores(k_cc)
        self.assertGreater(vs1, 3.85)
        self.assertGreater(vs2, 3.75)

    def test_22_incumbent_with_ast_snippet_uses_all_three_channels(self) -> None:
        cands = [
            sck.CandidateSpec("cand_clone", "mod_a", "def f(x):\n    return sin(x) + 1\n", "sine shift"),
            sck.CandidateSpec("cand_orth", "mod_b", "def g(a, b):\n    return gcd(a, b)\n", "prime gcd"),
        ]
        incs = [
            sck.IncumbentSpec("PR-AST", "mod_a", "sine shift", ast_snippet="def f(x):\n    return sin(x) + 1\n")
        ]
        c_vecs, i_vecs, _, _ = sck.build_multichannel_feature_vectors(cands, incs)
        k_cond = sck.compute_schur_conditional_kernel(
            sck.compute_gram_matrix(c_vecs, c_vecs),
            sck.compute_gram_matrix(c_vecs, i_vecs),
            sck.compute_gram_matrix(i_vecs, i_vecs),
            ridge=1e-6,
        )
        self.assertLess(k_cond[0][0], 1e-5)
        self.assertGreater(k_cond[1][1], 0.90)


if __name__ == "__main__":
    unittest.main()
