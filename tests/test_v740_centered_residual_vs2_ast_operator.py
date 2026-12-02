# SPDX-License-Identifier: MIT
import unittest

from alplab_vendi_ast_synth.centered_residual_vs2_ast_operator_v74 import (
    BENCHMARK_BASE,
    BENCHMARK_CANDIDATES,
    deduplicate_active_residuals,
    evaluate_ast_pool,
    vendi_vs2_from_gram,
    wl2_ast_histogram,
)


class TestV740CenteredResidualVS2AstOperator(unittest.TestCase):
    def test_benchmark_recovers_from_cone_collapse(self):
        res = evaluate_ast_pool(BENCHMARK_BASE, BENCHMARK_CANDIDATES, target_vs2=3.0)
        self.assertEqual(res['pool_size'], 6)
        self.assertEqual(res['unique_active_count'], 6)
        self.assertEqual(res['zero_edit_count'], 0)
        self.assertEqual(res['duplicate_clone_count'], 0)
        self.assertFalse(res['raw_gate_pass'])
        self.assertLess(res['raw_wl2_vs2'], 1.5)
        self.assertFalse(res['uncentered_gate_pass'])
        self.assertTrue(res['centered_gate_pass'], f'Expected centered recovery >=3.0: {res}')
        self.assertAlmostEqual(res['centered_residual_vs2'], 3.395177, places=6)
        self.assertGreaterEqual(res['centered_min_eig'], -1e-9)

    def test_identical_pool_zero_centered_diversity(self):
        cands = [BENCHMARK_CANDIDATES[0]] * 5
        res = evaluate_ast_pool(BENCHMARK_BASE, cands, target_vs2=3.0)
        self.assertEqual(res['unique_active_count'], 1)
        self.assertEqual(res['duplicate_clone_count'], 4)
        self.assertEqual(res['centered_residual_vs2'], 0.0)
        self.assertFalse(res['centered_gate_pass'])

    def test_identity_gram_equals_n(self):
        eye4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        vs2, min_eig = vendi_vs2_from_gram(eye4)
        self.assertAlmostEqual(vs2, 4.0, places=6)
        self.assertAlmostEqual(min_eig, 1.0, places=6)

    def test_non_psd_matrix_rejected(self):
        bad = [[1.0, 2.0], [2.0, 1.0]]
        vs2, min_eig = vendi_vs2_from_gram(bad)
        self.assertEqual(vs2, -1.0)
        self.assertLess(min_eig, 0.0)

    def test_wl2_deterministic_across_calls(self):
        h1 = wl2_ast_histogram(BENCHMARK_CANDIDATES[2])
        h2 = wl2_ast_histogram(BENCHMARK_CANDIDATES[2])
        self.assertEqual(h1, h2)

    def test_empty_gram(self):
        self.assertEqual(vendi_vs2_from_gram([]), (0.0, 0.0))

    def test_sg1_unedited_base_stub_injection_blocked(self):
        sub4 = [BENCHMARK_CANDIDATES[i] for i in (1, 3, 4, 5)]
        res_clean = evaluate_ast_pool(BENCHMARK_BASE, sub4, target_vs2=3.0)
        self.assertFalse(res_clean['centered_gate_pass'])
        self.assertLess(res_clean['centered_residual_vs2'], 3.0)
        res_padded = evaluate_ast_pool(BENCHMARK_BASE, sub4 + [BENCHMARK_BASE, BENCHMARK_BASE], target_vs2=3.0)
        self.assertEqual(res_padded['zero_edit_count'], 2)
        self.assertEqual(res_padded['centered_residual_vs2'], res_clean['centered_residual_vs2'])
        self.assertFalse(res_padded['centered_gate_pass'])

    def test_sg2_unreachable_dead_code_after_return_rejected(self):
        dead_cands = [
            BENCHMARK_BASE + '    a = [x for x in ()]\n',
            BENCHMARK_BASE + '    try:\n        pass\n    except Exception:\n        pass\n',
            BENCHMARK_BASE + '    class _Dead:\n        pass\n',
            BENCHMARK_BASE + '    while False:\n        break\n',
            BENCHMARK_BASE + '    if False:\n        for z in range(5):\n            pass\n',
            BENCHMARK_BASE + '    """dead literal"""\n    pass\n',
        ]
        res = evaluate_ast_pool(BENCHMARK_BASE, dead_cands, target_vs2=3.0)
        self.assertEqual(res['unique_active_count'], 0)
        self.assertEqual(res['zero_edit_count'], 6)
        self.assertEqual(res['centered_residual_vs2'], 0.0)
        self.assertFalse(res['centered_gate_pass'])

    def test_sg3_sybil_exact_and_collinear_clone_invariance(self):
        sub5 = BENCHMARK_CANDIDATES[:5]
        res_base = evaluate_ast_pool(BENCHMARK_BASE, sub5, target_vs2=3.0)
        res_dup = evaluate_ast_pool(BENCHMARK_BASE, sub5 + [sub5[0], sub5[2]], target_vs2=3.0)
        self.assertEqual(res_dup['duplicate_clone_count'], 2)
        self.assertEqual(res_dup['centered_residual_vs2'], res_base['centered_residual_vs2'])
        u, z, d = deduplicate_active_residuals([{'a': 1.0, 'b': -2.0}, {'a': 3.0, 'b': -6.0}, {}])
        self.assertEqual(len(u), 1)
        self.assertEqual(z, 1)
        self.assertEqual(d, 1)

    def test_simplex_three_candidate_pool_cannot_pass_gate3(self):
        ortho3 = [
            'def f(n):\n    while n > 0:\n        n -= 1\n    return n\n',
            'def f(n):\n    try:\n        return [x for x in ()][0]\n    except IndexError:\n        return n\n',
            'def f(n):\n    class C:\n        def m(self):\n            return 1\n    return C().m()\n',
        ]
        res = evaluate_ast_pool('def f(n):\n    return n\n', ortho3, target_vs2=3.0)
        self.assertLessEqual(res['centered_residual_vs2'], 2.0 + 1e-6)
        self.assertFalse(res['centered_gate_pass'])

    def test_ec4_large_242x242_indefinite_block_rejected_past_120_rotations(self):
        n_big = 242
        big_bad = [[0.0] * n_big for _ in range(n_big)]
        for b in range(120):
            i0 = 2 * b
            big_bad[i0][i0] = big_bad[i0 + 1][i0 + 1] = 1.0
            big_bad[i0][i0 + 1] = big_bad[i0 + 1][i0] = 0.9
        big_bad[240][240] = big_bad[241][241] = 0.5
        big_bad[240][241] = big_bad[241][240] = 0.8
        vs2, min_eig = vendi_vs2_from_gram(big_bad)
        self.assertEqual(vs2, -1.0)
        self.assertAlmostEqual(min_eig, -0.3, places=6)

    def test_ec4_nan_and_inf_gram_rejected_fail_closed(self):
        vs_nan, _ = vendi_vs2_from_gram([[float('nan'), 0.0], [0.0, 1.0]])
        vs_inf, _ = vendi_vs2_from_gram([[1.0, float('inf')], [float('inf'), 1.0]])
        self.assertEqual(vs_nan, -1.0)
        self.assertEqual(vs_inf, -1.0)

    def test_ec4_ragged_gram_rejected_fail_closed(self):
        vs_rag, _ = vendi_vs2_from_gram([[1.0, 0.0], [1.0]])
        self.assertEqual(vs_rag, -1.0)


if __name__ == '__main__':
    unittest.main()
