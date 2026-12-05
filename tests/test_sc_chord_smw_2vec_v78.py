# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for sc_chord_smw_2vec_v78 (zero external dependencies)."""

from __future__ import annotations

from fractions import Fraction
import unittest

from alplab_vendi_ast_synth.sc_chord_smw_2vec_v78 import (
    A000055_N4_20,
    A_CROWN_N4_18,
    A_EP_REV_N4_20,
    A_OVERTAKE_N4_18,
    U_LEADER_N4_20,
    broom_b11_3_edges,
    build_adj_list,
    certified_rational_sc_diff_sign,
    compute_all_sc_symnorm,
    enumerate_sc_chord_census_small,
    generate_nonisomorphic_free_trees,
    smw_endpoint_resolvent_identity_check,
    two_vector_symnorm_sc_diff,
)


class TestSubgraphCentralityChordSmw2Vec(unittest.TestCase):
    def test_census_constants_lengths_and_monotonicity(self) -> None:
        self.assertEqual(len(A000055_N4_20), 17)
        self.assertEqual(len(U_LEADER_N4_20), 17)
        self.assertEqual(len(A_CROWN_N4_18), 15)
        self.assertEqual(len(A_OVERTAKE_N4_18), 15)
        self.assertEqual(len(A_EP_REV_N4_20), 17)
        for idx in range(15):
            self.assertLessEqual(A_CROWN_N4_18[idx], A_OVERTAKE_N4_18[idx])
            self.assertLessEqual(A_OVERTAKE_N4_18[idx], U_LEADER_N4_20[idx])
        self.assertEqual(A_EP_REV_N4_20[11:], (1, 2, 7, 20, 61, 184))

    def test_exhaustive_small_n4_to_n9_matches_published_sequences(self) -> None:
        for n in range(4, 10):
            idx = n - 4
            row = enumerate_sc_chord_census_small(n)
            self.assertEqual(row["trees"], A000055_N4_20[idx])
            self.assertEqual(row["u_leader"], U_LEADER_N4_20[idx])
            self.assertEqual(row["a_crown"], A_CROWN_N4_18[idx])
            self.assertEqual(row["a_overtake"], A_OVERTAKE_N4_18[idx])
            self.assertEqual(row["a_ep_rev"], A_EP_REV_N4_20[idx])

    def test_two_vector_matches_full_symnorm_matrix(self) -> None:
        trees = generate_nonisomorphic_free_trees(8)
        self.assertEqual(len(trees), 23)
        for edges in trees:
            edge_set = {(min(a, b), max(a, b)) for a, b in edges}
            for u in range(8):
                for v in range(u + 1, 8):
                    if (u, v) in edge_set:
                        continue
                    p_edges = list(edges) + [(u, v)]
                    sc_all = compute_all_sc_symnorm(8, p_edges, half_steps=16)
                    diff_2v = two_vector_symnorm_sc_diff(8, p_edges, u, v, half_steps=16)
                    self.assertAlmostEqual(sc_all[u] - sc_all[v], diff_2v, places=13)

    def test_smw_resolvent_factorization_exact_rational(self) -> None:
        for p in range(1, 7):
            for q in range(1, 7):
                guu = Fraction(p, 11)
                gvv = Fraction(q, 13)
                guv = Fraction(p + q, 29)
                lhs, rhs = smw_endpoint_resolvent_identity_check(guu, gvv, guv)
                self.assertEqual(lhs, rhs)

    def test_fourth_moment_degree_amplification_law_on_all_n8_trees(self) -> None:
        trees = generate_nonisomorphic_free_trees(8)
        for edges in trees:
            adj_t = build_adj_list(8, edges)
            edge_set = {(min(a, b), max(a, b)) for a, b in edges}
            for u in range(8):
                for v in range(u + 1, 8):
                    if (u, v) in edge_set:
                        continue
                    adj_p = build_adj_list(8, list(edges) + [(u, v)])

                    def walk4(adj: list[list[int]], src: int) -> int:
                        vec = [0] * 8
                        vec[src] = 1
                        for _ in range(4):
                            vec = [sum(vec[nbr] for nbr in adj[i]) for i in range(8)]
                        return vec[src]

                    diff_t4 = walk4(adj_t, u) - walk4(adj_t, v)
                    diff_p4 = walk4(adj_p, u) - walk4(adj_p, v)
                    deg_diff = len(adj_t[u]) - len(adj_t[v])
                    self.assertEqual(diff_p4 - diff_t4, deg_diff)

    def test_goldilocks_broom_b_k_3_isolated_crossover_at_k11(self) -> None:
        n15, edges15, chord15 = broom_b11_3_edges()
        self.assertEqual(n15, 15)
        self.assertEqual(chord15, (2, 4))
        for k in (9, 10, 11, 12, 13):
            n = k + 4
            t_edges = [(0, 1), (1, 2), (2, 3)] + [(0, 4 + i) for i in range(k)]
            p_edges = list(t_edges) + [(2, 4)]
            s_t, _, _ = certified_rational_sc_diff_sign(n, t_edges, 2, 4, order=20)
            s_p, _, _ = certified_rational_sc_diff_sign(n, p_edges, 2, 4, order=20)
            if k <= 10:
                self.assertEqual((s_t, s_p), (1, 1))
            elif k == 11:
                self.assertEqual((s_t, s_p), (-1, 1))
            else:
                self.assertEqual((s_t, s_p), (-1, -1))


if __name__ == "__main__":
    unittest.main()
