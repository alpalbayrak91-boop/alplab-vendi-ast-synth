# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for Interval Transversal Matroid Catalan Automaton & Vendi-AST Slack Oracle."""

from __future__ import annotations

import os
import random
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))

from alplab_vendi_ast_synth.interval_transversal_matroid_vendi import (
    IntervalMatroidSlackOracle,
    compute_irreducible_bases,
    exhaustive_hall_sdr_census,
    has_sdr_augmenting,
    interval_matroid_catalan_census,
    vendi_interval_sdr_select,
    vendi_score_from_gram,
)


class TestIntervalTransversalMatroidVendi(unittest.TestCase):
    def test_cross_oracle_exhaustive_vs_catalan_n0_to_5(self) -> None:
        census = interval_matroid_catalan_census(5)
        for n in range(6):
            brute = exhaustive_hall_sdr_census(n)
            self.assertEqual(census["bases"][n], brute["bases"], f"bases mismatch at n={n}")
            self.assertEqual(
                census["independent_sets"][n],
                brute["independent_sets"],
                f"independent_sets mismatch at n={n}",
            )
            if n >= 1:
                self.assertEqual(
                    census["cut_connected_bases"][n - 1],
                    brute["cut_connected_bases"],
                    f"cut_connected mismatch at n={n}",
                )
                self.assertEqual(
                    compute_irreducible_bases(n),
                    brute["irreducible_bases"],
                    f"irreducible mismatch at n={n}",
                )

    def test_oeis_candidates_exact_12_terms_and_catalan_states(self) -> None:
        census = interval_matroid_catalan_census(11)
        expected_bases = [
            1,
            1,
            3,
            18,
            171,
            2262,
            38575,
            806760,
            19991562,
            572509234,
            18595355384,
            675135880692,
        ]
        expected_indep = [
            1,
            2,
            7,
            40,
            344,
            4124,
            64684,
            1263908,
            29652592,
            812444556,
            25452564483,
            896923715434,
        ]
        expected_cut_connected = [
            1,
            2,
            13,
            134,
            1882,
            33453,
            719927,
            18201170,
            528814642,
            17360851711,
            635481217644,
        ]
        expected_catalan = [1, 2, 5, 14, 42, 132, 429, 1430, 4862, 16796, 58786, 208012]
        self.assertEqual(census["bases"], expected_bases)
        self.assertEqual(census["independent_sets"], expected_indep)
        self.assertEqual(census["cut_connected_bases"], expected_cut_connected)
        self.assertEqual(census["catalan_state_counts"], expected_catalan)

    def test_renewal_identity_and_cayley_graphic_gap(self) -> None:
        census = interval_matroid_catalan_census(9)
        b = census["bases"]
        p = census["cut_connected_bases"]
        delta = census["non_graphic_cyclic_bases"]
        for n in range(1, 10):
            self.assertEqual(b[n], sum(p[k - 1] * b[n - k] for k in range(1, n + 1)))
            self.assertEqual(delta[n], b[n] - (n + 1) ** (n - 1))
        self.assertEqual(delta[:5], [0, 0, 0, 2, 46])
        witness_1 = [(1, 1), (2, 3), (1, 3)]
        witness_2 = [(1, 2), (3, 3), (1, 3)]
        self.assertTrue(has_sdr_augmenting(witness_1, 3))
        self.assertTrue(has_sdr_augmenting(witness_2, 3))

    def test_irreducible_bases_sequence_prefix(self) -> None:
        irr = [compute_irreducible_bases(n) for n in range(1, 9)]
        self.assertEqual(irr, [1, 0, 1, 9, 117, 1989, 41748, 1041384])

    def test_slack_oracle_matches_augmenting_path_exact(self) -> None:
        rng = random.Random(20261205)
        for n in (8, 14, 20):
            spans = [(a, d) for a in range(1, n + 1) for d in range(a, n + 1)]
            for _ in range(5):
                rng.shuffle(spans)
                oracle = IntervalMatroidSlackOracle(n)
                selected = []
                for a, d in spans:
                    expected = has_sdr_augmenting(selected + [(a, d)], n)
                    actual = oracle.can_add(a, d)
                    self.assertEqual(actual, expected)
                    if actual:
                        oracle.add(a, d)
                        selected.append((a, d))
                self.assertEqual(len(selected), n)

    def test_vendi_interval_sdr_select_valid_and_diverse(self) -> None:
        n = 10
        spans = [(a, d) for a in range(1, n + 1) for d in range(a, n + 1)]
        embeddings = []
        weights = []
        for idx, (a, d) in enumerate(spans):
            vec = [0.0] * 6
            vec[idx % 6] = 1.0
            vec[(d - a) % 6] += 0.35
            embeddings.append(vec)
            weights.append(0.05 * (d - a + 1))

        res = vendi_interval_sdr_select(
            n=n,
            spans=spans,
            embeddings=embeddings,
            quality_weights=weights,
            target_k=n,
            vendi_weight=1.5,
        )
        chosen_spans = res["chosen_spans"]
        self.assertEqual(len(chosen_spans), n)
        self.assertTrue(has_sdr_augmenting(chosen_spans, n))
        self.assertGreater(res["vendi_score"], 2.5)
        ident4 = [[1.0 if i == j else 0.0 for j in range(4)] for i in range(4)]
        self.assertAlmostEqual(vendi_score_from_gram(ident4), 4.0, places=9)


if __name__ == "__main__":
    unittest.main()
