# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for interval_circuit_exchange_vendi_v76 (KONU-4-ONCU-ARGE-VITRIN)."""
from __future__ import annotations

from itertools import combinations
import pathlib
import sys
import unittest

SRC_DIR = pathlib.Path(__file__).resolve().parents[1] / "src"
if SRC_DIR.is_dir() and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

try:
    from alplab_vendi_ast_synth.interval_circuit_exchange_vendi_v76 import (
        VERIFIED_C_1_TO_13,
        VERIFIED_S_1_TO_14,
        IntervalMatroidCircuitExchangeOracle,
        direct_circuit_bruteforce_census,
        dyck_bitmask_matroid_census,
        has_sdr_bipartite,
        konu4_interval_circuit_exchange_gate_bps,
        run_circuit_exchange_vs_greedy_benchmark,
        verify_pure_ast_gate_v76,
    )
except ImportError:
    from interval_circuit_exchange_vendi_v76 import (  # type: ignore[no-redef]
        VERIFIED_C_1_TO_13,
        VERIFIED_S_1_TO_14,
        IntervalMatroidCircuitExchangeOracle,
        direct_circuit_bruteforce_census,
        dyck_bitmask_matroid_census,
        has_sdr_bipartite,
        konu4_interval_circuit_exchange_gate_bps,
        run_circuit_exchange_vs_greedy_benchmark,
        verify_pure_ast_gate_v76,
    )


class TestIntervalCircuitExchangeVendiV76(unittest.TestCase):
    def test_pure_ast_gate_and_dunder_immunity(self) -> None:
        self.assertTrue(verify_pure_ast_gate_v76())
        self.assertEqual(konu4_interval_circuit_exchange_gate_bps.__code__.co_names, ())

        class SpoofInt(int):
            pass

        hits = 0

        class Hostile:
            def __int__(self) -> int:
                nonlocal hits
                hits += 1
                return 80

            def __eq__(self, other: object) -> bool:
                nonlocal hits
                hits += 1
                return True

        for bad in (None, True, False, 80.0, "80", SpoofInt(80), Hostile()):
            self.assertEqual(
                konu4_interval_circuit_exchange_gate_bps(bad, 80, 80, 80, 80, 80),
                -34000,
            )
        self.assertEqual(hits, 0)
        self.assertEqual(konu4_interval_circuit_exchange_gate_bps(-1, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(konu4_interval_circuit_exchange_gate_bps(59, 80, 80, 80, 80, 80), -27000)
        self.assertEqual(konu4_interval_circuit_exchange_gate_bps(60, 60, 60, 60, 60, 60), 6400)
        self.assertEqual(konu4_interval_circuit_exchange_gate_bps(100, 100, 100, 100, 100, 100), 68800)

    def test_dyck_automaton_matches_direct_bruteforce_and_shift_duality(self) -> None:
        census = dyck_bitmask_matroid_census(7)
        self.assertEqual(
            census["bases_0_to_n"],
            [1, 1, 3, 18, 171, 2262, 38575, 806760],
        )
        self.assertEqual(
            census["independent_sets_0_to_n"],
            [1, 2, 7, 40, 344, 4124, 64684, 1263908],
        )
        self.assertEqual(
            census["cut_connected_1_to_n"],
            [1, 2, 13, 134, 1882, 33453, 719927],
        )
        self.assertEqual(
            census["irreducible_1_to_n_plus_1"],
            list(VERIFIED_S_1_TO_14[:8]),
        )
        self.assertEqual(
            census["total_circuits_1_to_n"],
            list(VERIFIED_C_1_TO_13[:7]),
        )

        for n in range(1, 7):
            brute = direct_circuit_bruteforce_census(n)
            self.assertEqual(brute["total_circuits"], VERIFIED_C_1_TO_13[n - 1])
            if n >= 2:
                self.assertEqual(brute["spanning_circuits"], VERIFIED_S_1_TO_14[n])

        for idx in range(len(VERIFIED_C_1_TO_13) - 2):
            lhs = VERIFIED_C_1_TO_13[idx + 2] + VERIFIED_C_1_TO_13[idx]
            rhs = 2 * VERIFIED_C_1_TO_13[idx + 1] + VERIFIED_S_1_TO_14[idx + 3]
            self.assertEqual(lhs, rhs)

    def test_exhaustive_t4_fundamental_circuit_and_swap_oracle(self) -> None:
        n = 4
        all_spans = [(a, d) for a in range(1, n + 1) for d in range(a, n + 1)]
        checked_dep_pairs = 0
        for k in range(1, n + 1):
            for comb in combinations(all_spans, k):
                if not has_sdr_bipartite(comb):
                    continue
                oracle = IntervalMatroidCircuitExchangeOracle(n)
                for a, d in comb:
                    oracle.add(a, d)
                comb_set = set(comb)
                for e in all_spans:
                    if e in comb_set:
                        continue
                    can_ext = has_sdr_bipartite(list(comb) + [e])
                    self.assertEqual(oracle.can_add(*e), can_ext)
                    if can_ext:
                        continue
                    checked_dep_pairs += 1
                    expected_pos = [
                        pos
                        for pos in range(len(comb))
                        if has_sdr_bipartite([comb[i] for i in range(len(comb)) if i != pos] + [e])
                    ]
                    got_pos = oracle.fundamental_circuit_positions(*e)
                    self.assertEqual(got_pos, expected_pos)
                    p0 = got_pos[0]
                    removed = oracle.swap(p0, *e)
                    self.assertEqual(removed, comb[p0])
                    self.assertTrue(has_sdr_bipartite(oracle.selected))
                    oracle.swap(p0, *removed)
                    self.assertEqual(oracle.selected, list(comb))
        self.assertEqual(checked_dep_pairs, 1170)

    def test_benchmark_adversarial_escape_and_vendi_floor(self) -> None:
        rep = run_circuit_exchange_vs_greedy_benchmark(n_instances=64, seed=20261205)
        trap = rep["adversarial_trap_n5"]
        self.assertGreaterEqual(trap["swaps_performed"], 1)
        self.assertAlmostEqual(trap["vendi_score"], 5.0, places=5)
        self.assertLess(trap["greedy_vendi_score"], 4.6)
        self.assertGreater(trap["objective"], trap["greedy_objective"] + 0.8)

        b64 = rep["seeded_64_benchmark"]
        self.assertEqual(b64["regressions"], 0)
        self.assertGreater(b64["strict_improvement_instances"], 0)
        self.assertGreaterEqual(b64["mean_exchange_vendi_score"], 3.0)
        self.assertGreater(b64["mean_exchange_objective"], b64["mean_greedy_objective"])


if __name__ == "__main__":
    unittest.main()
