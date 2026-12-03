# SPDX-License-Identifier: MIT
"""
Unit tests for CONJ-ALPESS-SF-01 Sunflower Core-Dominance Pruning,
Exact WDP + VCG-Clarke DSIC/IR invariance, OEIS-free non-empty-core 3-sunflower
sequence b(n) = ((5^n + 5*2^n) - (4^n + 3*3^n + 2))/6, and 1000-leaf Merkle Shared-Cone counts.
"""
import unittest
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.conj_alpess_sf01_sunflower_vcg_merkle_gate import (
    FreightBid,
    solve_exact_wdp,
    compute_vcg_clarke_payments,
    prune_sunflower_core_dominated,
    nonempty_core_3sunflower_count,
    brute_force_nonempty_core_3sunflower_count,
    merkle_cone_dedup_digest_counts,
)


class TestConjAlpessSf01SunflowerVcgMerkle(unittest.TestCase):
    def test_sunflower_pruning_preserves_wdp_and_vcg_clarke_payments(self) -> None:
        sunflower_bids = [
            FreightBid("sf1", "carrier_A", 0b00001 | (1 << 5), 1800),
            FreightBid("sf2", "carrier_B", 0b00001 | (1 << 6), 1650),
            FreightBid("sf3", "carrier_C", 0b00001 | (1 << 7), 1400),
            FreightBid("sf4", "carrier_D", 0b00001 | (1 << 8), 1250),
            FreightBid("sf5", "carrier_E", 0b00001 | (1 << 9), 1100),
        ]
        other_bids = [
            FreightBid("cor1", "carrier_F", 0b00110, 1500),
            FreightBid("cor2", "carrier_G", 0b11000, 1750),
            FreightBid("cor3", "carrier_H", 0b01100, 1600),
        ]
        full_bids = sunflower_bids + other_bids
        other_union = 0b00001 | 0b00110 | 0b11000 | 0b01100
        pruned_bids = prune_sunflower_core_dominated(full_bids, other_union)

        self.assertLess(len(pruned_bids), len(full_bids))
        w_full, alloc_full = solve_exact_wdp(full_bids)
        w_pruned, alloc_pruned = solve_exact_wdp(pruned_bids)
        self.assertEqual(w_full, w_pruned)
        self.assertEqual([b.bid_id for b in alloc_full], [b.bid_id for b in alloc_pruned])

        vcg_full = compute_vcg_clarke_payments(full_bids)
        vcg_pruned = compute_vcg_clarke_payments(pruned_bids)
        self.assertEqual(vcg_full, vcg_pruned)
        for bidder, info in vcg_pruned.items():
            self.assertGreaterEqual(info["utility_usd"], 0, f"IR violated for {bidder}")
            self.assertGreaterEqual(info["clarke_payment_usd"], 0, f"NPT violated for {bidder}")

    def test_oeis_candidate_nonempty_core_3sunflower_closed_form_vs_bruteforce(self) -> None:
        expected = {3: 3, 4: 34, 5: 255, 6: 1610, 7: 9303, 8: 51114, 9: 272415, 10: 1424170, 11: 7352103}
        for n, exp_val in expected.items():
            self.assertEqual(nonempty_core_3sunflower_count(n), exp_val)
        for n in (3, 4, 5):
            self.assertEqual(brute_force_nonempty_core_3sunflower_count(n), nonempty_core_3sunflower_count(n))

    def test_merkle_1000_cone_dedup_savings(self) -> None:
        counts = merkle_cone_dedup_digest_counts(1000)
        self.assertEqual(counts["tree_depth"], 10)
        self.assertEqual(counts["internal_sha256_individual"], 10000)
        self.assertEqual(counts["internal_sha256_shared_cone"], 1001)
        self.assertEqual(counts["saved_internal_sha256"], 8999)
        self.assertEqual(counts["total_sha256_shared_cone"], 2001)


if __name__ == "__main__":
    unittest.main()
