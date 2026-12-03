# SPDX-License-Identifier: MIT
"""
KONU-4-ONCU-ARGE-VITRIN | HIBRIT-KESIF-202612031037-64F3B8 | IS-AALPESS-F3A112
CONJ-ALPESS-SF-01: 3-Bacakli Navlun Paketlerinde Aycicegi Klik Baskilama,
Kesin Dal-ve-Sinir WDP + VCG-Clarke DSIC/IR Korunumu ve OEIS-Disi 3-Aycicegi Sayaci.
Maliyet: 0.0000 USD (sifir para sembolu).
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Dict, List, Set, Tuple
import hashlib


@dataclass(frozen=True)
class FreightBid:
    bid_id: str
    bidder_id: str
    edge_mask: int
    value_usd: int


def solve_exact_wdp(bids: List[FreightBid]) -> Tuple[int, Tuple[FreightBid, ...]]:
    """Exact branch-and-bound winner determination problem (WDP) over edge bitmasks."""
    ordered = sorted(bids, key=lambda b: (-b.value_usd, b.bid_id))
    best_val = 0
    best_alloc: Tuple[FreightBid, ...] = ()

    suffix_sum = [0] * (len(ordered) + 1)
    for i in range(len(ordered) - 1, -1, -1):
        suffix_sum[i] = suffix_sum[i + 1] + max(0, ordered[i].value_usd)

    def dfs(idx: int, used_mask: int, cur_val: int, cur_alloc: List[FreightBid]) -> None:
        nonlocal best_val, best_alloc
        if cur_val > best_val:
            best_val = cur_val
            best_alloc = tuple(cur_alloc)
        if idx >= len(ordered) or cur_val + suffix_sum[idx] <= best_val:
            return
        b = ordered[idx]
        if b.value_usd > 0 and (used_mask & b.edge_mask) == 0:
            cur_alloc.append(b)
            dfs(idx + 1, used_mask | b.edge_mask, cur_val + b.value_usd, cur_alloc)
            cur_alloc.pop()
        dfs(idx + 1, used_mask, cur_val, cur_alloc)

    dfs(0, 0, 0, [])
    return best_val, best_alloc


def compute_vcg_clarke_payments(bids: List[FreightBid]) -> Dict[str, Dict[str, int]]:
    """Computes exact VCG-Clarke payments and utilities for each winning bidder."""
    w_opt, winners = solve_exact_wdp(bids)
    results: Dict[str, Dict[str, int]] = {}
    for w in winners:
        without_i = [b for b in bids if b.bidder_id != w.bidder_id]
        w_minus_i, _ = solve_exact_wdp(without_i)
        w_others_at_opt = w_opt - w.value_usd
        payment_usd = w_minus_i - w_others_at_opt
        utility_usd = w.value_usd - payment_usd
        results[w.bidder_id] = {
            "bid_value_usd": w.value_usd,
            "w_opt_usd": w_opt,
            "w_minus_i_usd": w_minus_i,
            "w_others_at_opt_usd": w_others_at_opt,
            "clarke_payment_usd": payment_usd,
            "utility_usd": utility_usd,
        }
    return results


def prune_sunflower_core_dominated(bids: List[FreightBid], all_other_masks_union: int) -> List[FreightBid]:
    """
    CONJ-ALPESS-SF-01 Sunflower Core-Dominance Pruning:
    Among bids whose petals P_i = mask_i & all_other_masks_union are identical
    (i.e. they share the exact same conflict core C against the remaining universe
    and their outside petals are disjoint from all other bids), keep the top-2
    highest-value bids (top-1 for WDP optimum + runner-up for exact VCG-Clarke pivot).
    """
    buckets: Dict[int, List[FreightBid]] = {}
    for b in bids:
        conflict_projection = b.edge_mask & all_other_masks_union
        buckets.setdefault(conflict_projection, []).append(b)
    pruned: List[FreightBid] = []
    for core_mask, group in buckets.items():
        if core_mask == 0:
            pruned.extend(group)
        else:
            ranked = sorted(group, key=lambda x: (-x.value_usd, x.bid_id))
            kept: List[FreightBid] = []
            seen_bidders: Set[str] = set()
            for cand in ranked:
                if cand.bidder_id not in seen_bidders:
                    kept.append(cand)
                    seen_bidders.add(cand.bidder_id)
                if len(kept) == 2:
                    break
            pruned.extend(kept)
    return pruned


def nonempty_core_3sunflower_count(n: int) -> int:
    """
    Closed-form count of unordered triples {A, B, C} of distinct subsets of [n]
    forming a 3-sunflower with a non-empty core C != empty:
    b(n) = ((5^n + 5*2^n) - (4^n + 3*3^n + 2)) // 6.
    """
    if n < 3:
        return 0
    num = (5 ** n + 5 * (2 ** n)) - (4 ** n + 3 * (3 ** n) + 2)
    assert num % 6 == 0
    return num // 6


def brute_force_nonempty_core_3sunflower_count(n: int) -> int:
    """Exact brute-force enumeration of non-empty core 3-sunflowers over 2^n subsets."""
    limit = 1 << n
    count = 0
    for a in range(1, limit):
        for b in range(a + 1, limit):
            ab = a & b
            if ab == 0:
                continue
            for c in range(b + 1, limit):
                if (a & c) == ab and (b & c) == ab:
                    count += 1
    return count


def merkle_cone_dedup_digest_counts(n_leaves: int) -> Dict[str, int]:
    """Computes exact SHA-256 digest counts for individual vs Shared-Cone Merkle verification."""
    widths: List[int] = [n_leaves]
    cur = n_leaves
    while cur > 1:
        cur = (cur + 1) // 2
        widths.append(cur)
    depth = len(widths) - 1
    internal_cone = sum(widths[1:])
    internal_individual = n_leaves * depth
    return {
        "n_leaves": n_leaves,
        "tree_depth": depth,
        "internal_sha256_individual": internal_individual,
        "internal_sha256_shared_cone": internal_cone,
        "saved_internal_sha256": internal_individual - internal_cone,
        "total_sha256_individual": n_leaves + internal_individual,
        "total_sha256_shared_cone": n_leaves + internal_cone,
    }
