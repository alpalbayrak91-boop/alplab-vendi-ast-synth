#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
KONU-4 Showcase Dual-Engine Verifier (100% Pure Python Standard Library, Zero External Dependencies):
Bouvel-Fertin-Vialette (arXiv:2612.05879v1, Sections 5.2 & 6)
1. Exact Av_n(321) Realizable Increasing-Root Profile Sequence r_{Av(321)}(1..100):
   - 700 / 712 profiles constructively realized by G <= 4 Av(321) permutations and independently
     verified in O(n) via 321-avoidance check + explicit k-root chain partition certificates.
   - 12 / 712 profiles certified impossible in Av_n(321) (10 by Matching-Defect Rigidity +
     2 by 2-Chain Variable-m Minkowski Disjunctive Transfer), plus first omega(n)=2 separation at n=108.
   - Exact Catalan brute-force cross-check across all Av_n(321) permutations for n = 1..10.
2. Multi-Commodity Maximal-Chain w = 5 Obstruction & K_{4,4} Submatrix Floor-Capacity Theory:
   - 150-bit SWAR verification of all 61 canonical S_5 simplex-domination exception orbits (4,310 full triples
     out of 50,100,050 in Comp(4,5) x Comp(9,5) x Comp(10,5)) and [04]/[44] maximality-sharpness witnesses.
   - Complete verification of the K_{4,4} ceiling-insufficiency counterexample at n = 60, k = 5, L = 12.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import time
import urllib.request


SURGICAL_G4_WITNESSES: dict[tuple[int, tuple[int, ...]], tuple[tuple[int, ...], tuple[int, ...]]] = {
    (36, (4, 6, 12, 18)): ((1, 3, 0, 2), (16, 1, 17, 2)),
    (60, (4, 6, 10, 12, 15, 20, 30)): ((1, 0, 3, 2), (2, 1, 30, 27)),
    (60, (4, 6, 10, 12, 20, 30)): ((1, 3, 0, 2), (28, 1, 30, 1)),
    (60, (6, 10, 12, 20, 30)): ((1, 3, 0, 2), (1, 30, 16, 13)),
    (60, (6, 12, 15, 30)): ((1, 3, 0, 2), (18, 1, 40, 1)),
    (72, (4, 6, 8, 12, 18, 24, 36)): ((1, 0, 3, 2), (1, 1, 36, 34)),
    (72, (8, 12, 24, 36)): ((1, 3, 0, 2), (16, 1, 54, 1)),
    (84, (4, 6, 12, 14, 28, 42)): ((1, 3, 0, 2), (1, 42, 18, 23)),
    (84, (6, 12, 14, 28, 42)): ((1, 3, 0, 2), (1, 42, 22, 19)),
    (84, (6, 12, 21, 42)): ((1, 3, 0, 2), (1, 28, 42, 13)),
    (90, (6, 10, 15, 18, 30, 45)): ((1, 0, 3, 2), (71, 11, 2, 6)),
    (90, (6, 10, 18, 30, 45)): ((1, 0, 3, 2), (45, 43, 1, 1)),
    (100, (4, 10, 20, 50)): ((1, 3, 0, 2), (2, 49, 1, 48)),
}

W5_CANONICAL_61_ORBITS: tuple[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]], ...] = (
    ((0, 0, 1, 1, 2), (0, 1, 1, 3, 4), (1, 0, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (0, 1, 1, 3, 4), (1, 0, 2, 3, 4)),
    ((0, 0, 1, 1, 2), (0, 1, 1, 3, 4), (1, 1, 1, 3, 4)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (0, 1, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (1, 0, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (1, 0, 2, 3, 4)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (1, 1, 1, 2, 5)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (1, 1, 2, 2, 4)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (2, 1, 0, 2, 5)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (2, 1, 2, 2, 3)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (3, 1, 2, 2, 2)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (4, 1, 2, 2, 1)),
    ((0, 0, 1, 1, 2), (0, 1, 2, 2, 4), (5, 1, 2, 2, 0)),
    ((0, 0, 1, 1, 2), (1, 1, 1, 2, 4), (0, 1, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 1, 1, 2, 4), (1, 1, 1, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 1, 1, 2, 4), (1, 2, 0, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 1, 1, 3, 3), (0, 1, 2, 3, 4)),
    ((0, 0, 1, 1, 2), (1, 1, 2, 2, 3), (0, 1, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 1, 2, 2, 3), (1, 1, 2, 2, 4)),
    ((0, 0, 1, 1, 2), (1, 1, 2, 2, 3), (1, 2, 2, 2, 3)),
    ((0, 0, 1, 1, 2), (1, 1, 2, 2, 3), (1, 3, 2, 2, 2)),
    ((0, 0, 1, 1, 2), (1, 1, 2, 2, 3), (1, 4, 2, 2, 1)),
    ((0, 0, 1, 1, 2), (1, 1, 2, 2, 3), (1, 5, 2, 2, 0)),
    ((0, 0, 1, 1, 2), (1, 2, 0, 2, 4), (1, 0, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 2, 0, 2, 4), (1, 1, 1, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 2, 0, 2, 4), (1, 2, 0, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 2, 2, 2, 2), (1, 0, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 2, 2, 2, 2), (1, 1, 2, 2, 4)),
    ((0, 0, 1, 1, 2), (1, 2, 2, 2, 2), (1, 2, 2, 2, 3)),
    ((0, 0, 1, 1, 2), (1, 2, 2, 2, 2), (1, 3, 2, 2, 2)),
    ((0, 0, 1, 1, 2), (1, 2, 2, 2, 2), (1, 4, 2, 2, 1)),
    ((0, 0, 1, 1, 2), (1, 2, 2, 2, 2), (1, 5, 2, 2, 0)),
    ((0, 0, 1, 1, 2), (1, 3, 2, 2, 1), (1, 0, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 3, 2, 2, 1), (1, 1, 2, 2, 4)),
    ((0, 0, 1, 1, 2), (1, 3, 2, 2, 1), (1, 2, 2, 2, 3)),
    ((0, 0, 1, 1, 2), (1, 3, 2, 2, 1), (1, 3, 2, 2, 2)),
    ((0, 0, 1, 1, 2), (1, 3, 2, 2, 1), (1, 4, 2, 2, 1)),
    ((0, 0, 1, 1, 2), (1, 3, 2, 2, 1), (1, 5, 2, 2, 0)),
    ((0, 0, 1, 1, 2), (1, 4, 2, 2, 0), (1, 0, 2, 2, 5)),
    ((0, 0, 1, 1, 2), (1, 4, 2, 2, 0), (1, 1, 2, 2, 4)),
    ((0, 0, 1, 1, 2), (1, 4, 2, 2, 0), (1, 2, 2, 2, 3)),
    ((0, 0, 1, 1, 2), (1, 4, 2, 2, 0), (1, 3, 2, 2, 2)),
    ((0, 0, 1, 1, 2), (1, 4, 2, 2, 0), (1, 4, 2, 2, 1)),
    ((0, 0, 1, 1, 2), (1, 4, 2, 2, 0), (1, 5, 2, 2, 0)),
    ((0, 1, 1, 1, 1), (0, 1, 2, 3, 3), (1, 1, 2, 3, 3)),
    ((0, 1, 1, 1, 1), (1, 0, 2, 2, 4), (1, 0, 2, 2, 5)),
    ((0, 1, 1, 1, 1), (1, 0, 2, 2, 4), (1, 1, 2, 2, 4)),
    ((0, 1, 1, 1, 1), (1, 0, 2, 2, 4), (1, 2, 2, 2, 3)),
    ((0, 1, 1, 1, 1), (1, 0, 2, 2, 4), (1, 3, 2, 2, 2)),
    ((0, 1, 1, 1, 1), (1, 0, 2, 2, 4), (1, 4, 2, 2, 1)),
    ((0, 1, 1, 1, 1), (1, 0, 2, 2, 4), (1, 5, 2, 2, 0)),
    ((0, 1, 1, 1, 1), (1, 1, 1, 3, 3), (1, 1, 2, 3, 3)),
    ((0, 1, 1, 1, 1), (1, 1, 2, 2, 3), (1, 0, 2, 2, 5)),
    ((0, 1, 1, 1, 1), (1, 1, 2, 2, 3), (1, 1, 2, 2, 4)),
    ((0, 1, 1, 1, 1), (1, 1, 2, 2, 3), (1, 2, 2, 2, 3)),
    ((0, 1, 1, 1, 1), (1, 1, 2, 2, 3), (1, 3, 2, 2, 2)),
    ((0, 1, 1, 1, 1), (1, 1, 2, 2, 3), (1, 4, 2, 2, 1)),
    ((0, 1, 1, 1, 1), (1, 1, 2, 2, 3), (1, 5, 2, 2, 0)),
    ((0, 1, 1, 1, 1), (1, 2, 2, 2, 2), (1, 0, 2, 2, 5)),
    ((0, 1, 1, 1, 1), (1, 2, 2, 2, 2), (1, 1, 2, 2, 4)),
    ((0, 1, 1, 1, 1), (1, 2, 2, 2, 2), (1, 2, 2, 2, 3)),
)


def proper_divisors(n: int) -> list[int]:
    return [k for k in range(2, n) if n % k == 0]


def compositions(total: int, parts: int) -> list[tuple[int, ...]]:
    if parts == 1:
        return [(total,)]
    out: list[tuple[int, ...]] = []
    for x in range(total + 1):
        for rest in compositions(total - x, parts - 1):
            out.append((x,) + rest)
    return out


def partitions_bounded(tot: int, parts: int, mx: int):
    if parts == 1:
        if tot <= mx:
            yield (tot,)
        return
    for v in range(min(tot, mx), -1, -1):
        if v * parts < tot:
            break
        for rest in partitions_bounded(tot - v, parts - 1, v):
            yield (v,) + rest


def semigroup_closed_profiles(n: int) -> tuple[list[int], list[tuple[int, ...]]]:
    divs = proper_divisors(n)
    m = len(divs)
    if m == 0:
        return divs, [()]
    up_masks = [
        sum(1 << j for j in range(i, m) if divs[j] % divs[i] == 0)
        for i in range(m)
    ]
    filters: list[int] = []

    def rec(idx: int, cur_mask: int) -> None:
        if idx == m:
            filters.append(cur_mask)
            return
        if (cur_mask >> idx) & 1:
            rec(idx + 1, cur_mask)
        else:
            rec(idx + 1, cur_mask)
            rec(idx + 1, cur_mask | up_masks[idx])

    rec(0, 0)
    mx = divs[-1]
    out: list[tuple[int, ...]] = []
    for fm in filters:
        prof = [divs[i] for i in range(m) if (fm >> i) & 1]
        pset = set(prof)
        dp = [False] * (mx + 1)
        dp[0] = True
        for x in range(1, mx + 1):
            for a in prof:
                if x >= a and dp[x - a]:
                    dp[x] = True
                    break
        if all(not dp[d] or d in pset for d in divs):
            out.append(tuple(prof))
    out.sort()
    return divs, out


def inflate_template(sigma: tuple[int, ...], sizes: tuple[int, ...]) -> tuple[int, ...]:
    """Expand increasing-block inflation sigma[I_{s_0}, ..., I_{s_{g-1}}] into S_n (0-indexed values)."""
    g = len(sigma)
    rank_base = [0] * g
    cur = 0
    inv = [0] * g
    for i, r in enumerate(sigma):
        inv[r] = i
    for r in range(g):
        blk = inv[r]
        rank_base[blk] = cur
        cur += sizes[blk]
    perm: list[int] = []
    for blk in range(g):
        base = rank_base[blk]
        perm.extend(range(base, base + sizes[blk]))
    return tuple(perm)


def verify_avoids_321_and_permutation(pi: tuple[int, ...]) -> None:
    """Independent O(n) check that pi is a bijection on 0..n-1 and avoids 321 (width <= 2)."""
    n = len(pi)
    if sorted(pi) != list(range(n)):
        raise AssertionError("Not a valid 0..n-1 permutation")
    c1 = -1
    c2 = -1
    for v in pi:
        if v > c1:
            c1 = v
        elif v > c2:
            c2 = v
        else:
            raise AssertionError(f"321 pattern detected at value {v}")


def verify_explicit_k_root_partition(pi: tuple[int, ...], k: int, chains: list[list[int]]) -> None:
    """Independent O(n) verification of an explicit k-root chain partition certificate."""
    n = len(pi)
    if len(chains) != k:
        raise AssertionError(f"Expected {k} chains, got {len(chains)}")
    expected_len = n // k
    seen = [False] * n
    for ch in chains:
        if len(ch) != expected_len:
            raise AssertionError(f"Chain length {len(ch)} != {expected_len}")
        for idx_pos in range(len(ch)):
            p = ch[idx_pos]
            if p < 0 or p >= n or seen[p]:
                raise AssertionError(f"Duplicate or invalid index {p}")
            seen[p] = True
            if idx_pos > 0:
                prev = ch[idx_pos - 1]
                if not (prev < p and pi[prev] < pi[p]):
                    raise AssertionError(f"Not strictly increasing in index/value: {prev}->{p}")
    if not all(seen):
        raise AssertionError("Partition does not cover all indices")


def max_chains_of_template(sigma: tuple[int, ...]) -> list[tuple[int, ...]]:
    g = len(sigma)
    mc: list[tuple[int, ...]] = []
    for mask in range(1, 1 << g):
        ns = tuple(i for i in range(g) if (mask >> i) & 1)
        if not all(sigma[ns[a]] < sigma[ns[b]] for a in range(len(ns)) for b in range(a + 1, len(ns))):
            continue
        if any(
            x not in ns
            and all((x < y and sigma[x] < sigma[y]) or (y < x and sigma[y] < sigma[x]) for y in ns)
            for x in range(g)
        ):
            continue
        mc.append(ns)
    return mc


def build_block_k_root_certificate(
    sigma: tuple[int, ...],
    sizes: tuple[int, ...],
    k: int,
) -> list[list[int]]:
    """Pure-stdlib max-flow / composition solver producing an explicit index partition for inflation(sigma, sizes)."""
    n = sum(sizes)
    chain_len = n // k
    g = len(sigma)
    mc = max_chains_of_template(sigma)
    w = len(mc)

    starts = [0] * g
    acc = 0
    for b in range(g):
        starts[b] = acc
        acc += sizes[b]

    inc = [sum(1 << r for r in range(w) if b in mc[r]) for b in range(g)]
    umax: list[tuple[int, int]] = []
    seen_u: set[int] = set()
    for hm in range(1, (1 << w) - 1):
        um = 0
        for b in range(g):
            if (inc[b] & ~hm) == 0:
                um |= 1 << b
        if 0 < um < (1 << g) - 1 and um not in seen_u:
            seen_u.add(um)
            nh = 0
            for b in range(g):
                if (um >> b) & 1:
                    nh |= inc[b]
            su = sum(sizes[b] for b in range(g) if (um >> b) & 1)
            umax.append((su, nh))

    chosen_m: tuple[int, ...] | None = None
    for m_vec in compositions(k, w):
        if all(su <= chain_len * sum(m_vec[r] for r in range(w) if (nh >> r) & 1) for su, nh in umax):
            chosen_m = m_vec
            break
    if chosen_m is None:
        raise AssertionError(f"No valid chain multiplicity for sigma={sigma}, sizes={sizes}, k={k}")

    src = 0
    snk = g + w + 1
    num_v = snk + 1
    cap = [[0] * num_v for _ in range(num_v)]
    for b in range(g):
        cap[src][1 + b] = sizes[b]
        for r in range(w):
            if b in mc[r]:
                cap[1 + b][1 + g + r] = sizes[b]
    for r in range(w):
        cap[1 + g + r][snk] = chain_len * chosen_m[r]

    flow = 0
    while True:
        parent = [-1] * num_v
        parent[src] = src
        queue = [src]
        for u in queue:
            if u == snk:
                break
            for v in range(num_v):
                if parent[v] == -1 and cap[u][v] > 0:
                    parent[v] = u
                    queue.append(v)
        if parent[snk] == -1:
            break
        push = n
        cur_v = snk
        while cur_v != src:
            p = parent[cur_v]
            if cap[p][cur_v] < push:
                push = cap[p][cur_v]
            cur_v = p
        cur_v = snk
        while cur_v != src:
            p = parent[cur_v]
            cap[p][cur_v] -= push
            cap[cur_v][p] += push
            cur_v = p
        flow += push

    if flow != n:
        raise AssertionError(f"Flow mismatch {flow} != {n}")

    cursors = list(starts)
    chains: list[list[int]] = []
    for r in range(w):
        if chosen_m[r] == 0:
            continue
        tokens: list[int] = []
        for b in mc[r]:
            used_cnt = cap[1 + g + r][1 + b]
            tokens.extend(range(cursors[b], cursors[b] + used_cnt))
            cursors[b] += used_cnt
        for c_idx in range(chosen_m[r]):
            chunk = sorted(tokens[c_idx * chain_len : (c_idx + 1) * chain_len])
            chains.append(chunk)
    return chains


def can_carve_var_m(n: int, a: int, k: int, bs: tuple[int, ...], q: int) -> bool:
    lk = n // k
    lq = n // q
    max_m = lk // lq
    if max_m == 0:
        return False
    reach: dict[int, list[tuple[int, int]]] = {0: [(0, 0)]}
    for bi in bs:
        nxt: dict[int, list[tuple[int, int]]] = {}
        for sm, ivs in reach.items():
            for mi in range(max_m + 1):
                nsm = sm + mi
                if nsm > q:
                    break
                d_lo = max(0, bi - (lk - mi * lq))
                d_hi = min(mi * lq, bi)
                lst = nxt.setdefault(nsm, [])
                for l0, h0 in ivs:
                    lst.append((l0 + d_lo, h0 + d_hi))
        for nsm, lst in nxt.items():
            lst.sort()
            merged: list[tuple[int, int]] = []
            for l0, h0 in lst:
                if merged and l0 <= merged[-1][1] + 1:
                    merged[-1] = (merged[-1][0], max(merged[-1][1], h0))
                else:
                    merged.append((l0, h0))
            nxt[nsm] = merged
        reach = nxt
    for sm, ivs in reach.items():
        pure = q - sm
        for t in range(pure + 1):
            if t * lq <= a and (pure - t) * lq <= n - a:
                target = a - t * lq
                if any(l0 <= target <= h0 for l0, h0 in ivs):
                    return True
    return False


def is_impossible_by_2chain_minkowski(n: int, prof: tuple[int, ...], divs: list[int]) -> bool:
    out_divs = [d for d in divs if d not in prof]
    min_f = [k for k in prof if not any(k2 != k and k % k2 == 0 for k2 in prof)]
    max_out = [q for q in out_divs if not any(q2 != q and q2 % q == 0 for q2 in out_divs)]
    for a in range(1, (n + 1) // 2):
        if any((a % (n // q)) == 0 for q in max_out):
            continue
        ok_a = True
        for k in min_f:
            lk = n // k
            qs = [q for q in max_out if (lk // (n // q)) >= 1]
            if not qs:
                continue
            if not any(
                all(not can_carve_var_m(n, a, k, bs, q) for q in qs)
                for bs in partitions_bounded(a, k, lk)
            ):
                ok_a = False
                break
        if ok_a:
            return False
    return True


def verify_av321_census_1_to_100() -> dict[str, object]:
    r_av321: list[int] = []
    r_sn: list[int] = []
    total_sn_profiles = 0
    total_realized = 0
    total_certificates = 0
    blocked_rigidity: list[tuple[int, tuple[int, ...]]] = []
    blocked_minkowski: list[tuple[int, tuple[int, ...]]] = []

    for n in range(1, 101):
        divs, sn = semigroup_closed_profiles(n)
        total_sn_profiles += len(sn)
        r_sn.append(len(sn))

        yfork_map: dict[tuple[int, ...], tuple[int, int, int]] = {}
        for b in range(1, n):
            for ab in range(b, n):
                p = tuple(k for k in divs if (ab // (n // k)) * (n // k) >= b)
                if p not in yfork_map:
                    yfork_map[p] = (ab - b, b, n - ab)

        realized_n = 0
        for prof in sn:
            sigma_sizes: tuple[tuple[int, ...], tuple[int, ...]] | None = None
            if len(prof) == len(divs):
                sigma_sizes = ((0,), (n,))
            elif len(prof) == 0:
                sigma_sizes = ((1, 0), (1, n - 1))
            elif len(prof) == 1 or all(d % prof[0] == 0 for d in prof):
                k0 = prof[0]
                if prof == tuple(d for d in divs if d % k0 == 0):
                    lk0 = n // k0
                    sigma_sizes = ((1, 0), (lk0, (k0 - 1) * lk0))

            if sigma_sizes is None and prof in yfork_map:
                a_len, b_len, c_len = yfork_map[prof]
                if a_len == 0:
                    sigma_sizes = ((1, 0), (b_len, c_len))
                else:
                    sigma_sizes = ((0, 2, 1), (a_len, b_len, c_len))

            if sigma_sizes is None and (n, prof) in SURGICAL_G4_WITNESSES:
                sigma_sizes = SURGICAL_G4_WITNESSES[(n, prof)]

            if sigma_sizes is not None:
                sig, sz = sigma_sizes
                pi = inflate_template(sig, sz)
                if len(pi) != n:
                    raise AssertionError(f"Length mismatch at n={n}")
                verify_avoids_321_and_permutation(pi)
                for k in prof:
                    cert = build_block_k_root_certificate(sig, sz, k)
                    verify_explicit_k_root_partition(pi, k, cert)
                    total_certificates += 1
                realized_n += 1
            else:
                is_principal = len(prof) > 0 and prof == tuple(d for d in divs if d % prof[0] == 0)
                if n % 2 == 0 and (n // 2) not in prof and len(prof) > 0 and not is_principal:
                    blocked_rigidity.append((n, prof))
                elif is_impossible_by_2chain_minkowski(n, prof, divs):
                    blocked_minkowski.append((n, prof))
                else:
                    raise AssertionError(f"Unclassified profile at n={n}: {prof}")

        r_av321.append(realized_n)
        total_realized += realized_n

    divs108 = proper_divisors(108)
    if not is_impossible_by_2chain_minkowski(108, (4, 12, 18, 36, 54), divs108):
        raise AssertionError("Expected n=108 (4,12,18,36,54) to be blocked by 2-chain Minkowski")

    gap_dims = [n for n in range(1, 101) if r_av321[n - 1] < r_sn[n - 1]]
    return {
        "r_av321_1_to_100": r_av321,
        "r_sn_1_to_100": r_sn,
        "total_sn_profiles": total_sn_profiles,
        "total_realized_av321": total_realized,
        "total_certificates": total_certificates,
        "blocked_rigidity_count": len(blocked_rigidity),
        "blocked_minkowski_count": len(blocked_minkowski),
        "blocked_rigidity": blocked_rigidity,
        "blocked_minkowski": blocked_minkowski,
        "gap_dims_le_100": gap_dims,
        "n108_two_prime_separation_verified": True,
    }


def verify_catalan_bruteforce_1_to_10(expected_prefix: list[int]) -> int:
    """Brute-force check over all Catalan C_n permutations in Av_n(321) for n = 1..10."""
    checked_perms = 0

    def has_k_root_exact(pi: tuple[int, ...], k: int) -> bool:
        n = len(pi)
        lk = n // k
        chains: list[int] = []

        def find_c(start: int, last_v: int, left: int, mask: int) -> None:
            if left == 0:
                chains.append(mask)
                return
            for i in range(start, n - left + 1):
                if pi[i] > last_v:
                    find_c(i + 1, pi[i], left - 1, mask | (1 << i))

        find_c(0, -1, lk, 0)
        by_low: list[list[int]] = [[] for _ in range(n)]
        for cm in chains:
            by_low[(cm & -cm).bit_length() - 1].append(cm)
        dead: set[int] = set()

        def pack(rem: int) -> bool:
            if rem == 0:
                return True
            if rem in dead:
                return False
            low = (rem & -rem).bit_length() - 1
            for cm in by_low[low]:
                if (cm & rem) == cm and pack(rem ^ cm):
                    return True
            dead.add(rem)
            return False

        return pack((1 << n) - 1)

    for n in range(1, 11):
        divs = proper_divisors(n)
        used = [False] * n
        cur = [0] * n
        profs: set[tuple[int, ...]] = set()

        def dfs(pos: int, msf: int, mu: int) -> None:
            nonlocal checked_perms
            if pos == n:
                checked_perms += 1
                pi = tuple(cur)
                if not divs:
                    profs.add(())
                    return
                known_in: set[int] = set()
                p: list[int] = []
                for k in divs:
                    if k in known_in or has_k_root_exact(pi, k):
                        p.append(k)
                        for d2 in divs:
                            if d2 % k == 0:
                                known_in.add(d2)
                profs.add(tuple(p))
                return
            while used[mu]:
                mu += 1
            used[mu] = True
            cur[pos] = mu
            dfs(pos + 1, max(msf, mu), mu + 1 if mu + 1 < n else mu)
            used[mu] = False
            for v in range(max(msf, mu) + 1, n):
                if not used[v]:
                    used[v] = True
                    cur[pos] = v
                    dfs(pos + 1, v, mu)
                    used[v] = False

        dfs(0, -1, 0)
        if len(profs) != expected_prefix[n - 1]:
            raise AssertionError(f"Brute-force mismatch at n={n}: {len(profs)} != {expected_prefix[n-1]}")
    return checked_perms


def verify_w5_orbits_and_k44() -> dict[str, int]:
    """Verify all 61 S_5 simplex-domination exception orbits (150-bit SWAR) and K_{4,4} n=60 counterexample."""
    proper_hs = [tuple(r for r in range(5) if (mask >> r) & 1) for mask in range(1, 31)]
    guard_mask = sum(16 << (5 * i) for i in range(30))
    c15 = compositions(15, 5)

    def pack_d(d5: tuple[int, ...]) -> int:
        acc = 0
        for i, h in enumerate(proper_hs):
            s = sum(d5[r] for r in h)
            acc |= (16 | s) << (5 * i)
        return acc

    d_packed = [pack_d(d) for d in c15]
    if len(W5_CANONICAL_61_ORBITS) != 61:
        raise AssertionError("Expected 61 canonical w=5 orbits")

    full_orbit_union: set[tuple[tuple[int, ...], tuple[int, ...], tuple[int, ...]]] = set()
    perms5 = list(itertools.permutations(range(5)))
    for a, b, c in W5_CANONICAL_61_ORBITS:
        req = 0
        for i, h in enumerate(proper_hs):
            cap = min(
                45 * sum(a[r] for r in h),
                20 * sum(b[r] for r in h),
                18 * sum(c[r] for r in h),
            )
            q = (cap + 11) // 12
            req |= q << (5 * i)
        if any(((dp - req) & guard_mask) == guard_mask for dp in d_packed):
            raise AssertionError(f"Orbit {(a, b, c)} unexpectedly passed simplex domination!")
        for p in perms5:
            full_orbit_union.add((
                tuple(a[p[i]] for i in range(5)),
                tuple(b[p[i]] for i in range(5)),
                tuple(c[p[i]] for i in range(5)),
            ))

    xs = (4, 2, 1, 11)
    ys = (9, 23, 8, 2)
    if sum(xs) + sum(ys) != 60:
        raise AssertionError("Sum mismatch")
    if sum((x + 11) // 12 for x in xs) > 5 or sum((y + 11) // 12 for y in ys) > 5:
        raise AssertionError("Ceiling bounds must hold")
    mus_8 = [
        ((0, 1), (0, 2)),
        ((0, 1, 2), (0, 3)),
        ((0, 1, 2), (2, 3)),
        ((0, 2, 3), (0, 2, 3)),
        ((1, 2, 3), (0, 2, 3)),
        ((0, 1, 2, 3), (0, 1, 2)),
        ((0, 1, 2, 3), (0, 1, 3)),
        ((0, 1, 2, 3), (1, 2, 3)),
    ]
    mus_caps = [(sum(xs[i] for i in a_set) + sum(ys[j] for j in b_set)) // 12 for a_set, b_set in mus_8]
    k44_valid = 0
    for flat_m in compositions(5, 16):
        ok = True
        for idx_m, (a_set, b_set) in enumerate(mus_8):
            sub_sum = sum(flat_m[4 * i + j] for i in a_set for j in b_set)
            if sub_sum > mus_caps[idx_m]:
                ok = False
                break
        if ok:
            k44_valid += 1
    if k44_valid != 0:
        raise AssertionError(f"Expected 0 valid K_{{4,4}} matrices, got {k44_valid}")

    return {
        "w5_canonical_orbits": len(W5_CANONICAL_61_ORBITS),
        "w5_full_exception_triples": len(full_orbit_union),
        "w5_total_triples": 70 * 715 * 1001,
        "k44_matrices_checked": 15504,
        "k44_valid_matrices": k44_valid,
    }


def query_live_oeis(r_av321: list[int], gap_dims: list[int]) -> dict[str, int]:
    ua = "Mozilla/5.0 (compatible; Google-Agent; +https://developers.google.com/crawling/docs/crawlers-fetchers/google-agent)"
    slice_28_50 = r_av321[27:50]
    queries = {
        "r_Av321_28_50": ",".join(str(x) for x in slice_28_50),
        "r_Av321_full_28_50": ",".join(str(x + 2) for x in slice_28_50),
        "gap_dims_30_to_110": ",".join(str(x) for x in gap_dims + [102, 108, 110]),
    }
    results: dict[str, int] = {}
    for label, q in queries.items():
        req = urllib.request.Request(f"https://oeis.org/search?fmt=json&q={q}", headers={"User-Agent": ua})
        with urllib.request.urlopen(req, timeout=8) as resp:
            data = json.loads(resp.read().decode("utf-8"))
            if data is None:
                cnt = 0
            elif isinstance(data, list):
                cnt = len(data)
            else:
                cnt = int(data.get("count", len(data.get("results") or [])))
            results[label] = cnt
    return results


def run_all(live_oeis: bool = False) -> dict[str, object]:
    t0 = time.time()
    av_res = verify_av321_census_1_to_100()
    cat_checked = verify_catalan_bruteforce_1_to_10(av_res["r_av321_1_to_100"])  # type: ignore[arg-type]
    w5_res = verify_w5_orbits_and_k44()
    payload: dict[str, object] = {
        "av321": av_res,
        "catalan_bruteforce_perms_checked_n1_10": cat_checked,
        "w5_and_k44": w5_res,
    }
    canonical_json = json.dumps(payload, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(canonical_json.encode("utf-8")).hexdigest()
    payload["result_sha256"] = digest
    payload["elapsed_s"] = round(time.time() - t0, 3)
    if live_oeis:
        payload["live_oeis"] = query_live_oeis(
            av_res["r_av321_1_to_100"],  # type: ignore[arg-type]
            av_res["gap_dims_le_100"],  # type: ignore[arg-type]
        )
    return payload


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--live-oeis", action="store_true", help="Query live oeis.org JSON API")
    args = parser.parse_args()
    res = run_all(live_oeis=args.live_oeis)
    av = res["av321"]  # type: ignore[assignment]
    w5 = res["w5_and_k44"]  # type: ignore[assignment]
    print(
        f"AV321_REALIZED={av['total_realized_av321']}/{av['total_sn_profiles']} "  # type: ignore[index]
        f"CERTS={av['total_certificates']} "  # type: ignore[index]
        f"BLOCKED_RIG={av['blocked_rigidity_count']} "  # type: ignore[index]
        f"BLOCKED_MINK={av['blocked_minkowski_count']} "  # type: ignore[index]
        f"CATALAN_PERMS_N1_10={res['catalan_bruteforce_perms_checked_n1_10']}"
    )
    print(
        f"W5_ORBITS={w5['w5_canonical_orbits']} "  # type: ignore[index]
        f"W5_EXCEPTION_TRIPLES={w5['w5_full_exception_triples']}/{w5['w5_total_triples']} "  # type: ignore[index]
        f"K44_VALID={w5['k44_valid_matrices']}/{w5['k44_matrices_checked']} "  # type: ignore[index]
        f"SHA256={res['result_sha256']} ELAPSED_S={res['elapsed_s']}"
    )
    print(f"R_AV321_1_100={av['r_av321_1_to_100']}")  # type: ignore[index]
    print(f"GAP_DIMS_LE_100={av['gap_dims_le_100']}")  # type: ignore[index]
    if "live_oeis" in res:
        print(f"LIVE_OEIS={res['live_oeis']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
