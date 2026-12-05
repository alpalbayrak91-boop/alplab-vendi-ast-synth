# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Zero-dependency Python 3.10+ module for Subgraph Centrality Chord Perturbation,
Sherman-Morrison-Woodbury Resolvent Factorization, and 2-Vector Symmetric-Norm Propagation.
"""

from __future__ import annotations

from fractions import Fraction
import math
from typing import Dict, Iterable, List, Sequence, Tuple

A000055_N4_20: Tuple[int, ...] = (
    2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159, 7741, 19320, 48629, 123867, 317955, 823065
)

U_LEADER_N4_20: Tuple[int, ...] = (
    1, 3, 4, 10, 19, 44, 96, 226, 525, 1272, 3083, 7647, 19081, 48292, 123032, 316573, 819752
)

A_CROWN_N4_18: Tuple[int, ...] = (
    0, 0, 0, 1, 4, 11, 28, 69, 164, 403, 983, 2467, 6216, 15971, 41251
)

A_OVERTAKE_N4_18: Tuple[int, ...] = (
    0, 0, 0, 2, 4, 12, 28, 71, 171, 428, 1049, 2650, 6712, 17283, 44720
)

A_EP_REV_N4_20: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 7, 20, 61, 184
)


def beyer_hedetniemi_rooted_level_sequences(n: int) -> Iterable[List[int]]:
    """Yield canonical Beyer-Hedetniemi (1980) level sequences for rooted trees on n vertices."""
    if n <= 0:
        return
    if n == 1:
        yield [0]
        return
    seq = list(range(n))
    while True:
        yield list(seq)
        p = n - 1
        while p > 0 and seq[p] == 1:
            p -= 1
        if p == 0:
            break
        target = seq[p] - 1
        q = p - 1
        while seq[q] != target:
            q -= 1
        step = p - q
        for idx in range(p, n):
            seq[idx] = seq[idx - step]


def _level_seq_to_edges(seq: Sequence[int]) -> List[Tuple[int, int]]:
    last_at_level: Dict[int, int] = {0: 0}
    edges: List[Tuple[int, int]] = []
    for v in range(1, len(seq)):
        lvl = seq[v]
        edges.append((last_at_level[lvl - 1], v))
        last_at_level[lvl] = v
    return edges


def _canonical_rooted_signature(adj: Sequence[Sequence[int]], root: int, parent: int) -> str:
    children = [
        _canonical_rooted_signature(adj, nbr, root)
        for nbr in adj[root]
        if nbr != parent
    ]
    children.sort(reverse=True)
    return "(" + "".join(children) + ")"


def generate_nonisomorphic_free_trees(n: int) -> List[List[Tuple[int, int]]]:
    """Generate all nonisomorphic unlabeled free trees on n >= 1 vertices."""
    if n == 1:
        return [[]]
    seen: set[str] = set()
    trees: List[List[Tuple[int, int]]] = []
    for seq in beyer_hedetniemi_rooted_level_sequences(n):
        edges = _level_seq_to_edges(seq)
        adj: List[List[int]] = [[] for _ in range(n)]
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        deg = [len(adj[i]) for i in range(n)]
        rem = n
        leaves = [i for i in range(n) if deg[i] <= 1]
        while rem > 2:
            rem -= len(leaves)
            nxt: List[int] = []
            for leaf in leaves:
                deg[leaf] = 0
                for nbr in adj[leaf]:
                    if deg[nbr] > 0:
                        deg[nbr] -= 1
                        if deg[nbr] == 1:
                            nxt.append(nbr)
            leaves = nxt
        sig = max(_canonical_rooted_signature(adj, c, -1) for c in leaves)
        if sig not in seen:
            seen.add(sig)
            trees.append(edges)
    return trees


def build_adj_list(n: int, edges: Sequence[Tuple[int, int]]) -> List[List[int]]:
    adj: List[List[int]] = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    return adj


def two_vector_symnorm_sc_diff(
    n: int,
    edges: Sequence[Tuple[int, int]],
    u: int,
    v: int,
    half_steps: int = 18,
) -> float:
    """Compute SC_G(u) - SC_G(v) in O(half_steps * |E|) using 2-vector symmetric-norm propagation."""
    adj = build_adj_list(n, edges)
    cu = [0.0] * n
    cv = [0.0] * n
    nu = [0.0] * n
    nv = [0.0] * n
    for nbr in adj[u]:
        nu[nbr] = 1.0
    for nbr in adj[v]:
        nv[nbr] = 1.0
    diff = 0.5 * float(len(adj[u]) - len(adj[v]))
    inv_fact = 0.5
    for m in range(1, half_steps):
        cu = list(nu)
        cv = list(nv)
        nu = [sum(cu[nbr] for nbr in adj[i]) for i in range(n)]
        nv = [sum(cv[nbr] for nbr in adj[i]) for i in range(n)]
        inv_fact_odd = inv_fact / float(2 * m + 1)
        inv_fact = inv_fact_odd / float(2 * m + 2)
        odd_u = sum(cu[i] * nu[i] for i in range(n))
        odd_v = sum(cv[i] * nv[i] for i in range(n))
        even_u = sum(nu[i] * nu[i] for i in range(n))
        even_v = sum(nv[i] * nv[i] for i in range(n))
        diff += (odd_u - odd_v) * inv_fact_odd + (even_u - even_v) * inv_fact
    return diff


def compute_all_sc_symnorm(
    n: int,
    edges: Sequence[Tuple[int, int]],
    half_steps: int = 18,
) -> List[float]:
    """Compute SC_G(i) for all i = 0..n-1 using half-power symmetric row norms."""
    adj = build_adj_list(n, edges)
    sc = [1.0 + 0.5 * float(len(adj[i])) for i in range(n)]
    nxt = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for nbr in adj[i]:
            nxt[i][nbr] = 1.0
    inv_fact = 0.5
    for m in range(1, half_steps):
        cur = [list(row) for row in nxt]
        nxt = [
            [sum(cur[nbr][j] for nbr in adj[i]) for j in range(n)]
            for i in range(n)
        ]
        inv_fact_odd = inv_fact / float(2 * m + 1)
        inv_fact = inv_fact_odd / float(2 * m + 2)
        for i in range(n):
            ci = cur[i]
            ni = nxt[i]
            odd_val = sum(ci[j] * ni[j] for j in range(n))
            even_val = sum(ni[j] * ni[j] for j in range(n))
            sc[i] += odd_val * inv_fact_odd + even_val * inv_fact
    return sc


def exact_walk_equal_cayley_hamilton(
    n: int,
    edges: Sequence[Tuple[int, int]],
    a: int,
    b: int,
) -> bool:
    """Exact integer Cayley-Hamilton check: (B^k)_{aa} == (B^k)_{bb} for all k = 0..n-1."""
    if a == b:
        return True
    adj = build_adj_list(n, edges)
    ca = [0] * n
    cb = [0] * n
    ca[a] = 1
    cb[b] = 1
    for _ in range(1, n):
        ca = [sum(ca[nbr] for nbr in adj[i]) for i in range(n)]
        cb = [sum(cb[nbr] for nbr in adj[i]) for i in range(n)]
        if ca[a] != cb[b]:
            return False
    return True


def certified_rational_sc_diff_sign(
    n: int,
    edges: Sequence[Tuple[int, int]],
    a: int,
    b: int,
    order: int = 20,
) -> Tuple[int, Fraction, Fraction]:
    """Certify the exact sign (-1, 0, +1) of SC_G(a) - SC_G(b) using exact Fractions."""
    if exact_walk_equal_cayley_hamilton(n, edges, a, b):
        return 0, Fraction(0, 1), Fraction(0, 1)
    adj = build_adj_list(n, edges)
    max_deg = max((len(row) for row in adj), default=0)
    two_step_max = max(
        (sum(len(adj[nbr]) for nbr in adj[i]) for i in range(n)),
        default=0,
    )
    cur_ord = order
    while True:
        ca = [0] * n
        cb = [0] * n
        ca[a] = 1
        cb[b] = 1
        diff = Fraction(0, 1)
        fact = 1
        for k in range(1, cur_ord + 1):
            fact *= k
            ca = [sum(ca[nbr] for nbr in adj[i]) for i in range(n)]
            cb = [sum(cb[nbr] for nbr in adj[i]) for i in range(n)]
            diff += Fraction(ca[a] - cb[b], fact)
        tail = Fraction(0, 1)
        for k in range(cur_ord + 1, cur_ord + 25):
            bound_k = (max_deg if (k % 2 == 1) else 1) * (two_step_max ** (k // 2))
            tail += Fraction(max(1, bound_k), math.factorial(k))
        tail *= Fraction(2, 1)
        if diff - tail > 0:
            return 1, diff, tail
        if diff + tail < 0:
            return -1, diff, tail
        cur_ord += 8


def smw_endpoint_resolvent_identity_check(
    guu: Fraction,
    gvv: Fraction,
    guv: Fraction,
) -> Tuple[Fraction, Fraction]:
    """Verify G_{G+e}(u,u) - G_{G+e}(v,v) = (g_uu - g_vv) / Delta."""
    delta = (Fraction(1, 1) - guv) ** 2 - guu * gvv
    nu = gvv * (guu ** 2) + 2 * (Fraction(1, 1) - guv) * guu * guv + guu * (guv ** 2)
    nv = gvv * (guv ** 2) + 2 * (Fraction(1, 1) - guv) * guv * gvv + guu * (gvv ** 2)
    lhs = (guu + nu / delta) - (gvv + nv / delta)
    rhs = (guu - gvv) / delta
    return lhs, rhs


def broom_b11_3_edges() -> Tuple[int, List[Tuple[int, int]], Tuple[int, int]]:
    """Return (n=15, tree_edges, chord=(2, 4)) for the minimal endpoint-reversal tree B(11, 3)."""
    edges = [(0, 1), (1, 2), (2, 3)] + [(0, leaf) for leaf in range(4, 15)]
    return 15, edges, (2, 4)


def enumerate_sc_chord_census_small(n: int) -> Dict[str, int]:
    """Exact census of (trees, u_leader, a_crown, a_overtake, a_ep_rev) for small n."""
    trees = generate_nonisomorphic_free_trees(n)
    ul = cr = ov = ep = 0
    for edges in trees:
        edge_set = {(min(a, b), max(a, b)) for a, b in edges}
        sc_t = compute_all_sc_symnorm(n, edges, half_steps=16)
        w = 0
        for i in range(1, n):
            if abs(sc_t[i] - sc_t[w]) <= 1e-9:
                if certified_rational_sc_diff_sign(n, edges, i, w)[0] > 0:
                    w = i
            elif sc_t[i] > sc_t[w]:
                w = i
        unique_w = True
        for i in range(n):
            if i == w:
                continue
            if abs(sc_t[w] - sc_t[i]) <= 1e-9:
                if certified_rational_sc_diff_sign(n, edges, w, i)[0] <= 0:
                    unique_w = False
                    break
            elif sc_t[w] <= sc_t[i]:
                unique_w = False
                break
        if unique_w:
            ul += 1

        t_cr = t_ov = t_ep = False
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in edge_set:
                    continue
                chord_edges = list(edges) + [(u, v)]
                if not t_ep:
                    d0 = sc_t[u] - sc_t[v]
                    s0 = certified_rational_sc_diff_sign(n, edges, u, v)[0] if abs(d0) <= 1e-9 else (1 if d0 > 0 else -1)
                    if s0 != 0:
                        d1 = two_vector_symnorm_sc_diff(n, chord_edges, u, v, half_steps=16)
                        s1 = certified_rational_sc_diff_sign(n, chord_edges, u, v)[0] if abs(d1) <= 1e-9 else (1 if d1 > 0 else -1)
                        if s0 * s1 < 0:
                            t_ep = True
                if unique_w and u != w and v != w and (not t_cr or not t_ov):
                    sc_p = compute_all_sc_symnorm(n, chord_edges, half_steps=16)
                    if not t_ov:
                        for z in range(n):
                            if z in (u, v, w):
                                continue
                            dz = sc_p[z] - sc_p[w]
                            sz = certified_rational_sc_diff_sign(n, chord_edges, z, w)[0] if abs(dz) <= 1e-9 else (1 if dz > 0 else -1)
                            if sz > 0:
                                t_ov = True
                                break
                    if not t_cr:
                        best = 0
                        for i in range(1, n):
                            db = sc_p[i] - sc_p[best]
                            sb = certified_rational_sc_diff_sign(n, chord_edges, i, best)[0] if abs(db) <= 1e-9 else (1 if db > 0 else -1)
                            if sb > 0:
                                best = i
                        if best not in (u, v, w):
                            u_best = True
                            for i in range(n):
                                if i == best:
                                    continue
                                db = sc_p[best] - sc_p[i]
                                sb = certified_rational_sc_diff_sign(n, chord_edges, best, i)[0] if abs(db) <= 1e-9 else (1 if db > 0 else -1)
                                if sb <= 0:
                                    u_best = False
                                    break
                            if u_best:
                                t_cr = True
        if t_cr:
            cr += 1
        if t_ov:
            ov += 1
        if t_ep:
            ep += 1
    return {
        "n": n,
        "trees": len(trees),
        "u_leader": ul,
        "a_crown": cr,
        "a_overtake": ov,
        "a_ep_rev": ep,
    }
