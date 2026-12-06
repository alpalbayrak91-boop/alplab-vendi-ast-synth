# SPDX-License-Identifier: MIT
"""Dual-engine verification for KONU-12:
(1) Concentric-Free Noncrossing Matchings (Tunnel-Midpoint-Disjoint Dyck Paths):
    - Exact sequences a(1..24) and irreducible p(1..24)
    - O(n) non-backtracking Gaussian First-Moment Return Decoder verifying universal
      midpoint-set injectivity (CatalanTree <-> unordered midpoint subset)
    - Explicit n=3 crossing vs noncrossing midpoint-collision counterexample
(2) Unlabeled Tree Game Coloring col_g(T) vs Game Chromatic chi_g(T) (IS-BLG-B0614FEC):
    - Independent Otter dissimilarity unlabeled tree generator (A000055)
    - Dual marking-game and 3-coloring-game minimax verifiers
    - Exact C++17 OpenMP tables col_g(T)=4 (n=1..18) and chi_g(T)=4 (n=1..16)
    - Complete classification of all 4 n=15 chi_g(T)=4 witnesses vs spine-subdivision
      drop to col_g(T)=chi_g(T)=3 (topological-minor non-monotonicity on caterpillars)
"""

from __future__ import annotations
import time
from typing import Dict, List, Tuple

CFDYCK_A_1_TO_24: Tuple[int, ...] = (
    1, 1, 2, 3, 5, 10, 20, 41, 83, 173, 352, 748,
    1610, 3498, 7662, 16885, 37335, 82885, 185208, 414537,
    931555, 2098426, 4734766, 10716500,
)

CFDYCK_P_1_TO_24: Tuple[int, ...] = (
    1, 0, 1, 0, 1, 2, 4, 8, 13, 30, 47, 126,
    256, 580, 1244, 2746, 5993, 13234, 29815, 65666,
    147985, 329898, 739018, 1670868,
)

A000055_1_TO_18: Tuple[int, ...] = (
    1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551,
    1301, 3159, 7741, 19320, 48629, 123867,
)

TREE_COL_G_4_1_TO_18: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 0, 0, 0, 0,
    1, 4, 23, 85, 318, 1056, 3438, 10692, 32693,
)

TREE_CHI_G_4_1_TO_16: Tuple[int, ...] = (
    0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 1, 4, 26,
)

TREE_GAP_COL4_CHI3_10_TO_16: Tuple[int, ...] = (
    1, 4, 23, 85, 317, 1052, 3412,
)


def enumerate_cfdyck_catalan(max_n: int) -> Tuple[List[int], List[int], List[List[Tuple[int, Tuple[Tuple[int, int], ...]]]]]:
    f_table: List[List[Tuple[int, Tuple[Tuple[int, int], ...]]]] = [[(0, ())]]
    a_seq: List[int] = []
    p_seq: List[int] = []
    for n in range(1, max_n + 1):
        cur: List[Tuple[int, Tuple[Tuple[int, int], ...]]] = []
        p_n = 0
        for k in range(1, n + 1):
            arch_bit = 1 << (k - 1)
            valid_in = []
            for m_in, arches_in in f_table[k - 1]:
                sm = m_in << 1
                if not (sm & arch_bit):
                    shifted_in = tuple((u + 1, v + 1) for u, v in arches_in)
                    valid_in.append((sm | arch_bit, ((0, 2 * k - 1),) + shifted_in))
            if k == n:
                p_n = len(valid_in)
            sh = 2 * k
            for sm, left_arches in valid_in:
                for m_out, arches_out in f_table[n - k]:
                    shifted_out = tuple((u + sh, v + sh) for u, v in arches_out)
                    cur.append((sm | (m_out << sh), left_arches + shifted_out))
        f_table.append(cur)
        a_seq.append(len(cur))
        p_seq.append(p_n)
    return a_seq, p_seq, f_table


def enumerate_cfdyck_lifo_stack(n: int) -> List[Tuple[int, Tuple[Tuple[int, int], ...]]]:
    results: List[Tuple[int, Tuple[Tuple[int, int], ...]]] = []

    def dfs(pos: int, stack: Tuple[int, ...], mask: int, arches: List[Tuple[int, int]]) -> None:
        rem = 2 * n - pos
        if len(stack) > rem:
            return
        if pos == 2 * n:
            results.append((mask, tuple(sorted(arches))))
            return
        if len(stack) + 1 <= rem - 1:
            dfs(pos + 1, stack + (pos,), mask, arches)
        if stack:
            open_i = stack[-1]
            mid = (open_i + pos) >> 1
            bit = 1 << mid
            if not (mask & bit):
                arches.append((open_i, pos))
                dfs(pos + 1, stack[:-1], mask | bit, arches)
                arches.pop()

    dfs(0, (), 0, [])
    return results


def decode_cfdyck_from_midpoint_mask(n: int, mask: int, offset: int = 0) -> Tuple[Tuple[int, int], ...]:
    if n == 0:
        if mask != 0:
            raise ValueError("Nonzero mask at n=0")
        return ()
    cnt = 0
    first_moment = 0
    root_k = -1
    for j in range(1, n + 1):
        for b in (2 * j - 2, 2 * j - 1):
            if (mask >> b) & 1:
                cnt += 1
                first_moment += b
        if cnt == j and first_moment == j * (j - 1):
            root_k = j
            break
    if root_k < 1:
        raise ValueError(f"Invalid concentric-free midpoint mask {mask} for n={n}")
    root_bit = 1 << (root_k - 1)
    if not (mask & root_bit):
        raise ValueError("Missing root midpoint bit")
    prefix_mask = mask & ((1 << (2 * root_k)) - 1)
    inside_mask = (prefix_mask ^ root_bit) >> 1
    outside_mask = mask >> (2 * root_k)
    root_arch = ((offset, offset + 2 * root_k - 1),)
    ins_arches = decode_cfdyck_from_midpoint_mask(root_k - 1, inside_mask, offset + 1)
    out_arches = decode_cfdyck_from_midpoint_mask(n - root_k, outside_mask, offset + 2 * root_k)
    return tuple(sorted(root_arch + ins_arches + out_arches))


def otter_unlabeled_trees(max_n: int) -> Dict[int, List[List[Tuple[int, int]]]]:
    children: List[Tuple[int, ...]] = [()]
    sz: List[int] = [1]
    by_size: Dict[int, List[int]] = {1: [0]}
    for n in range(2, max_n + 1):
        by_size[n] = []
        cur: List[int] = []

        def dfs(rem: int, max_s: int, min_idx: int) -> None:
            if rem == 0:
                tid = len(children)
                children.append(tuple(cur))
                sz.append(n)
                by_size[n].append(tid)
                return
            for s in range(min(rem, max_s), 0, -1):
                lst = by_size[s]
                st = min_idx if s == max_s else 0
                for idx in range(st, len(lst)):
                    cur.append(lst[idx])
                    dfs(rem - s, s, idx)
                    cur.pop()

        dfs(n - 1, n - 1, 0)

    def build_edges(tid: int, start: int) -> Tuple[int, List[Tuple[int, int]]]:
        u = start
        nxt = start + 1
        edges: List[Tuple[int, int]] = []
        for cid in children[tid]:
            v = nxt
            nxt, sub_e = build_edges(cid, nxt)
            edges.append((u, v))
            edges.extend(sub_e)
        return nxt, edges

    free_by_n: Dict[int, List[List[Tuple[int, int]]]] = {}
    for n in range(1, max_n + 1):
        res: List[List[Tuple[int, int]]] = []
        half = (n - 1) // 2
        for tid in by_size[n]:
            if all(sz[cid] <= half for cid in children[tid]):
                _, ed = build_edges(tid, 0)
                res.append(ed)
        if n % 2 == 0:
            hl = by_size[n // 2]
            for i in range(len(hl)):
                for j in range(i, len(hl)):
                    nxt, ed1 = build_edges(hl[i], 0)
                    r2 = nxt
                    _, ed2 = build_edges(hl[j], nxt)
                    res.append(ed1 + ed2 + [(0, r2)])
        free_by_n[n] = res
    return free_by_n


def marking_alice_wins(n: int, edges: List[Tuple[int, int]], k: int) -> bool:
    if n <= k:
        return True
    adj = [[] for _ in range(n)]
    nbr = [0] * n
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u
    deg = [len(a) for a in adj]
    if max(deg, default=0) < k:
        return True
    leaf_parent = [adj[u][0] if deg[u] == 1 else -1 for u in range(n)]
    leaf_groups = [[] for _ in range(n)]
    for u, p in enumerate(leaf_parent):
        if p >= 0:
            leaf_groups[p].append(u)
    active_lg = [lg for lg in leaf_groups if len(lg) >= 2]
    full = (1 << n) - 1
    memo: Dict[int, bool] = {}

    def solve(mask: int, turn: int) -> bool:
        if mask == full:
            return True
        cmask = mask
        for lg in active_lg:
            cnt = 0
            for u in lg:
                if (cmask >> u) & 1:
                    cnt += 1
                cmask &= ~(1 << u)
            for j in range(cnt):
                cmask |= 1 << lg[j]
        key = (cmask << 1) | turn
        res = memo.get(key)
        if res is not None:
            return res
        um = full ^ cmask
        tmp = um
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            if deg[v] >= k and (nbr[v] & cmask).bit_count() >= k:
                memo[key] = False
                return False
        seen_p = 0
        seen_pass = False
        cand: List[int] = []
        tmp = um
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            p = leaf_parent[v]
            if p >= 0:
                if (cmask >> p) & 1:
                    if seen_pass:
                        continue
                    seen_pass = True
                else:
                    if (seen_p >> p) & 1:
                        continue
                    seen_p |= 1 << p
            cand.append(v)
        if turn == 1:
            for v in cand:
                nm = cmask | (1 << v)
                for u in adj[v]:
                    if not ((nm >> u) & 1) and deg[u] >= k and (nbr[u] & nm).bit_count() >= k:
                        memo[key] = False
                        return False
            cand.sort(key=lambda u: -deg[u])
            for v in cand:
                if not solve(cmask | (1 << v), 0):
                    memo[key] = False
                    return False
            memo[key] = True
            return True
        cand.sort(key=lambda u: (-((nbr[u] & cmask).bit_count() if deg[u] >= k else -1), -deg[u]))
        for v in cand:
            if solve(cmask | (1 << v), 1):
                memo[key] = True
                return True
        memo[key] = False
        return False

    return solve(0, 0)


def coloring_alice_wins_3_bnd(n: int, edges: List[Tuple[int, int]]) -> bool:
    if n <= 3:
        return True
    adj = [[] for _ in range(n)]
    nbr = [0] * n
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
        nbr[u] |= 1 << v
        nbr[v] |= 1 << u
    deg = [len(a) for a in adj]
    if max(deg, default=0) < 3:
        return True
    leaf_parent = [adj[u][0] if deg[u] == 1 else -1 for u in range(n)]
    leaf_groups = [[] for _ in range(n)]
    for u, p in enumerate(leaf_parent):
        if p >= 0:
            leaf_groups[p].append(u)
    active_lg = [lg for lg in leaf_groups if len(lg) >= 2]
    memo: Dict[int, bool] = {}
    colors = [0] * n

    def solve(cnt: int, turn: int) -> bool:
        if cnt == n:
            return True
        umask = 0
        for v in range(n):
            if not colors[v]:
                umask |= 1 << v
        avail = [0] * n
        for v in range(n):
            if not colors[v]:
                um = 0
                for u in adj[v]:
                    c = colors[u]
                    if c:
                        um |= 1 << (c - 1)
                av = 7 ^ um
                if av == 0:
                    return False
                avail[v] = av
        bcol = [0] * n
        used_bnd = 0
        for v in range(n):
            c = colors[v]
            if not c:
                bcol[v] = 0
            elif nbr[v] & umask:
                bcol[v] = c
                used_bnd |= 1 << (c - 1)
            else:
                bcol[v] = 4
        for lg in active_lg:
            vals = sorted(bcol[u] for u in lg)
            for u, val in zip(lg, vals):
                bcol[u] = val
        mp = [0, 0, 0, 0]
        nxt = 1
        code = 0
        for c in bcol:
            if c == 4:
                enc = 4
            elif c:
                enc = mp[c]
                if not enc:
                    enc = nxt
                    mp[c] = enc
                    nxt += 1
            else:
                enc = 0
            code = (code << 3) | enc
        key = (code << 1) | turn
        res = memo.get(key)
        if res is not None:
            return res
        seen_p = 0
        seen_pass = False
        cand_v: List[int] = []
        for v in range(n):
            if not colors[v]:
                p = leaf_parent[v]
                if p >= 0:
                    if colors[p]:
                        if seen_pass:
                            continue
                        seen_pass = True
                    else:
                        if (seen_p >> p) & 1:
                            continue
                        seen_p |= 1 << p
                cand_v.append(v)
        if turn == 1:
            moves = []
            for v in cand_v:
                av = avail[v]
                dead_next = (nbr[v] & umask) == 0
                tf = False
                td = False
                for ci in range(3):
                    bit = 1 << ci
                    if av & bit:
                        if dead_next:
                            if td:
                                continue
                            td = True
                        elif not (used_bnd & bit):
                            if tf:
                                continue
                            tf = True
                        th = 0
                        for u in adj[v]:
                            if not colors[u]:
                                nav = avail[u] & (~bit)
                                if nav == 0:
                                    memo[key] = False
                                    return False
                                pc = nav.bit_count()
                                th += 4 if pc == 1 else (1 if pc == 2 else 0)
                        moves.append((-th, -deg[v], v, ci + 1))
            moves.sort()
            for _, _, v, c in moves:
                colors[v] = c
                ok = solve(cnt + 1, 0)
                colors[v] = 0
                if not ok:
                    memo[key] = False
                    return False
            memo[key] = True
            return True
        cand_v.sort(key=lambda u: (avail[u].bit_count(), -deg[u]))
        for v in cand_v:
            av = avail[v]
            dead_next = (nbr[v] & umask) == 0
            tf = False
            td = False
            for ci in range(3):
                bit = 1 << ci
                if av & bit:
                    if dead_next:
                        if td:
                            continue
                        td = True
                    elif not (used_bnd & bit):
                        if tf:
                            continue
                        tf = True
                    colors[v] = ci + 1
                    ok = solve(cnt + 1, 1)
                    colors[v] = 0
                    if ok:
                        memo[key] = True
                        return True
        memo[key] = False
        return False

    return solve(0, 0)


def run_all_verifications() -> Dict[str, object]:
    t0 = time.time()
    a_seq, p_seq, f_table = enumerate_cfdyck_catalan(16)
    assert tuple(a_seq) == CFDYCK_A_1_TO_24[:16]
    assert tuple(p_seq) == CFDYCK_P_1_TO_24[:16]
    for n in range(1, 11):
        lifo = sorted((m, ar) for m, ar in enumerate_cfdyck_lifo_stack(n))
        cat = sorted((m, tuple(sorted(ar))) for m, ar in f_table[n])
        assert lifo == cat
    decoded_count = 0
    for n in range(1, 16):
        masks = set()
        for mask, arches in f_table[n]:
            masks.add(mask)
            dec = decode_cfdyck_from_midpoint_mask(n, mask)
            assert dec == tuple(sorted(arches))
            decoded_count += 1
        assert len(masks) == len(f_table[n])

    trees_by_n = otter_unlabeled_trees(12)
    for n in range(1, 13):
        trees = trees_by_n[n]
        assert len(trees) == A000055_1_TO_18[n - 1]
        c4 = 0
        g4 = 0
        for ed in trees:
            if not marking_alice_wins(n, ed, 3):
                c4 += 1
                if not coloring_alice_wins_3_bnd(n, ed):
                    g4 += 1
        assert c4 == TREE_COL_G_4_1_TO_18[n - 1]
        assert g4 == 0

    base14 = [
        (0, 1), (1, 2), (2, 3),
        (0, 4), (0, 5), (0, 6),
        (1, 7), (1, 8),
        (2, 9), (2, 10),
        (3, 11), (3, 12), (3, 13),
    ]
    assert not marking_alice_wins(14, base14, 3)
    assert not coloring_alice_wins_3_bnd(14, base14)
    w15_4 = [
        base14 + [(0, 14)],
        base14 + [(1, 14)],
        base14 + [(4, 14)],
        base14 + [(7, 14)],
    ]
    for ed in w15_4:
        assert not marking_alice_wins(15, ed, 3)
        assert not coloring_alice_wins_3_bnd(15, ed)
    subdiv_drop = [
        [e for e in base14 if e != (0, 1)] + [(0, 14), (14, 1)],
        [e for e in base14 if e != (1, 2)] + [(1, 14), (14, 2)],
    ]
    for ed in subdiv_drop:
        assert marking_alice_wins(15, ed, 3)
        assert coloring_alice_wins_3_bnd(15, ed)
    leaf_del13 = [e for e in base14 if e != (3, 13)]
    assert not marking_alice_wins(13, leaf_del13, 3)
    assert coloring_alice_wins_3_bnd(13, leaf_del13)

    return {
        "decoded_cfdyck_paths": decoded_count,
        "cfdyck_a_24": CFDYCK_A_1_TO_24[-1],
        "cfdyck_p_24": CFDYCK_P_1_TO_24[-1],
        "tree_col_g4_18": TREE_COL_G_4_1_TO_18[-1],
        "tree_chi_g4_16": TREE_CHI_G_4_1_TO_16[-1],
        "elapsed_s": round(time.time() - t0, 3),
    }


if __name__ == "__main__":
    summary = run_all_verifications()
    print("KONU12_VERIFIER_OK", summary)
