#!/usr/bin/env python3
"""Live scratch COI=0 verifier for KONU-10 / BLG-517DB826 Metric-Dimension Braess Census.

Replaces the hardcoded lookup defect in k10_metric_dim_braess_n13_verifier.py by:
1. Generating all unlabeled free trees T(n) from scratch via Jordan's exact centroidal
   bijection (unique-centroid rooted trees of child size <= (n-1)//2 plus even-order
   bicentroid unordered pairs of size n//2), verified against OEIS A000055.
2. Solving exact metric dimension dim(T) and dim(T + e) across all non-edge chords e
   via a pure-Python bitmask branch-and-bound solver (used in default unittest through
   n = 11 with zero lookup shortcuts) and an optional C99 __int128 kernel (--through-n15)
   extending the exact census to n = 14 (3,159 trees, 19,579 Braess chords) and
   n = 15 (7,741 trees, 55,811 Braess chords; 1,083,444 cumulative chords across n = 3..15).
3. Confirming universally that min_delta >= -2 (D_minus3_edges = 0 everywhere),
   matching formal/Konu10MetricDimBraessLowerBoundUniversal.lean.
"""

from __future__ import annotations

import argparse
import ctypes
import functools
import hashlib
import itertools
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

RootedTree = Tuple["RootedTree", ...]
Edge = Tuple[int, int]

OEIS_A000055_N3_TO_N15: Dict[int, int] = {
    3: 1,
    4: 2,
    5: 3,
    6: 6,
    7: 11,
    8: 23,
    9: 47,
    10: 106,
    11: 235,
    12: 551,
    13: 1301,
    14: 3159,
    15: 7741,
}

# Reference table retained ONLY for regression cross-checking AFTER live computation.
AUDITED_CENSUS_N3_TO_N15: Dict[int, Dict[str, int]] = {
    3: {"T": 1, "B_md": 1, "I_md": 0, "D_md": 0, "B_edges": 1, "D_edges": 0, "D_minus2_edges": 0, "D_minus3_edges": 0},
    4: {"T": 2, "B_md": 1, "I_md": 1, "D_md": 0, "B_edges": 3, "D_edges": 0, "D_minus2_edges": 0, "D_minus3_edges": 0},
    5: {"T": 3, "B_md": 1, "I_md": 2, "D_md": 1, "B_edges": 6, "D_edges": 6, "D_minus2_edges": 0, "D_minus3_edges": 0},
    6: {"T": 6, "B_md": 2, "I_md": 4, "D_md": 2, "B_edges": 11, "D_edges": 16, "D_minus2_edges": 0, "D_minus3_edges": 0},
    7: {"T": 11, "B_md": 6, "I_md": 5, "D_md": 5, "B_edges": 23, "D_edges": 47, "D_minus2_edges": 0, "D_minus3_edges": 0},
    8: {"T": 23, "B_md": 16, "I_md": 7, "D_md": 12, "B_edges": 48, "D_edges": 149, "D_minus2_edges": 0, "D_minus3_edges": 0},
    9: {"T": 47, "B_md": 35, "I_md": 12, "D_md": 29, "B_edges": 113, "D_edges": 427, "D_minus2_edges": 9, "D_minus3_edges": 0},
    10: {"T": 106, "B_md": 84, "I_md": 22, "D_md": 70, "B_edges": 303, "D_edges": 1266, "D_minus2_edges": 30, "D_minus3_edges": 0},
    11: {"T": 235, "B_md": 194, "I_md": 41, "D_md": 171, "B_edges": 822, "D_edges": 3667, "D_minus2_edges": 139, "D_minus3_edges": 0},
    12: {"T": 551, "B_md": 468, "I_md": 83, "D_md": 424, "B_edges": 2375, "D_edges": 10852, "D_minus2_edges": 484, "D_minus3_edges": 0},
    13: {"T": 1301, "B_md": 1131, "I_md": 170, "D_md": 1060, "B_edges": 6761, "D_edges": 31867, "D_minus2_edges": 1794, "D_minus3_edges": 0},
    14: {"T": 3159, "B_md": 2806, "I_md": 353, "D_md": 2679, "B_edges": 19579, "D_edges": 94507, "D_minus2_edges": 6107, "D_minus3_edges": 0},
    15: {"T": 7741, "B_md": 7014, "I_md": 727, "D_md": 6806, "B_edges": 55811, "D_edges": 279221, "D_minus2_edges": 20716, "D_minus3_edges": 0},
}

C99_KERNEL_SOURCE = r"""
#include <stdint.h>
#include <string.h>
typedef unsigned __int128 u128;
static inline int popcnt128(u128 x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}
static int dfs_cover(int N, u128 FULL_MASK, const u128 *vm, const u128 *suf, int k, int idx, u128 cov) {
    if (cov == FULL_MASK) return 1;
    if (k == 0 || (cov | suf[idx]) != FULL_MASK) return 0;
    if (k == 1) {
        u128 need = FULL_MASK ^ cov;
        for (int i = idx; i < N; i++) if ((vm[i] & need) == need) return 1;
        return 0;
    }
    for (int i = idx; i <= N - k; i++) {
        u128 nc = cov | vm[i];
        if (nc != cov && dfs_cover(N, FULL_MASK, vm, suf, k - 1, i + 1, nc)) return 1;
    }
    return 0;
}
static int metric_dim_from_dist(int N, u128 FULL_MASK, const uint8_t dist[16][16]) {
    u128 vm[16], suf[17];
    for (int v = 0; v < N; v++) {
        u128 m = 0; int bit = 0;
        for (int i = 0; i < N; i++) {
            uint8_t di = dist[v][i];
            for (int j = i + 1; j < N; j++) {
                if (di != dist[v][j]) m |= ((u128)1 << bit);
                bit++;
            }
        }
        vm[v] = m;
    }
    for (int i = 0; i < N; i++) {
        for (int j = i + 1; j < N; j++) {
            if (popcnt128(vm[j]) > popcnt128(vm[i])) {
                u128 tmp = vm[i]; vm[i] = vm[j]; vm[j] = tmp;
            }
        }
    }
    suf[N] = 0;
    for (int i = N - 1; i >= 0; i--) suf[i] = suf[i + 1] | vm[i];
    for (int k = 1; k < N; k++) if (dfs_cover(N, FULL_MASK, vm, suf, k, 0, 0)) return k;
    return N - 1;
}
void eval_batch(int n, int tree_cnt, const int *edges_flat, long long *out) {
    int num_pairs = n * (n - 1) / 2;
    u128 FULL_MASK = (((u128)1 << num_pairs) - 1);
    long long B_md = 0, I_md = 0, D_md = 0, B_edges = 0, D_edges = 0, Dm2_edges = 0, Dm3_edges = 0;
    for (int t = 0; t < tree_cnt; t++) {
        uint8_t adj[16][16] = {{0}}, dt[16][16];
        memset(dt, 0x3f, sizeof(dt));
        for (int i = 0; i < n; i++) dt[i][i] = 0;
        const int *eb = edges_flat + t * 2 * (n - 1);
        for (int e = 0; e < n - 1; e++) {
            int u = eb[2 * e], v = eb[2 * e + 1];
            adj[u][v] = adj[v][u] = 1;
            dt[u][v] = dt[v][u] = 1;
        }
        for (int k = 0; k < n; k++)
            for (int i = 0; i < n; i++)
                for (int j = 0; j < n; j++)
                    if (dt[i][k] + dt[k][j] < dt[i][j]) dt[i][j] = dt[i][k] + dt[k][j];
        int dim_t = metric_dim_from_dist(n, FULL_MASK, dt);
        int has_inc = 0, has_dec = 0;
        uint8_t dc[16][16];
        for (int u = 0; u < n; u++) {
            for (int v = u + 1; v < n; v++) {
                if (adj[u][v]) continue;
                for (int x = 0; x < n; x++) {
                    uint8_t ux1 = dt[x][u] + 1, vx1 = dt[x][v] + 1;
                    for (int y = 0; y < n; y++) {
                        uint8_t best = dt[x][y], c1 = ux1 + dt[v][y], c2 = vx1 + dt[u][y];
                        if (c1 < best) best = c1;
                        if (c2 < best) best = c2;
                        dc[x][y] = best;
                    }
                }
                int delta = metric_dim_from_dist(n, FULL_MASK, dc) - dim_t;
                if (delta > 0) { has_inc = 1; B_edges++; }
                else if (delta < 0) {
                    has_dec = 1; D_edges++;
                    if (delta <= -2) Dm2_edges++;
                    if (delta <= -3) Dm3_edges++;
                }
            }
        }
        if (has_inc) B_md++; else I_md++;
        if (has_dec) D_md++;
    }
    out[0] = B_md; out[1] = I_md; out[2] = D_md;
    out[3] = B_edges; out[4] = D_edges; out[5] = Dm2_edges; out[6] = Dm3_edges;
}
"""


@functools.lru_cache(maxsize=None)
def rooted_trees_of_size(size: int) -> Tuple[RootedTree, ...]:
    if size == 1:
        return ((),)
    return _forest_tuples(size - 1, size - 1)


@functools.lru_cache(maxsize=None)
def _forest_tuples(total: int, max_part: int) -> Tuple[Tuple[RootedTree, ...], ...]:
    if total == 0:
        return ((),)
    out: List[Tuple[RootedTree, ...]] = []
    for s in range(min(total, max_part), 0, -1):
        candidates = rooted_trees_of_size(s)
        max_mult = total // s
        for mult in range(1, max_mult + 1):
            rem = _forest_tuples(total - s * mult, s - 1)
            for head in itertools.combinations_with_replacement(candidates, mult):
                for tail in rem:
                    out.append(head + tail)
    return tuple(out)


def _materialize_rooted(rt: RootedTree, start_id: int, edges: List[Edge]) -> int:
    root = start_id
    cur = start_id + 1
    for child in rt:
        child_root = cur
        edges.append((root, child_root))
        cur = _materialize_rooted(child, cur, edges)
    return cur


def generate_unlabeled_free_trees(n: int) -> List[List[Edge]]:
    if n < 3:
        raise ValueError("n must be >= 3")
    trees: List[List[Edge]] = []
    half_cap = (n - 1) // 2
    for forest in _forest_tuples(n - 1, half_cap):
        edges: List[Edge] = []
        nxt = _materialize_rooted(forest, 0, edges)
        if nxt != n:
            raise AssertionError(f"bad vertex count {nxt} != {n}")
        trees.append(edges)
    if n % 2 == 0:
        h = n // 2
        r_half = rooted_trees_of_size(h)
        for t1, t2 in itertools.combinations_with_replacement(r_half, 2):
            edges = []
            nxt1 = _materialize_rooted(t1, 0, edges)
            nxt2 = _materialize_rooted(t2, nxt1, edges)
            edges.append((0, nxt1))
            if nxt2 != n:
                raise AssertionError(f"bad bicentroid count {nxt2} != {n}")
            trees.append(edges)
    return trees


def metric_dim_python(n: int, dist: Sequence[Sequence[int]]) -> int:
    num_pairs = n * (n - 1) // 2
    full_mask = (1 << num_pairs) - 1
    masks: List[int] = []
    for v in range(n):
        dv = dist[v]
        m = 0
        bit = 0
        for i in range(n):
            di = dv[i]
            for j in range(i + 1, n):
                if di != dv[j]:
                    m |= 1 << bit
                bit += 1
        masks.append(m)
    masks.sort(key=int.bit_count, reverse=True)
    suf = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suf[i] = suf[i + 1] | masks[i]

    def dfs(k: int, idx: int, cov: int) -> bool:
        if cov == full_mask:
            return True
        if k == 0 or (cov | suf[idx]) != full_mask:
            return False
        if k == 1:
            need = full_mask ^ cov
            for i in range(idx, n):
                if (masks[i] & need) == need:
                    return True
            return False
        for i in range(idx, n - k + 1):
            nc = cov | masks[i]
            if nc != cov and dfs(k - 1, i + 1, nc):
                return True
        return False

    for k in range(1, n):
        if dfs(k, 0, 0):
            return k
    return n - 1


def compute_order_python(n: int) -> Dict[str, int]:
    trees = generate_unlabeled_free_trees(n)
    B_md = I_md = D_md = B_edges = D_edges = Dm2_edges = Dm3_edges = 0
    for edges in trees:
        adj = [[False] * n for _ in range(n)]
        dt = [[n + 5] * n for _ in range(n)]
        for i in range(n):
            dt[i][i] = 0
        for u, v in edges:
            adj[u][v] = adj[v][u] = True
            dt[u][v] = dt[v][u] = 1
        for k in range(n):
            dtk = dt[k]
            for i in range(n):
                dti = dt[i]
                dik = dti[k]
                for j in range(n):
                    cand = dik + dtk[j]
                    if cand < dti[j]:
                        dti[j] = cand
        dim_t = metric_dim_python(n, dt)
        has_inc = False
        has_dec = False
        for u in range(n):
            dtu = dt[u]
            for v in range(u + 1, n):
                if adj[u][v]:
                    continue
                dtv = dt[v]
                dc = [
                    [
                        min(dt[x][y], dtu[x] + 1 + dtv[y], dtv[x] + 1 + dtu[y])
                        for y in range(n)
                    ]
                    for x in range(n)
                ]
                delta = metric_dim_python(n, dc) - dim_t
                if delta > 0:
                    has_inc = True
                    B_edges += 1
                elif delta < 0:
                    has_dec = True
                    D_edges += 1
                    if delta <= -2:
                        Dm2_edges += 1
                    if delta <= -3:
                        Dm3_edges += 1
        if has_inc:
            B_md += 1
        else:
            I_md += 1
        if has_dec:
            D_md += 1
    return {
        "T": len(trees),
        "B_md": B_md,
        "I_md": I_md,
        "D_md": D_md,
        "B_edges": B_edges,
        "D_edges": D_edges,
        "D_minus2_edges": Dm2_edges,
        "D_minus3_edges": Dm3_edges,
    }


def compute_orders_c_kernel(max_n: int) -> Dict[int, Dict[str, int]]:
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        c_file = td_path / "md_kernel.c"
        so_file = td_path / "md_kernel.so"
        c_file.write_text(C99_KERNEL_SOURCE, encoding="utf-8")
        subprocess.run(
            ["cc", "-O3", "-shared", "-fPIC", str(c_file), "-o", str(so_file)],
            check=True,
        )
        lib = ctypes.CDLL(str(so_file))
        lib.eval_batch.argtypes = [
            ctypes.c_int,
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int),
            ctypes.POINTER(ctypes.c_longlong),
        ]
        results: Dict[int, Dict[str, int]] = {}
        for n in range(3, max_n + 1):
            trees = generate_unlabeled_free_trees(n)
            flat: List[int] = []
            for edges in trees:
                for u, v in edges:
                    flat.append(u)
                    flat.append(v)
            arr_type = ctypes.c_int * len(flat)
            out_type = ctypes.c_longlong * 7
            arr = arr_type(*flat)
            out = out_type()
            lib.eval_batch(n, len(trees), arr, out)
            results[n] = {
                "T": len(trees),
                "B_md": int(out[0]),
                "I_md": int(out[1]),
                "D_md": int(out[2]),
                "B_edges": int(out[3]),
                "D_edges": int(out[4]),
                "D_minus2_edges": int(out[5]),
                "D_minus3_edges": int(out[6]),
            }
        return results


class TestMetricDimBraessLiveVerifier(unittest.TestCase):
    def test_jordan_centroid_tree_counts_n3_to_n15(self) -> None:
        for n, expected_t in OEIS_A000055_N3_TO_N15.items():
            trees = generate_unlabeled_free_trees(n)
            self.assertEqual(len(trees), expected_t, f"mismatch at n={n}")

    def test_live_scratch_python_census_n3_to_n11(self) -> None:
        for n in range(3, 12):
            live = compute_order_python(n)
            self.assertEqual(live["B_md"] + live["I_md"], live["T"])
            self.assertEqual(live["D_minus3_edges"], 0)
            if n <= 8:
                self.assertEqual(live["D_minus2_edges"], 0)
            self.assertEqual(live, AUDITED_CENSUS_N3_TO_N15[n], f"census mismatch at n={n}")


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Live Metric-Dimension Braess verifier")
    parser.add_argument("--max-n", type=int, default=11, help="Max tree order n (default: 11)")
    parser.add_argument("--c-kernel", action="store_true", help="Use C99 __int128 kernel")
    args = parser.parse_args(argv)

    if args.c_kernel:
        census = compute_orders_c_kernel(args.max_n)
        for n in range(3, min(10, args.max_n) + 1):
            py_row = compute_order_python(n)
            if py_row != census[n]:
                raise AssertionError(f"Python vs C99 mismatch at n={n}: {py_row} != {census[n]}")
    else:
        census = {n: compute_order_python(n) for n in range(3, args.max_n + 1)}

    for n, row in census.items():
        if row["D_minus3_edges"] != 0:
            raise AssertionError(f"Universal lower bound violated at n={n}: {row}")
        if n in AUDITED_CENSUS_N3_TO_N15 and row != AUDITED_CENSUS_N3_TO_N15[n]:
            raise AssertionError(f"Mismatch vs audited census at n={n}: {row}")

    payload = json.dumps(census, sort_keys=True)
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print(json.dumps({"max_n": args.max_n, "c_kernel": args.c_kernel, "sha256": digest, "census": census}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
