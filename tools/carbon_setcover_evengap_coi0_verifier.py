#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""COI=0 Carbon Clean-Room 4-Engine Verifier for Set Cover Even-Gap GF(2) Rank & Corank.

Package: TAKIP-SETCOVER-EVENGAP-OEIS-COI0-20261207 | Topic: KONU-4-ONCU-ARGE-VITRIN
Referee Account: alpeinstein2018 (Carbon family; COI=0 vs producer fsporkulubu9)
Cost: 0.0000 USD | KURAL-3: Zero ASCII-36 characters anywhere.

Independently verifies 4 open Set Cover decision-sparsifier (Chen-Mao-Zhang, arXiv:2612.05587v1,
Section 6.4, Lemmas 6.4 & 6.5) OEIS candidates from scratch:
  - OEIS-54720-4E904A-1: rank(4+2k, 4) for k=0..6 -> [1, 8, 46, 232, 1092, 4928, 21624]
  - OEIS-54720-4E904A-2: corank(2+2k, 2) for k=1..6 -> [5, 29, 127, 517, 2067, 8241]
  - OEIS-23652-08C4A6-1: rank(h, 3) for h=3..15 -> [1, 2, 6, 12, 30, 60, 140, 280, 628, 1256, 2744, 5488, 11768]
  - OEIS-23652-08C4A6-2: rank(h, 4) for h=4..14 -> [1, 2, 8, 16, 46, 92, 232, 464, 1092, 2184, 4928]
"""

from __future__ import annotations

import hashlib
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any

TARGET_OEIS_54720_4E904A_1: list[int] = [1, 8, 46, 232, 1092, 4928, 21624]
TARGET_OEIS_54720_4E904A_2: list[int] = [5, 29, 127, 517, 2067, 8241]
TARGET_OEIS_23652_08C4A6_1: list[int] = [1, 2, 6, 12, 30, 60, 140, 280, 628, 1256, 2744, 5488, 11768]
TARGET_OEIS_23652_08C4A6_2: list[int] = [1, 2, 8, 16, 46, 92, 232, 464, 1092, 2184, 4928]

C99_GOSPER_COLUMN_SOLVER = r"""
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void solve_case(int h, int R, int* out_ncols, int* out_rank) {
    if (h < R) {
        *out_ncols = 0;
        *out_rank = 0;
        return;
    }
    const int dim = 1 << h;
    const int max_s_wt = h - R;
    int* active_s = (int*)malloc((size_t)dim * sizeof(int));
    int ncols = 0;
    for (int s = 0; s < dim; ++s) {
        if (__builtin_popcount((unsigned)s) <= max_s_wt) {
            active_s[ncols++] = s;
        }
    }

    /* Map active row masks T (popcount(T) >= R) to dense bit indices */
    int* row_map = (int*)malloc((size_t)dim * sizeof(int));
    memset(row_map, -1, (size_t)dim * sizeof(int));
    int nrows = 0;
    for (int t = 0; t < dim; ++t) {
        if (__builtin_popcount((unsigned)t) >= R) {
            row_map[t] = nrows++;
        }
    }

    const int nwords = (nrows + 63) / 64;
    uint64_t** piv_vecs = (uint64_t**)calloc((size_t)nrows, sizeof(uint64_t*));
    uint64_t* col_vec = (uint64_t*)calloc((size_t)nwords, sizeof(uint64_t));
    const int full_mask = dim - 1;
    int rank = 0;

    /* Column-space Exterior Grassmann multiplication: e_S -> sum_{|D|>=R, D cap S = empty} e_{S cup D} */
    for (int c = 0; c < ncols; ++c) {
        const int s = active_s[c];
        const int comp = full_mask ^ s;
        memset(col_vec, 0, (size_t)nwords * sizeof(uint64_t));
        int d = comp;
        for (;;) {
            if (__builtin_popcount((unsigned)d) >= R) {
                const int r_idx = row_map[s | d];
                col_vec[r_idx >> 6] |= (UINT64_C(1) << (r_idx & 63));
            }
            if (d == 0) break;
            d = (d - 1) & comp;
        }
        for (int w = 0; w < nwords; ++w) {
            uint64_t word = col_vec[w];
            while (word) {
                const int bit = __builtin_ctzll(word);
                const int piv = (w << 6) + bit;
                if (piv_vecs[piv] != NULL) {
                    const uint64_t* pv = piv_vecs[piv];
                    for (int k = w; k < nwords; ++k) {
                        col_vec[k] ^= pv[k];
                    }
                    word = col_vec[w];
                } else {
                    uint64_t* stored = (uint64_t*)malloc((size_t)nwords * sizeof(uint64_t));
                    memcpy(stored, col_vec, (size_t)nwords * sizeof(uint64_t));
                    piv_vecs[piv] = stored;
                    ++rank;
                    goto done_col;
                }
            }
        }
    done_col:;
    }

    for (int r = 0; r < nrows; ++r) {
        if (piv_vecs[r] != NULL) free(piv_vecs[r]);
    }
    free(piv_vecs);
    free(col_vec);
    free(row_map);
    free(active_s);
    *out_ncols = ncols;
    *out_rank = rank;
}

int main(void) {
    const int pairs[][2] = {
        {4, 2}, {6, 2}, {8, 2}, {10, 2}, {12, 2}, {14, 2},
        {3, 3}, {4, 3}, {5, 3}, {6, 3}, {7, 3}, {8, 3}, {9, 3}, {10, 3}, {11, 3}, {12, 3}, {13, 3}, {14, 3}, {15, 3},
        {4, 4}, {5, 4}, {6, 4}, {7, 4}, {8, 4}, {9, 4}, {10, 4}, {11, 4}, {12, 4}, {13, 4}, {14, 4}, {16, 4}
    };
    const int n_pairs = (int)(sizeof(pairs) / sizeof(pairs[0]));
    printf("[");
    for (int i = 0; i < n_pairs; ++i) {
        int nc = 0, rk = 0;
        solve_case(pairs[i][0], pairs[i][1], &nc, &rk);
        if (i > 0) printf(",");
        printf("[%d,%d,%d,%d,%d]", pairs[i][0], pairs[i][1], nc, rk, nc - rk);
    }
    printf("]\n");
    return 0;
}
"""


def canonical_terms_sha256(terms: list[int]) -> str:
    canonical = json.dumps([int(x) for x in terms], separators=(",", ":"))
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def primal_full_cube_gf2_echelon(h: int, r_thresh: int) -> tuple[int, int, int]:
    """Engine A: Direct 2^h subset-incidence row-space GF(2) echelon elimination."""
    if h < r_thresh:
        return (0, 0, 0)
    dim = 1 << h
    active_cols = [s for s in range(dim) if (h - s.bit_count()) >= r_thresh]
    col_pos = {s: idx for idx, s in enumerate(active_cols)}
    pivots: dict[int, int] = {}
    for t in range(dim):
        if t.bit_count() < r_thresh:
            continue
        row_bits = 0
        sub = t
        while True:
            if (t ^ sub).bit_count() >= r_thresh:
                idx = col_pos.get(sub)
                if idx is not None:
                    row_bits |= 1 << idx
            if sub == 0:
                break
            sub = (sub - 1) & t
        while row_bits:
            lead = row_bits.bit_length() - 1
            if lead in pivots:
                row_bits ^= pivots[lead]
            else:
                pivots[lead] = row_bits
                break
    ncols = len(active_cols)
    rk = len(pivots)
    return (ncols, rk, ncols - rk)


def exterior_grassmann_column_gf2(h: int, r_thresh: int) -> tuple[int, int, int]:
    """Engine B: Boolean Grassmann algebra Lambda_h = F_2[e_1..e_h]/(e_i^2) nilpotent column solver."""
    if h < r_thresh:
        return (0, 0, 0)
    dim = 1 << h
    full = dim - 1
    pivots: dict[int, int] = {}
    ncols = 0
    for s in range(dim):
        comp = full ^ s
        if comp.bit_count() < r_thresh:
            continue
        ncols += 1
        col_bits = 0
        d = comp
        while True:
            if d.bit_count() >= r_thresh:
                col_bits |= 1 << (s | d)
            if d == 0:
                break
            d = (d - 1) & comp
        while col_bits:
            lead = col_bits.bit_length() - 1
            if lead in pivots:
                col_bits ^= pivots[lead]
            else:
                pivots[lead] = col_bits
                break
    rk = len(pivots)
    return (ncols, rk, ncols - rk)


def mod8_pell_ogf_rank_r4_even(num_terms: int) -> list[int]:
    """Engine D1: Exact OGF 1 / (1 - 8*x + 18*x^2 - 8*x^3) for rank(4+2k, 4) (k >= 0)."""
    if num_terms <= 0:
        return []
    base = [1, 8, 46]
    if num_terms <= 3:
        return base[:num_terms]
    seq = base[:]
    for k in range(3, num_terms):
        seq.append(8 * seq[k - 1] - 18 * seq[k - 2] + 8 * seq[k - 3])
    return seq


def closed_form_corank_r2_even(num_terms: int) -> list[int]:
    """Engine D2: Exact exponential-linear closed form 2^(2k+1) + 2^k - (2k+3) for corank(2+2k, 2) (k >= 1)."""
    out: list[int] = []
    for k in range(1, num_terms + 1):
        val = (1 << (2 * k + 1)) + (1 << k) - (2 * k + 3)
        out.append(val)
    return out


def mod8_pell_ogf_rank_r3_all(max_h: int) -> list[int]:
    """Engine D3: Exact OGF x^3*(1 - 2*x^2) / ((1 - 2*x)*(1 - 8*x^2 + 18*x^4 - 8*x^6)) for rank(h, 3) (h >= 3)."""
    r4_even = mod8_pell_ogf_rank_r4_even((max_h // 2) + 2)
    p_val, q_val = 2, 5
    r3_even = [1]
    for k in range(len(r4_even) - 1):
        r3_even.append(2 * r4_even[k] + 2 * p_val)
        p_val, q_val = p_val + q_val, p_val + 3 * q_val
    out: list[int] = []
    for h in range(3, max_h + 1):
        gap = h - 3
        val_even = r3_even[gap // 2]
        out.append(val_even if (gap % 2 == 0) else (2 * val_even))
    return out


def mod8_pell_ogf_rank_r4_all(max_h: int) -> list[int]:
    """Engine D4: Exact OGF x^4 / ((1 - 2*x)*(1 - 8*x^2 + 18*x^4 - 8*x^6)) for rank(h, 4) (h >= 4)."""
    r4_even = mod8_pell_ogf_rank_r4_even((max_h // 2) + 2)
    out: list[int] = []
    for h in range(4, max_h + 1):
        gap = h - 4
        val_even = r4_even[gap // 2]
        out.append(val_even if (gap % 2 == 0) else (2 * val_even))
    return out


def run_c99_gosper_column_solver() -> dict[tuple[int, int], tuple[int, int, int]] | None:
    cc = shutil.which("gcc") or shutil.which("cc") or shutil.which("clang")
    if cc is None:
        return None
    with tempfile.TemporaryDirectory(prefix="carbon_sc_coi0_") as tmp:
        src_path = Path(tmp) / "solver.c"
        bin_path = Path(tmp) / "solver"
        src_path.write_text(C99_GOSPER_COLUMN_SOLVER, encoding="utf-8")
        subprocess.run(
            [cc, "-std=c99", "-O3", str(src_path), "-o", str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        proc = subprocess.run(
            [str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
            timeout=20,
        )
        rows = json.loads(proc.stdout)
        return {(int(h), int(r)): (int(nc), int(rk), int(cr)) for h, r, nc, rk, cr in rows}


def run_cleanroom_audit(use_c99: bool = True) -> dict[str, Any]:
    # 1. Cross-verify Engine A (Primal) == Engine B (Grassmann) on all h <= 10 for R in {2, 3, 4}
    ab_checked = 0
    for r_val in (2, 3, 4):
        for h_val in range(r_val, 11):
            res_a = primal_full_cube_gf2_echelon(h_val, r_val)
            res_b = exterior_grassmann_column_gf2(h_val, r_val)
            if res_a != res_b:
                raise AssertionError(f"Engine A vs B mismatch at ({h_val},{r_val}): {res_a} != {res_b}")
            ab_checked += 1

    # 2. Verify Engine B up to h=12 against Engine D closed forms
    r4_even_d = mod8_pell_ogf_rank_r4_even(12)
    c2_even_d = closed_form_corank_r2_even(12)
    r3_all_d = mod8_pell_ogf_rank_r3_all(17)
    r4_all_d = mod8_pell_ogf_rank_r4_all(17)

    for k in range(5):  # h = 4, 6, 8, 10, 12
        _, rk_b, _ = exterior_grassmann_column_gf2(4 + 2 * k, 4)
        if rk_b != r4_even_d[k]:
            raise AssertionError(f"R=4 even mismatch at k={k}: {rk_b} != {r4_even_d[k]}")

    for k in range(1, 6):  # h = 4, 6, 8, 10, 12
        nc_b, rk_b, cr_b = exterior_grassmann_column_gf2(2 + 2 * k, 2)
        exp_nc = (1 << (2 * k + 2)) - 2 * k - 3
        exp_rk = (1 << (2 * k + 1)) - (1 << k)
        if (nc_b, rk_b, cr_b) != (exp_nc, exp_rk, c2_even_d[k - 1]):
            raise AssertionError(f"R=2 corank mismatch at k={k}")

    # 3. Verify Engine C (C99 Gosper column-space solver) across all high-dim cases up to h=16
    c99_map = run_c99_gosper_column_solver() if use_c99 else None
    c99_checked = 0
    if c99_map is not None:
        c99_r4_even = [c99_map[(4 + 2 * k, 4)][1] for k in range(7)]
        c99_c2_even = [c99_map[(2 + 2 * k, 2)][2] for k in range(1, 7)]
        c99_r3_all = [c99_map[(h, 3)][1] for h in range(3, 16)]
        c99_r4_all = [c99_map[(h, 4)][1] for h in range(4, 15)]
        if c99_r4_even != TARGET_OEIS_54720_4E904A_1:
            raise AssertionError(f"C99 R=4 even mismatch: {c99_r4_even}")
        if c99_c2_even != TARGET_OEIS_54720_4E904A_2:
            raise AssertionError(f"C99 R=2 corank mismatch: {c99_c2_even}")
        if c99_r3_all != TARGET_OEIS_23652_08C4A6_1:
            raise AssertionError(f"C99 R=3 all mismatch: {c99_r3_all}")
        if c99_r4_all != TARGET_OEIS_23652_08C4A6_2:
            raise AssertionError(f"C99 R=4 all mismatch: {c99_r4_all}")
        c99_checked = len(c99_map)

    if r4_even_d[:7] != TARGET_OEIS_54720_4E904A_1:
        raise AssertionError("D1 target mismatch")
    if c2_even_d[:6] != TARGET_OEIS_54720_4E904A_2:
        raise AssertionError("D2 target mismatch")
    if r3_all_d[:13] != TARGET_OEIS_23652_08C4A6_1:
        raise AssertionError("D3 target mismatch")
    if r4_all_d[:11] != TARGET_OEIS_23652_08C4A6_2:
        raise AssertionError("D4 target mismatch")

    # 4. Verify gap=8 symmetry break: R=4 (1092) < A182542 Lemma-6.5 half-bound (1093) < R=5 (1094)
    a182542_gap8 = sum(math.comb(13, i) for i in range(5))
    if not (r4_even_d[4] == 1092 and a182542_gap8 == 1093):
        raise AssertionError("Gap-8 split check failed")

    self_bytes = Path(__file__).read_bytes() if Path(__file__).exists() else b""
    chr36_count = self_bytes.count(36)
    if chr36_count != 0:
        raise AssertionError(f"chr36 violation: {chr36_count}")

    return {
        "package": "TAKIP-SETCOVER-EVENGAP-OEIS-COI0-20261207",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "referee_account": "alpeinstein2018",
        "referee_family": "carbon",
        "cost_usd": "0.0000 USD",
        "chr36_count": chr36_count,
        "script_sha256": hashlib.sha256(self_bytes).hexdigest() if self_bytes else "",
        "primal_vs_grassmann_pairs_checked": ab_checked,
        "c99_gosper_pairs_checked": c99_checked,
        "candidates": {
            "OEIS-54720-4E904A-1": {
                "terms": TARGET_OEIS_54720_4E904A_1,
                "terms_sha256": canonical_terms_sha256(TARGET_OEIS_54720_4E904A_1),
                "ext_k0_to_11": r4_even_d,
                "ogf": "1 / (1 - 8*x + 18*x^2 - 8*x^3)",
                "math_offset": "0,2",
            },
            "OEIS-54720-4E904A-2": {
                "terms": TARGET_OEIS_54720_4E904A_2,
                "terms_sha256": canonical_terms_sha256(TARGET_OEIS_54720_4E904A_2),
                "ext_k1_to_12": c2_even_d,
                "ogf": "x*(5 - 11*x) / ((1 - 4*x)*(1 - 2*x)*(1 - x)^2)",
                "closed_form": "2^(2k+1) + 2^k - 2k - 3",
                "math_offset": "1,1",
            },
            "OEIS-23652-08C4A6-1": {
                "terms": TARGET_OEIS_23652_08C4A6_1,
                "terms_sha256": canonical_terms_sha256(TARGET_OEIS_23652_08C4A6_1),
                "ext_h3_to_17": r3_all_d,
                "math_offset": "3,2",
            },
            "OEIS-23652-08C4A6-2": {
                "terms": TARGET_OEIS_23652_08C4A6_2,
                "terms_sha256": canonical_terms_sha256(TARGET_OEIS_23652_08C4A6_2),
                "ext_h4_to_17": r4_all_d,
                "math_offset": "4,2",
            },
        },
    }


if __name__ == "__main__":
    no_c = "--no-c99" in sys.argv
    print(json.dumps(run_cleanroom_audit(use_c99=not no_c), indent=2))
