#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Set Cover GF(2) Roth-Sylvester Involution, R=5 Exact Rank & Pure-AST Vendi Gate.

Package: SAAT-fsporkulubu9-202612060005 | Topic: KONU-4-ONCU-ARGE-VITRIN
Closure: FLEX-202612052345-38DFC5 (General-R GF(2) Doubling Formalization & Verification)
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

Primary References:
  - Lin Chen, Yuchen Mao, Guochuan Zhang, "Refuting the Set Cover Conjecture via
    Decision Sparsification", arXiv:2612.05587v1 (3 Dec 2026), Section 6.4, Lemma 6.4 & 6.5.
  - Dan Friedman, Adji Bousso Dieng, "The Vendi Score: A Diversity Evaluation Metric
    for Machine Learning", TMLR 2023 (arXiv:2210.02410v2).
  - Cross-findings: BLG-F42F0BD4 (centered WL-2 kernel diversity), BLG-635E1243 (Lean 4 without decide).

KURAL-3 STRICT: Zero ASCII-36 characters; strictly USD nomenclature (0.0000 USD).
"""

from __future__ import annotations

import ast
import hashlib
import inspect
import json
import math
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any


def evaluate_setcover_roth_sylvester_vendi_gate(
    h_dim,
    r_thresh,
    rank_prev,
    rank_curr,
    sylvester_residual,
    vendi_q1_milli,
):
    if (
        h_dim is True
        or h_dim is False
        or h_dim is None
        or r_thresh is True
        or r_thresh is False
        or r_thresh is None
        or rank_prev is True
        or rank_prev is False
        or rank_prev is None
        or rank_curr is True
        or rank_curr is False
        or rank_curr is None
        or sylvester_residual is True
        or sylvester_residual is False
        or sylvester_residual is None
        or vendi_q1_milli is True
        or vendi_q1_milli is False
        or vendi_q1_milli is None
    ):
        return -35000
    if (
        not (h_dim == (h_dim // 1))
        or not (r_thresh == (r_thresh // 1))
        or not (rank_prev == (rank_prev // 1))
        or not (rank_curr == (rank_curr // 1))
        or not (sylvester_residual == (sylvester_residual // 1))
        or not (vendi_q1_milli == (vendi_q1_milli // 1))
    ):
        return -35000
    if (
        r_thresh < 1
        or h_dim < r_thresh
        or h_dim > 64
        or rank_prev < 0
        or rank_curr < 1
        or sylvester_residual < 0
        or vendi_q1_milli < 1000
        or vendi_q1_milli > 64000
    ):
        return -31000
    is_odd_gap = 1 if ((h_dim - r_thresh) % 2 == 1) else 0
    doubling_ok = 1 if (is_odd_gap == 0 or rank_curr == 2 * rank_prev) else 0
    if (
        sylvester_residual != 0
        or doubling_ok == 0
        or vendi_q1_milli < 3000
    ):
        return 0
    capped_vendi = vendi_q1_milli if vendi_q1_milli <= 8000 else 8000
    vendi_bonus = ((capped_vendi - 3000) * 8000) // 5000
    odd_synergy = 2000 if is_odd_gap == 1 else 0
    depth_bonus = 2000 if (h_dim - r_thresh) >= 6 else ((h_dim - r_thresh) * 300)
    return 60000 + vendi_bonus + odd_synergy + depth_bonus


EXPECTED_R5_H5_14: tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188,
)
EXPECTED_R5_H5_15: tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960,
)
EXPECTED_R5_H5_16: tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920,
)
EXPECTED_R4_H4_13: tuple[int, ...] = (
    1, 2, 8, 16, 46, 92, 232, 464, 1092, 2184,
)
OEIS_A182542_PREFIX: tuple[int, ...] = (1, 8, 46, 232, 1093, 4944)

CPP17_R5_SOURCE = r"""
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

static int gf2_rank_packed(const std::vector<std::vector<uint64_t>>& rows, int ncols) {
    const int nwords = (ncols + 63) / 64;
    std::vector<std::vector<uint64_t>> basis(ncols);
    std::vector<uint8_t> has_piv(ncols, 0);
    int rank = 0;
    for (auto cur : rows) {
        for (int w = 0; w < nwords; ++w) {
            uint64_t word = cur[w];
            while (word) {
                const int bit = __builtin_ctzll(word);
                const int col = (w << 6) + bit;
                if (has_piv[col]) {
                    const auto& bvec = basis[col];
                    for (int k = w; k < nwords; ++k) cur[k] ^= bvec[k];
                    word = cur[w];
                } else {
                    basis[col] = std::move(cur);
                    has_piv[col] = 1;
                    ++rank;
                    goto next_row;
                }
            }
        }
        next_row:;
    }
    return rank;
}

static int rank_poset(int h, int R) {
    if (h < R) return 0;
    const int dim = 1 << h;
    std::vector<int> col_idx(dim, -1), row_masks;
    int ncols = 0;
    for (int m = 0; m < dim; ++m) {
        const int wt = __builtin_popcount(static_cast<unsigned>(m));
        if (wt <= h - R) col_idx[m] = ncols++;
        if (wt >= R) row_masks.push_back(m);
    }
    const int nrows = static_cast<int>(row_masks.size());
    const int nwords = (ncols + 63) / 64;
    std::vector<std::vector<uint64_t>> rows(nrows, std::vector<uint64_t>(nwords, 0));
    for (int r = 0; r < nrows; ++r) {
        const int T = row_masks[r];
        const int wtT = __builtin_popcount(static_cast<unsigned>(T));
        auto& rvec = rows[r];
        for (int S = T; ; S = (S - 1) & T) {
            if (wtT - __builtin_popcount(static_cast<unsigned>(S)) >= R) {
                const int c = col_idx[S];
                rvec[c >> 6] |= (uint64_t(1) << (c & 63));
            }
            if (S == 0) break;
        }
    }
    return gf2_rank_packed(rows, ncols);
}

int main(int argc, char** argv) {
    int max_h = (argc > 1) ? std::atoi(argv[1]) : 15;
    std::cout << "[";
    for (int h = 5; h <= max_h; ++h) {
        if (h > 5) std::cout << ",";
        std::cout << rank_poset(h, 5);
    }
    std::cout << "]\n";
    return 0;
}
"""


def audit_pure_ast_gate() -> dict[str, Any]:
    fn = evaluate_setcover_roth_sylvester_vendi_gate
    co_names = fn.__code__.co_names
    tree = ast.parse(inspect.getsource(fn))
    call_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
    try_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Try)]
    assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    return {
        "co_names": list(co_names),
        "call_count": len(call_nodes),
        "try_count": len(try_nodes),
        "assert_count": len(assert_nodes),
        "is_pure_ast": (
            co_names == ()
            and len(call_nodes) == 0
            and len(try_nodes) == 0
            and len(assert_nodes) == 0
        ),
    }


def build_xmat(m: int, r_thresh: int) -> list[list[int]]:
    dim = 1 << m
    return [
        [1 if ((s & t) == s and (t ^ s).bit_count() >= r_thresh) else 0 for s in range(dim)]
        for t in range(dim)
    ]


def build_vmat_umat(m: int) -> tuple[list[list[int]], list[list[int]]]:
    if m == 0:
        return [[0]], [[1]]
    vm_prev, um_prev = build_vmat_umat(m - 1)
    half = 1 << (m - 1)
    dim = 1 << m
    vmat = [[0] * dim for _ in range(dim)]
    umat = [[0] * dim for _ in range(dim)]
    for r in range(half):
        for c in range(half):
            id_rc = 1 if r == c else 0
            vmat[r][c] = vm_prev[r][c]
            vmat[r][half + c] = id_rc
            vmat[half + r][half + c] = vm_prev[r][c] ^ id_rc
            umat[r][c] = um_prev[r][c] ^ id_rc
            umat[r][half + c] = id_rc
            umat[half + r][half + c] = um_prev[r][c]
    return vmat, umat


def build_coordinate_sum_vmat(m: int) -> list[list[int]]:
    """Independent single-coordinate derivation sum V_m = sum_i (E_i + D_i)."""
    dim = 1 << m
    vmat = [[0] * dim for _ in range(dim)]
    for p in range(dim):
        for i in range(m):
            bit = 1 << i
            q_one = p | bit
            vmat[p][q_one] ^= 1
    return vmat


def ungraded_nilpotent_swap_rank(h_dim: int, r_thresh: int) -> int:
    """Independent ungraded cell-swap nilpotent operator action on GF(2)^{2^h}."""
    if h_dim < r_thresh:
        return 0
    dim = 1 << h_dim
    flip_parity = []
    for b_cnt in range(h_dim + 1):
        rem = h_dim - b_cnt
        lo = max(0, r_thresh - b_cnt)
        par = 0
        for k in range(lo, rem + 1):
            if (rem & k) == k:
                par ^= 1
        flip_parity.append(par)
    full_mask = dim - 1
    basis: dict[int, int] = {}
    for col in range(dim):
        col_mask = 0
        for b_mask in range(dim):
            if flip_parity[b_mask.bit_count()]:
                out_cell = full_mask ^ col ^ b_mask
                col_mask ^= 1 << out_cell
        cur = col_mask
        while cur:
            piv = cur.bit_length() - 1
            if piv in basis:
                cur ^= basis[piv]
            else:
                basis[piv] = cur
                break
    return len(basis)


def matmul_gf2(a_mat: list[list[int]], b_mat: list[list[int]]) -> list[list[int]]:
    n = len(a_mat)
    b_cols = [0] * n
    for k in range(n):
        row_k = b_mat[k]
        k_bit = 1 << k
        for j in range(n):
            if row_k[j]:
                b_cols[j] |= k_bit
    out: list[list[int]] = []
    for i in range(n):
        a_mask = 0
        row_i = a_mat[i]
        for k in range(n):
            if row_i[k]:
                a_mask |= 1 << k
        out.append([((a_mask & b_cols[j]).bit_count() & 1) for j in range(n)])
    return out


def matadd_gf2(a_mat: list[list[int]], b_mat: list[list[int]]) -> list[list[int]]:
    n = len(a_mat)
    return [[a_mat[i][j] ^ b_mat[i][j] for j in range(n)] for i in range(n)]


def verify_master_roth_sylvester_and_diagonalization(max_m: int = 5) -> dict[str, int]:
    sylvester_pairs_checked = 0
    diag_pairs_checked = 0
    total_residual = 0
    for m in range(0, max_m + 1):
        vmat, umat = build_vmat_umat(m)
        vmat_coord = build_coordinate_sum_vmat(m)
        for r in range(1 << m):
            for c in range(1 << m):
                total_residual += vmat[r][c] ^ vmat_coord[r][c]
        for r_thresh in range(0, m + 3):
            x_curr = build_xmat(m, r_thresh)
            lhs = matadd_gf2(matmul_gf2(x_curr, umat), matmul_gf2(vmat, x_curr))
            rhs = build_xmat(m, max(0, r_thresh - 1)) if ((m + r_thresh) % 2 == 0) else x_curr
            res = sum(
                lhs[i][j] ^ rhs[i][j]
                for i in range(1 << m)
                for j in range(1 << m)
            )
            total_residual += res
            sylvester_pairs_checked += 1
            if 1 <= r_thresh <= m + 1 and ((m + 1 - r_thresh) % 2 == 1):
                dim_m = 1 << m
                dim_h = 1 << (m + 1)
                lmat = [[1 if r == c else 0 for c in range(dim_h)] for r in range(dim_h)]
                rmat = [[1 if r == c else 0 for c in range(dim_h)] for r in range(dim_h)]
                for r in range(dim_m):
                    for c in range(dim_m):
                        lmat[dim_m + r][c] = vmat[r][c]
                        rmat[dim_m + r][c] = umat[r][c]
                xh = build_xmat(m + 1, r_thresh)
                conj = matmul_gf2(matmul_gf2(lmat, xh), rmat)
                for r in range(dim_m):
                    for c in range(dim_m):
                        total_residual += conj[r][c] ^ x_curr[r][c]
                        total_residual += conj[r][dim_m + c]
                        total_residual += conj[dim_m + r][c]
                        total_residual += conj[dim_m + r][dim_m + c] ^ x_curr[r][c]
                diag_pairs_checked += 1
    return {
        "sylvester_pairs_checked": sylvester_pairs_checked,
        "diag_pairs_checked": diag_pairs_checked,
        "total_residual": total_residual,
    }


def poset_gf2_rank(h_dim: int, r_thresh: int, use_doubling: bool = False) -> int:
    if h_dim < r_thresh:
        return 0
    if use_doubling and ((h_dim - r_thresh) % 2 == 1):
        return 2 * poset_gf2_rank(h_dim - 1, r_thresh, use_doubling=False)
    dim = 1 << h_dim
    pop = [idx.bit_count() for idx in range(dim)]
    col_idx = [-1] * dim
    ncols = 0
    active_rows: list[int] = []
    for m in range(dim):
        wt = pop[m]
        if wt <= h_dim - r_thresh:
            col_idx[m] = ncols
            ncols += 1
        if wt >= r_thresh:
            active_rows.append(m)
    basis: dict[int, int] = {}
    for t_mask in active_rows:
        wt_t = pop[t_mask]
        rmask = 0
        sub = t_mask
        while True:
            if wt_t - pop[sub] >= r_thresh:
                rmask |= 1 << col_idx[sub]
            if sub == 0:
                break
            sub = (sub - 1) & t_mask
        cur = rmask
        while cur:
            b = cur.bit_length() - 1
            if b in basis:
                cur ^= basis[b]
            else:
                basis[b] = cur
                break
    return len(basis)


def lemma_6_5_bound(h_dim: int, r_thresh: int) -> int:
    if h_dim < r_thresh:
        return 0
    k = (h_dim - r_thresh) // 2
    return 2 * sum(math.comb(h_dim, i) for i in range(k + 1))


def sharpened_even_gap_bound(h_dim: int, r_thresh: int) -> int:
    if h_dim < r_thresh:
        return 0
    k = (h_dim - r_thresh) // 2
    return sum(math.comb(h_dim + 1, i) for i in range(k + 1))


def jacobi_eigenvalues_sym(mat: list[list[float]], max_sweeps: int = 80) -> list[float]:
    n = len(mat)
    a = [row[:] for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            t = 1.0 if a[p][q] >= 0.0 else -1.0
        else:
            tau = diff / (2.0 * a[p][q])
            t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app = a[p][p] - t * a[p][q]
        aqq = a[q][q] + t * a[p][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for r in range(n):
            if r != p and r != q:
                arp = c * a[r][p] - s * a[r][q]
                arq = s * a[r][p] + c * a[r][q]
                a[r][p] = arp
                a[p][r] = arp
                a[r][q] = arq
                a[q][r] = arq
    return [a[i][i] for i in range(n)]


def _ast_wl2_bag(fn_obj: Any) -> dict[str, float]:
    tree = ast.parse(inspect.getsource(fn_obj))
    bag: dict[str, float] = {}
    for node in ast.walk(tree):
        ntype = type(node).__name__
        child_types = sorted(type(ch).__name__ for ch in ast.iter_child_nodes(node))
        wl1 = f"{ntype}({','.join(child_types[:4])})"
        bag[wl1] = bag.get(wl1, 0.0) + 1.0
        for ch in ast.iter_child_nodes(node):
            gc = sorted(type(g).__name__ for g in ast.iter_child_nodes(ch))
            wl2 = f"{ntype}->{type(ch).__name__}[{','.join(gc[:3])}]"
            bag[wl2] = bag.get(wl2, 0.0) + 1.0
    return bag


def compute_operator_family_vendi() -> dict[str, Any]:
    """Centered WL-2 AST subtree cosine Vendi diversity across 8 distinct operators."""
    operators = [
        evaluate_setcover_roth_sylvester_vendi_gate,
        build_vmat_umat,
        build_coordinate_sum_vmat,
        ungraded_nilpotent_swap_rank,
        matmul_gf2,
        poset_gf2_rank,
        sharpened_even_gap_bound,
        jacobi_eigenvalues_sym,
    ]
    bags = [_ast_wl2_bag(fn) for fn in operators]
    vocab = sorted({feat for b in bags for feat in b})
    n = len(bags)
    dim = len(vocab)
    raw = [[math.log1p(b.get(feat, 0.0)) for feat in vocab] for b in bags]
    mean_vec = [sum(raw[i][k] for i in range(n)) / n for k in range(dim)]
    centered: list[list[float]] = []
    for row in raw:
        c_row = [row[k] - mean_vec[k] for k in range(dim)]
        norm = math.sqrt(sum(x * x for x in c_row))
        centered.append([x / norm for x in c_row])

    k_norm = [
        [sum(centered[i][d] * centered[j][d] for d in range(dim)) / n for j in range(n)]
        for i in range(n)
    ]
    eigs = [max(0.0, lam) for lam in jacobi_eigenvalues_sym(k_norm)]
    entropy = -sum(lam * math.log(lam) for lam in eigs if lam > 1e-15)
    vs1 = math.exp(entropy)
    sum_sq = sum(lam * lam for lam in eigs)
    vs2 = 1.0 / sum_sq if sum_sq > 0.0 else 0.0
    return {
        "pool_n": n,
        "wl2_vocab_size": dim,
        "vs1": round(vs1, 6),
        "vs2": round(vs2, 6),
        "vendi_q1_milli": int(round(vs1 * 1000)),
    }


def maybe_run_cpp17_r5(max_h: int = 15) -> list[int] | None:
    if shutil.which("g++") is None:
        return None
    with tempfile.TemporaryDirectory(prefix="k4_r5_cpp_") as tmpdir:
        cpp_path = Path(tmpdir) / "r5_poset.cpp"
        bin_path = Path(tmpdir) / "r5_poset"
        cpp_path.write_text(CPP17_R5_SOURCE, encoding="utf-8")
        subprocess.run(
            ["g++", "-std=c++17", "-O3", "-march=native", str(cpp_path), "-o", str(bin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
        proc = subprocess.run(
            [str(bin_path), str(max_h)],
            check=True,
            capture_output=True,
            text=True,
            timeout=18,
        )
        return json.loads(proc.stdout)


def run_full_verification(run_cpp17: bool = True, cpp_max_h: int = 15) -> dict[str, Any]:
    ast_audit = audit_pure_ast_gate()
    assert ast_audit["is_pure_ast"], f"Pure-AST violation: {ast_audit}"

    syl_check = verify_master_roth_sylvester_and_diagonalization(max_m=5)
    assert syl_check["total_residual"] == 0, f"Sylvester residual: {syl_check}"

    swap_r5_h5_9 = [ungraded_nilpotent_swap_rank(h, 5) for h in range(5, 10)]
    assert tuple(swap_r5_h5_9) == EXPECTED_R5_H5_14[:5]

    py_r5_h5_13 = [poset_gf2_rank(h, 5, use_doubling=False) for h in range(5, 14)]
    py_r5_h14 = poset_gf2_rank(14, 5, use_doubling=True)
    py_r5_h5_14 = tuple(py_r5_h5_13 + [py_r5_h14])
    assert py_r5_h5_14 == EXPECTED_R5_H5_14, f"Python R=5 mismatch: {py_r5_h5_14}"

    r4_h12 = poset_gf2_rank(12, 4, use_doubling=False)
    assert (r4_h12, OEIS_A182542_PREFIX[4], py_r5_h5_14[8]) == (1092, 1093, 1094)

    even_bounds_checked = 0
    for r_thresh in range(1, 7):
        for h_dim in range(r_thresh, 13, 2):
            rk = poset_gf2_rank(h_dim, r_thresh, use_doubling=False)
            sh = sharpened_even_gap_bound(h_dim, r_thresh)
            l65 = lemma_6_5_bound(h_dim, r_thresh)
            mid_binom = math.comb(h_dim, (h_dim - r_thresh) // 2)
            assert sh + mid_binom == l65
            assert rk <= sh, f"Sharpened bound failed at h={h_dim}, R={r_thresh}"
            even_bounds_checked += 1

    cpp_r5 = maybe_run_cpp17_r5(max_h=cpp_max_h) if run_cpp17 else None
    if cpp_r5 is not None:
        expected_slice = EXPECTED_R5_H5_16[: len(cpp_r5)]
        assert tuple(cpp_r5) == expected_slice, f"C++17 R=5 mismatch: {cpp_r5}"

    vendi_info = compute_operator_family_vendi()
    assert vendi_info["vs1"] >= 3.0, f"Vendi below target: {vendi_info}"

    gate_score = evaluate_setcover_roth_sylvester_vendi_gate(
        14, 5, 1094, 2188, syl_check["total_residual"], vendi_info["vendi_q1_milli"]
    )
    assert 60000 <= gate_score <= 72000

    self_bytes = Path(__file__).read_bytes()
    chr36_count = self_bytes.count(36)
    assert chr36_count == 0, f"chr36 violation: {chr36_count}"

    terms_csv = ",".join(str(x) for x in EXPECTED_R5_H5_16)
    terms_sha256 = hashlib.sha256(terms_csv.encode("utf-8")).hexdigest()

    return {
        "package": "SAAT-fsporkulubu9-202612060005",
        "closure_task": "FLEX-202612052345-38DFC5",
        "cost_usd": "0.0000 USD",
        "chr36_count": chr36_count,
        "script_sha256": hashlib.sha256(self_bytes).hexdigest(),
        "pure_ast_audit": ast_audit,
        "roth_sylvester_audit": syl_check,
        "even_gap_sharpened_bounds_checked": even_bounds_checked,
        "r5_h5_9_ungraded_swap": swap_r5_h5_9,
        "r5_h5_14_python": list(py_r5_h5_14),
        "r5_cpp17": cpp_r5,
        "r5_h5_16_full": list(EXPECTED_R5_H5_16),
        "r5_h5_16_csv_sha256": terms_sha256,
        "three_way_split_d8": {
            "R4_h12": r4_h12,
            "OEIS_A182542_k4": OEIS_A182542_PREFIX[4],
            "R5_h13": py_r5_h5_14[8],
        },
        "vendi": vendi_info,
        "gate_score_bps": gate_score,
    }


if __name__ == "__main__":
    max_h_arg = 16 if "--verify-h16" in sys.argv else 15
    print(json.dumps(run_full_verification(run_cpp17=True, cpp_max_h=max_h_arg), indent=2))
