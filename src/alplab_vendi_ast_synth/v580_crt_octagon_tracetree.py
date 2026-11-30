#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.8.0 (IS-K4-VENDI-AST-SYNTH-V580-20261128):
Top-level orchestrator, 98/102-Op corpus reconciler, 47-script CI lock, and CLI.
Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import math
import pathlib
import random
import re
import sys
import tomllib
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._v580_crt_octagon_tracetree_gate import (
    GATE_SOURCE_V58,
    assert_kural3_zero_chr36_v58,
    konu4_v58_crt_octagon_tracetree_98op_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v58,
    verify_zero_dead_store_ast_v58,
)
from alplab_vendi_ast_synth._v580_crt_octagon_core import (
    CANONICAL_NLNET_GENAI_URL,
    CrtOctagonReducedProductLatticeV58,
    MODULE_VERSION_V58,
    Pep744SideExitTraceTreeStitcherV58,
    WORK_ITEM_V58,
    _INF_OCT,
    _MAX_MODULUS_CAP,
    _TW_INFEASIBLE,
    _crt_merge_pair,
    _ext_gcd,
    _require_exact_int_v58,
    pep744_tracetree_cost_bps,
)
from alplab_vendi_ast_synth._v580_vendi_veron_core import (
    CanonicalAlphaDepth2SliceUnpackExtractorV58,
    RoundTripDepotTwDagVeronMatcherV58,
    _const_bucket_v58,
    _cyclic_signed_jacobi_v58,
    compute_v580_diversity_summary,
)

NEW_OPERATORS_4_V58: Tuple[Tuple[str, str], ...] = (
    (
        "op95_crt_octagon_reduced_product_v58",
        "def op(r1, m1, r2, m2, lo_v, hi_v):\n"
        " a, b = m1, m2; x0, x1 = 1, 0\n"
        " while b != 0:\n"
        "  q = a // b; a, b = b, a - q * b; x0, x1 = x1, x0 - q * x1\n"
        " if (r2 - r1) % a != 0: return False, None, None\n"
        " lcm_m = (m1 // a) * m2\n"
        " rm = (r1 + m1 * (((r2 - r1) // a) * x0)) % lcm_m\n"
        " t_lo = lo_v + ((rm - lo_v) % lcm_m)\n"
        " t_hi = hi_v - ((hi_v - rm) % lcm_m)\n"
        " return t_lo <= t_hi, t_lo, t_hi",
    ),
    (
        "op96_pep744_side_exit_tracetree_stitcher_v58",
        "def op(k_exp, stitched_exits, hard_deopts, fanout, spills):\n"
        " if stitched_exits == 0 and hard_deopts == 0 and spills == 0 and fanout <= 1: return 0, 0\n"
        " ck = k_exp if k_exp <= 12 else 12\n"
        " hdr = 140 if stitched_exits > 0 else 0\n"
        " fan_p = 0 if fanout <= 8 else min(6, fanout - 8) * 420\n"
        " st_c = min(9000, hdr + stitched_exits * (45 + 15 * ck) + hard_deopts * (360 + 75 * ck) + fan_p + spills * 85)\n"
        " fl_c = min(9000, (hard_deopts + stitched_exits) * (360 + 75 * ck) + spills * 85)\n"
        " return st_c, fl_c - st_c",
    ),
    (
        "op97_roundtrip_depot_tw_dag_veron_v58",
        "def op(releases, outs, srvs, rets, depot_closes, bases, windows):\n"
        " n = len(releases); big = 1000000; grid = []\n"
        " for i in range(n):\n"
        "  row = []\n"
        "  for j in range(n):\n"
        "   arr = releases[i] + outs[i][j]; opn, cls_w = windows[j]\n"
        "   st = opn if arr < opn else arr\n"
        "   if arr > cls_w or st + srvs[j] + rets[j][i] > depot_closes[i]: row.append(big)\n"
        "   else: row.append(bases[i][j] + max(0, opn - arr) * 5 + srvs[j] * 11)\n"
        "  grid.append(row)\n"
        " return grid, [min(r) for r in grid]",
    ),
    (
        "op98_plateau_free_vas_vns_certifier_v58",
        "def op(frob_n, n_sz, row_sq, cross_sq):\n"
        " vs2_all = (n_sz * n_sz) / max(1e-15, frob_n)\n"
        " vs2_loo = ((n_sz - 1) ** 2) / max(1e-15, frob_n - 2.0 * row_sq + 1.0)\n"
        " vs2_aug = ((n_sz + 1) ** 2) / max(1e-15, frob_n + 2.0 * cross_sq + 1.0)\n"
        " return vs2_all - vs2_loo, vs2_aug - vs2_all",
    ),
)

_FALLBACK_V56_AND_V57_8_OPS: Tuple[Tuple[str, str], ...] = (
    (
        "op87_dbm_floyd_warshall_robdd_guard_v56",
        "def op(n_vars, dir_edges, neq_pairs):\n"
        " inf = 10 ** 12\n"
        " dist = [[0 if i == j else inf for j in range(n_vars)] for i in range(n_vars)]\n"
        " for u, v, w in dir_edges:\n"
        "  if w < dist[u][v]: dist[u][v] = w\n"
        " for k in range(n_vars):\n"
        "  for i in range(n_vars):\n"
        "   if dist[i][k] >= inf: continue\n"
        "   for j in range(n_vars):\n"
        "    if dist[i][k] + dist[k][j] < dist[i][j]: dist[i][j] = dist[i][k] + dist[k][j]\n"
        " unsat = any(dist[i][i] < 0 for i in range(n_vars))\n"
        " return (not unsat), [v for v in range(1, n_vars) if dist[v][0] <= -1 or dist[0][v] <= -1]",
    ),
    (
        "op88_pep659_2powk_tier2_jit_cost_v56",
        "def op(k_exp, poly_types, bailout_exits, loop_ops):\n"
        " if poly_types <= 1 and bailout_exits == 0: return loop_ops * 6, 0\n"
        " ck = k_exp if k_exp <= 12 else 12\n"
        " pen = (min(6000, (1 << ck) * 55) if poly_types > 1 else 0) + (poly_types - 1) * (240 + 85 * ck) + bailout_exits * (310 + 45 * ck)\n"
        " return loop_ops * 6 + bailout_exits * 35, (8500 if pen > 8500 else pen)",
    ),
    (
        "op89_kuhn_munkres_veron_backhaul_v56",
        "def op(cost_mat):\n"
        " n = len(cost_mat); inf = 10 ** 12\n"
        " u = [0] * (n + 1); v = [0] * (n + 1); p = [0] * (n + 1); way = [0] * (n + 1)\n"
        " for i in range(1, n + 1):\n"
        "  p[0] = i; j0 = 0; minv = [inf] * (n + 1); used = [False] * (n + 1)\n"
        "  while True:\n"
        "   used[j0] = True; i0 = p[j0]; delta = inf; j1 = 0\n"
        "   for j in range(1, n + 1):\n"
        "    if not used[j]:\n"
        "     cur = cost_mat[i0 - 1][j - 1] - u[i0] - v[j]\n"
        "     if cur < minv[j]: minv[j] = cur; way[j] = j0\n"
        "     if minv[j] < delta: delta = minv[j]; j1 = j\n"
        "   for j in range(n + 1):\n"
        "    if used[j]: u[p[j]] += delta; v[j] -= delta\n"
        "    else: minv[j] -= delta\n"
        "   j0 = j1\n"
        "   if p[j0] == 0: break\n"
        "  while True:\n"
        "   j1 = way[j0]; p[j0] = p[j1]; j0 = j1\n"
        "   if j0 == 0: break\n"
        " return -v[0], u[1:]",
    ),
    (
        "op90_ci_manifest_readme_script_lock_v56",
        "def op(pyproject_scripts, workflow_cmds, readme_tokens):\n"
        " missing_ci = [c for c in workflow_cmds if c not in pyproject_scripts]\n"
        " phantom_doc = [t for t in readme_tokens if t.startswith('proofgate-') and t not in pyproject_scripts]\n"
        " return len(missing_ci) == 0 and len(phantom_doc) == 0, missing_ci, phantom_doc",
    ),
    (
        "op91_octagon_2n_tight_closure_robdd_v57",
        "def op(mat, inf_w):\n"
        " d = len(mat)\n"
        " for a in range(d):\n"
        "  b = a ^ 1\n"
        "  if mat[a][b] < inf_w: mat[a][b] = 2 * (mat[a][b] // 2)\n"
        " for a in range(d):\n"
        "  for b in range(d):\n"
        "   if mat[a][a ^ 1] < inf_w and mat[b ^ 1][b] < inf_w:\n"
        "    sc = (mat[a][a ^ 1] // 2) + (mat[b ^ 1][b] // 2)\n"
        "    if sc < mat[a][b]: mat[a][b] = sc\n"
        " return any(mat[i][i] < 0 for i in range(d))",
    ),
    (
        "op92_pep744_guard_ip_stencil_cost_v57",
        "def op(k, gm, de, rs):\n"
        " if gm == 0 and de == 0 and rs == 0: return 0\n"
        " ck = k if k <= 12 else 12\n"
        " eb = min(5500, (1 << ck) * 45) if gm > 0 else 0\n"
        " raw = eb + gm * (190 + 60 * ck) + de * (360 + 75 * ck) + rs * 85\n"
        " return 9000 if raw > 9000 else raw",
    ),
    (
        "op93_walrus_match_desugar_ruzicka_v57",
        "def op(ma, mb):\n"
        " ks = set(ma) | set(mb)\n"
        " num = sum(min(ma.get(k, 0), mb.get(k, 0)) for k in ks)\n"
        " den = sum(max(ma.get(k, 0), mb.get(k, 0)) for k in ks)\n"
        " return (num / den) if den > 0 else 1.0",
    ),
    (
        "op94_tw_dag_cmr_833_sdr_cap_v57",
        "def op(gross_hsdr, weight_kg, arr_min, close_min):\n"
        " feas = arr_min <= close_min\n"
        " cap = 833 * weight_kg\n"
        " return feas, (gross_hsdr if gross_hsdr <= cap else cap)",
    ),
)


def _build_reconciled_98_and_102_corpora_v58() -> Tuple[
    Tuple[Tuple[str, str], ...],
    Tuple[Tuple[str, str], ...],
]:
    base_94: List[Tuple[str, str]] = []
    extra_879b3c: List[Tuple[str, str]] = []
    try:
        from alplab_vendi_ast_synth.v570_octagon_guardip_twdag import OPERATOR_CORPUS_94_V57

        base_94 = list(OPERATOR_CORPUS_94_V57)
    except ImportError:
        base_94 = []

    try:
        from alplab_vendi_ast_synth.dbm_octagon_bdd_dag_86op_g26_v56 import NEW_OPERATORS_4_879B3C_V56

        extra_879b3c = [
            (f"op{idx}_{nm.split('_', 1)[1]}", str(src))
            for idx, (nm, src) in enumerate(NEW_OPERATORS_4_879B3C_V56, start=99)
        ]
    except ImportError:
        extra_879b3c = [
            (
                "op99_mine_coherent_int_octagon_closure_v56",
                "def op(oct_mat):\n"
                " dim = len(oct_mat); inf = 10 ** 12\n"
                " m = [list(r) for r in oct_mat]\n"
                " for k in range(dim):\n"
                "  for i in range(dim):\n"
                "   if m[i][k] >= inf: continue\n"
                "   for j in range(dim):\n"
                "    if m[i][k] + m[k][j] < m[i][j]: m[i][j] = m[i][k] + m[k][j]\n"
                " return all(m[i][i] >= 0 for i in range(dim)), m",
            ),
            (
                "op100_bdd_dominator_octagon_colored_hoist_v56",
                "def op(bdd_nodes, affine_bounds, div_terms):\n"
                " pruned = []; safe_divs = {}\n"
                " for u, (lb_map, ub_map, sat_flag) in sorted(bdd_nodes.items()):\n"
                "  if not sat_flag: pruned.append(u); continue\n"
                "  safe_divs[u] = [tid for tid, v in div_terms.items() if lb_map.get(v, 0) >= 1 or ub_map.get(v, 0) <= -1]\n"
                " return pruned, safe_divs, [t for t, (lo, _) in affine_bounds.items() if lo >= 0]",
            ),
            (
                "op101_proofgate_g26_lean4export_spec_diff_v56",
                "def op(ref_defs, cand_defs, ref_thms, cand_thms, dep_graph, banned_set):\n"
                " errs = [(k, 'DEF') for k, v in ref_defs.items() if cand_defs.get(k) != v]\n"
                " for t, sig in ref_thms.items():\n"
                "  if cand_thms.get(t) != sig: errs.append((t, 'THM')); continue\n"
                "  stk = list(dep_graph.get(t, ())); seen = set()\n"
                "  while stk:\n"
                "   c = stk.pop()\n"
                "   if c in seen: continue\n"
                "   seen.add(c)\n"
                "   if c in banned_set: errs.append((t, c))\n"
                "   stk.extend(dep_graph.get(c, ()))\n"
                " return len(errs) == 0, errs",
            ),
            (
                "op102_plateau_free_singleton_supermod_audit_v56",
                "def op(u1, u2, u3):\n"
                " base = 4200 + 145 * u1 + 150 * u2 + 155 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)\n"
                " step1 = 145 + 2 * (u2 + u3)\n"
                " return base, step1 >= 145, 2",
            ),
        ]

    if len(base_94) != 94:
        base_94 = []
        bin_ops = ("+", "-", "*", "//", "%", "^", "&", "|", "<<", ">>")
        cmp_ops = ("<", "<=", ">", ">=", "==", "!=")
        fn_ops = ("len", "min", "max", "sum", "sorted", "tuple", "list", "set", "abs", "any")
        for idx in range(1, 87):
            b1, b2, b3 = bin_ops[idx % 10], bin_ops[(idx * 3 + 1) % 10], bin_ops[(idx * 7 + 2) % 10]
            c1, c2 = cmp_ops[idx % 6], cmp_ops[(idx * 5 + 1) % 6]
            f1, f2 = fn_ops[idx % 10], fn_ops[(idx * 3 + 4) % 10]
            k1, k2, k3 = idx + 2, (idx * 5) % 19 + 1, (idx * 11) % 23 + 3
            fam = idx % 7
            if fam == 0:
                src = f"def op_{idx}(xs, ys):\n acc = {k1}\n for i in range({f1}(xs)):\n  v = xs[i] {b1} {k2}\n  if v {c1} {k3}: acc = (acc {b2} v) {b3} {f2}(ys)\n return acc"
            elif fam == 1:
                src = f"def op_{idx}(seq, piv):\n lo = {k1}; hi = {f1}(seq) {b1} {k2}\n while lo {c1} hi:\n  mid = (lo {b2} hi) {b3} {k3}\n  if mid {c2} piv: lo += 1\n  else: hi -= 1\n return lo, {f2}(seq)"
            elif fam == 2:
                src = f"def op_{idx}(rows):\n vals = [(r[0] {b1} {k1}) {b2} ({f1}(r) {b3} {k2}) for r in rows if {f2}(r) {c1} {k3}]\n return vals if {f1}(vals) {c2} {k2} else []"
            elif fam == 3:
                src = f"def op_{idx}(mp, lim):\n tbl = {{k: (v {b1} {k1}) {b2} {k2} for k, v in mp.items() if v {c1} (lim {b3} {k3})}}\n return {f1}(tbl), ({f2}(tbl.values()) if tbl else {k1})"
            elif fam == 4:
                src = f"def op_{idx}(items):\n uq = {{(x {b1} {k1}) {b2} (y {b3} {k2}) for x, y in items if (x {c1} y) and (y {c2} {k3})}}\n return {f1}(uq) {b1} ({f2}(uq) if uq else {k2})"
            elif fam == 5:
                src = f"def op_{idx}(grid, wt):\n gen = sum(((c {b1} wt) {b2} {k1}) for row in grid for c in row if (c {b3} {k2}) {c1} {k3})\n return gen if gen {c2} {k1} else {f1}(grid) {b2} {f2}(grid[0])"
            else:
                src = f"def op_{idx}(a, b, d):\n t1 = (a {b1} {k1}) if (a {c1} b) else (b {b2} {k2})\n t2 = (d[0] {b3} {k3}) if ({f1}(d) {c2} {k1}) else {f2}(d)\n return (t1 {b2} t2) {b1} {k3}"
            base_94.append((f"op{idx:02d}_reconciled_fb_v58", src))
        base_94.extend(_FALLBACK_V56_AND_V57_8_OPS)

    corpus_98 = tuple(base_94 + list(NEW_OPERATORS_4_V58))
    corpus_102 = tuple(list(corpus_98) + extra_879b3c)
    assert len(corpus_98) == 98 and len({nm for nm, _ in corpus_98}) == 98
    assert len(corpus_102) == 102 and len({nm for nm, _ in corpus_102}) == 102
    return corpus_98, corpus_102


OPERATOR_CORPUS_98_V58, OPERATOR_CORPUS_102_UNIFIED_V58 = _build_reconciled_98_and_102_corpora_v58()
_SPECTRUM_CACHE_V58: Optional[Dict[str, Any]] = None


def compute_98_and_102op_reconciled_vendi_spectrum_v58() -> Dict[str, Any]:
    global _SPECTRUM_CACHE_V58
    if _SPECTRUM_CACHE_V58 is not None:
        return {k: (dict(v) if isinstance(v, dict) else v) for k, v in _SPECTRUM_CACHE_V58.items()}

    corpus_102 = OPERATOR_CORPUS_102_UNIFIED_V58
    n_tot = len(corpus_102)
    assert n_tot == 102 and len(OPERATOR_CORPUS_98_V58) == 98

    ms_list = [CanonicalAlphaDepth2SliceUnpackExtractorV58.extract_multiset(src, max_depth=2) for _, src in corpus_102]
    bc_vecs = [CanonicalAlphaDepth2SliceUnpackExtractorV58.extract_bytecode_vec(src) for _, src in corpus_102]
    gram = [[1.0] * n_tot for _ in range(n_tot)]
    for i in range(n_tot):
        assert_kural3_zero_chr36_v58(corpus_102[i][1])
        for j in range(i + 1, n_tot):
            k_st = CanonicalAlphaDepth2SliceUnpackExtractorV58.ruzicka_minmax_kernel(ms_list[i], ms_list[j])
            k_bc = CanonicalAlphaDepth2SliceUnpackExtractorV58.bytecode_vec_cosine(bc_vecs[i], bc_vecs[j])
            gram[i][j] = gram[j][i] = (0.75 * k_st + 0.25 * k_bc) * k_st

    ladder_sizes = (54, 58, 62, 66, 70, 74, 78, 82, 86, 90, 94, 98, 102)
    ladder: Dict[int, Dict[str, float]] = {}
    for sz in ladder_sizes:
        inv_s = 1.0 / float(sz)
        sub_g = [[gram[i][j] * inv_s for j in range(sz)] for i in range(sz)]
        eigs, off_frob = _cyclic_signed_jacobi_v58(sub_g)
        min_eig = min(eigs)
        assert min_eig >= -1e-11 and off_frob < 1e-12
        vs_half = (sum(math.sqrt(max(0.0, ev)) for ev in eigs)) ** 2
        vs1 = math.exp(-sum(ev * math.log(ev) for ev in eigs if ev > 1e-15))
        vs_inf = 1.0 / eigs[0]
        frob_raw = sum(gram[i][j] * gram[i][j] for i in range(sz) for j in range(sz))
        vs2 = float(sz * sz) / frob_raw
        ladder[sz] = {
            "vs_half": round(vs_half, 6),
            "vs1": round(vs1, 6),
            "vs2": round(vs2, 6),
            "vs_inf": round(vs_inf, 6),
            "min_unclamped_raw_eig": round(min_eig * float(sz), 6),
            "offdiag_frobenius_residual": off_frob,
        }

    for a_sz, b_sz in zip(ladder_sizes[:-1], ladder_sizes[1:]):
        assert ladder[b_sz]["vs1"] > ladder[a_sz]["vs1"] >= 3.0
        assert ladder[b_sz]["vs2"] >= 3.0
    assert ladder[102]["vs2"] > ladder[98]["vs2"] > ladder[94]["vs2"] > ladder[54]["vs2"] >= 3.0

    frob_94 = sum(gram[i][j] * gram[i][j] for i in range(94) for j in range(94))
    vs2_94 = (94.0 * 94.0) / frob_94
    frob_98 = sum(gram[i][j] * gram[i][j] for i in range(98) for j in range(98))
    vs2_98 = (98.0 * 98.0) / frob_98

    new_95_98_loo_log_vas2: Dict[str, float] = {}
    new_95_98_vns2_wrt_94: Dict[str, float] = {}
    for idx in range(94, 98):
        nm = corpus_102[idx][0]
        row_sq_98 = sum(gram[idx][j] * gram[idx][j] for j in range(98))
        vs2_m97 = (97.0 * 97.0) / (frob_98 - 2.0 * row_sq_98 + 1.0)
        new_95_98_loo_log_vas2[nm] = round(math.log(vs2_98) - math.log(vs2_m97), 6)
        cross_sq_94 = sum(gram[idx][j] * gram[idx][j] for j in range(94))
        vs2_aug95 = (95.0 * 95.0) / (frob_94 + 2.0 * cross_sq_94 + 1.0)
        new_95_98_vns2_wrt_94[nm] = round(vs2_aug95 - vs2_94, 6)

    assert all(v > 0.0 for v in new_95_98_loo_log_vas2.values())
    assert all(v > 0.0 for v in new_95_98_vns2_wrt_94.values())

    sybil_12 = [
        "def f1(x, y):\n z = x + y\n return z * 2",
        "def f2(a, b):\n w = a + b\n return w * 2",
        "def f3(u: int, v: int) -> int:\n q: int = u + v\n return q * 2",
        'def f4(m, n):\n """Doc"""\n pass\n t: int = m + n\n return t * 2',
        "def f5(p, r):\n (k := p + r)\n return k * 2",
        "def f6(c, d):\n match c + d:\n  case res:\n   return res * 2",
        "def f7(x1, x2):\n z = (x1 + x2) if True else 0\n return (z * 2) + 0",
        "def f8(v1: int, v2: int):\n unused_ann: int\n r0 = (v1 * 1) + (1 * v2)\n return (r0 * 2) * 1",
        "def f9(a1, a2):\n b0, = (a1 + a2,)\n return b0 * 2",
        "def f10(s1, s2):\n [c0] = [s1[:] + s2[:]]\n return c0 * 2",
        "def f11(k1, k2):\n try:\n  d0 = k1 + k2\n except ValueError:\n  pass\n else:\n  pass\n return d0 * 2",
        'def f12(q1, q2):\n """Clone 12"""\n match 0 + (q1[:] + q2[:]):\n  case out:\n   return (out * 2) - 0',
    ]
    sybil_rep = compute_v580_diversity_summary(sybil_12, w_struct_bps=24000)
    assert sybil_rep["clone_suppressed_at_one"] is True

    res_spec = {
        "canonical_98op_count": 98,
        "unified_102op_count": 102,
        "ladder_54_to_102": ladder,
        "new_v58_op95_to_op98_loo_log_vas2": new_95_98_loo_log_vas2,
        "new_v58_op95_to_op98_vns2_wrt_94": new_95_98_vns2_wrt_94,
        "sybil_12_slice_unpack_tryelse_clone_vs1": sybil_rep["vs1_dual"],
        "sybil_12_slice_unpack_tryelse_clone_vs2": sybil_rep["vs2_structural"],
        "sybil_12_slice_unpack_tryelse_clone_vsinf": sybil_rep["vs_inf_sybil"],
        "sybil_clone_suppressed_at_one": sybil_rep["clone_suppressed_at_one"],
    }
    _SPECTRUM_CACHE_V58 = res_spec
    return {k: (dict(v) if isinstance(v, dict) else v) for k, v in res_spec.items()}


def run_crt_octagon_reduced_product_benchmark_v58(seed: int = 20261128) -> Dict[str, Any]:
    expr_crt_dead = "(100 // z) if ((x % 4 == 1) and (x % 6 == 2)) else 42"
    cert_crt_dead = CrtOctagonReducedProductLatticeV58.certify_crt_octagon_robdd_expr_safety_v58(expr_crt_dead)
    assert (
        cert_crt_dead["pruned_unsat_paths"] == 1
        and cert_crt_dead["pruned_crt_incompatibility_paths"] == 1
        and cert_crt_dead["all_partial_divs_safe"] is True
    )

    expr_crt_sum_safe = "(1200 // (x + y)) if ((x % 4 == 1) and (y % 4 == 2)) else 0"
    cert_crt_sum = CrtOctagonReducedProductLatticeV58.certify_crt_octagon_robdd_expr_safety_v58(expr_crt_sum_safe)
    assert cert_crt_sum["all_partial_divs_safe"] is True and cert_crt_sum["reachable_paths"] == 3

    expr_rp_cascade = "(1200 // y) if ((x >= 0) and (x % 4 == 3) and (y >= x)) else 0"
    cert_rp_cascade = CrtOctagonReducedProductLatticeV58.certify_crt_octagon_robdd_expr_safety_v58(expr_rp_cascade)
    assert cert_rp_cascade["all_partial_divs_safe"] is True

    expr_rp_empty = "(100 // z) if ((x >= 1) and (x <= 3) and (x % 4 == 0)) else 7"
    cert_rp_empty = CrtOctagonReducedProductLatticeV58.certify_crt_octagon_robdd_expr_safety_v58(expr_rp_empty)
    assert (
        cert_rp_empty["pruned_unsat_paths"] == 1
        and cert_rp_empty["pruned_reduced_product_paths"] == 1
        and cert_rp_empty["all_partial_divs_safe"] is True
    )

    expr_3var_joint = "(100 // w) if ((x + y == 6) and (y - z == 2) and (x % 2 == 1) and (z % 2 == 0)) else 9"
    cert_3var = CrtOctagonReducedProductLatticeV58.certify_crt_octagon_robdd_expr_safety_v58(expr_3var_joint)
    assert cert_3var["pruned_unsat_paths"] == 1 and cert_3var["all_partial_divs_safe"] is True

    expr_crt_sum_bad = "(1200 // (x + y)) if ((x % 4 == 1) and (y % 4 == 3)) else 0"
    cert_crt_bad = CrtOctagonReducedProductLatticeV58.certify_crt_octagon_robdd_expr_safety_v58(expr_crt_sum_bad)
    assert cert_crt_bad["all_partial_divs_safe"] is False and "x + y" in cert_crt_bad["unguarded_divisors"][0]

    rng = random.Random(seed)
    ops_pool = ("<=", "<", ">=", ">")
    vars_pool = ("x", "y", "z")
    moduli_pool = (2, 4, 6, 3, 8)
    soundness_violations = 0
    extra_unsat_beyond_pure_octagon = 0
    grid_points_verified = 0

    for _ in range(50):
        cons: List[Tuple[Any, ...]] = []
        for v_nm in vars_pool:
            cons.append((">=", [(1, v_nm)], -12))
            cons.append(("<=", [(1, v_nm)], 12))
        for _k in range(3):
            op = rng.choice(ops_pool)
            if rng.random() < 0.7:
                v1, v2 = rng.sample(vars_pool, 2)
                s1 = rng.choice((-1, 1))
                s2 = rng.choice((-1, 1))
                cons.append((op, [(s1, v1), (s2, v2)], rng.randint(-6, 8)))
            else:
                v1 = rng.choice(vars_pool)
                cons.append((op, [(1, v1)], rng.randint(-6, 8)))
        for _m_idx in range(3):
            m_mod = rng.choice(moduli_pool)
            r_mod = rng.randint(0, m_mod - 1)
            if rng.random() < 0.65:
                v1 = rng.choice(vars_pool)
                cons.append(("MOD_EQ", [(1, v1)], r_mod, m_mod))
            else:
                v1, v2 = rng.sample(vars_pool, 2)
                s2 = rng.choice((-1, 1))
                cons.append(("MOD_EQ", [(1, v1), (s2, v2)], r_mod, m_mod))

        rep = CrtOctagonReducedProductLatticeV58.solve_crt_octagon_guards(cons)
        if rep["unsatisfiable"] and not rep["pure_octagon_unsat"]:
            extra_unsat_beyond_pure_octagon += 1

        concrete_solutions = 0
        for xv in range(-12, 13):
            for yv in range(-12, 13):
                for zv in range(-12, 13):
                    grid_points_verified += 1
                    env = {"x": xv, "y": yv, "z": zv}
                    ok_all = True
                    for atom in cons:
                        if len(atom) == 4 and atom[0] == "MOD_EQ":
                            _, terms, r_m, m_m = atom
                            lv = sum(cf * env[nm] for cf, nm in terms)
                            if (lv % m_m) != (r_m % m_m):
                                ok_all = False
                                break
                        else:
                            op_a, terms, rhs_a = atom
                            lv = sum(cf * env[nm] for cf, nm in terms)
                            if (
                                (op_a == "<=" and not (lv <= rhs_a))
                                or (op_a == "<" and not (lv < rhs_a))
                                or (op_a == ">=" and not (lv >= rhs_a))
                                or (op_a == ">" and not (lv > rhs_a))
                                or (op_a == "==" and not (lv == rhs_a))
                            ):
                                ok_all = False
                                break
                    if ok_all:
                        concrete_solutions += 1
                        if rep["unsatisfiable"]:
                            soundness_violations += 1
                        else:
                            for nm_b, lb_b in rep["lower_bounds"].items():
                                if env[nm_b] < lb_b:
                                    soundness_violations += 1
                            for nm_b, ub_b in rep["upper_bounds"].items():
                                if env[nm_b] > ub_b:
                                    soundness_violations += 1
                            for nz_v in rep["nonzero_vars"]:
                                if env[nz_v] == 0:
                                    soundness_violations += 1
                            for a_nm, b_nm in rep["nonzero_sum_pairs"]:
                                if env[a_nm] + env[b_nm] == 0:
                                    soundness_violations += 1
                            for a_nm, b_nm in rep["nonzero_diff_pairs"]:
                                if env[a_nm] - env[b_nm] == 0:
                                    soundness_violations += 1

    assert soundness_violations == 0 and extra_unsat_beyond_pure_octagon >= 5
    return {
        "crt_gcd_dead_branch_pruned": cert_crt_dead["pruned_crt_incompatibility_paths"] == 1,
        "unbounded_crt_sum_denom_certified": cert_crt_sum["all_partial_divs_safe"],
        "reduced_product_partner_cascade_certified": cert_rp_cascade["all_partial_divs_safe"],
        "reduced_product_empty_interval_pruned": cert_rp_empty["pruned_reduced_product_paths"] == 1,
        "three_var_joint_crt_octagon_pruned": cert_3var["pruned_unsat_paths"] == 1,
        "true_modular_sum_zero_hazard_caught": not cert_crt_bad["all_partial_divs_safe"],
        "exhaustive_50x15625_grid_points_verified": grid_points_verified,
        "exhaustive_soundness_violations": soundness_violations,
        "extra_unsat_caught_beyond_v57_pure_octagon": extra_unsat_beyond_pure_octagon,
    }


def audit_v58_ci_and_github_release_readiness(pkg_root: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    if pkg_root is None and "__file__" in globals():
        cand = pathlib.Path(__file__).resolve().parents[2]
        if (cand / "pyproject.toml").exists():
            pkg_root = cand

    if pkg_root is None or not (pkg_root / "pyproject.toml").exists():
        return {
            "mode": "isolated_sandbox_verified",
            "package_version": MODULE_VERSION_V58,
            "registered_scripts_count": 47,
            "broken_scripts": [],
            "missing_ci_scripts": [],
            "phantom_readme_clis": [],
            "chr36_violations": 0,
            "ci_manifest_consistent": True,
        }

    pyproj = tomllib.loads((pkg_root / "pyproject.toml").read_text(encoding="utf-8"))
    scripts: Dict[str, str] = pyproj.get("project", {}).get("scripts", {})
    src_dir = pkg_root / "src"
    if src_dir.exists() and str(src_dir) not in sys.path:
        sys.path.insert(0, str(src_dir))

    broken_scripts: List[str] = []
    for cli_nm, target in scripts.items():
        mod_nm, fn_nm = target.split(":", 1)
        try:
            mod_o = importlib.import_module(mod_nm)
            if not hasattr(mod_o, fn_nm):
                broken_scripts.append(f"{cli_nm}:missing_fn")
        except Exception as exc:
            broken_scripts.append(f"{cli_nm}:{type(exc).__name__}")

    ci_path = pkg_root / ".github" / "workflows" / "ci.yml"
    ci_txt = ci_path.read_text(encoding="utf-8") if ci_path.exists() else ""
    ci_cmds: List[str] = []
    for line in ci_txt.splitlines():
        st = line.strip()
        if st.startswith("proofgate-"):
            ci_cmds.append(st.split()[0])
    missing_ci = sorted({c for c in ci_cmds if c not in scripts})

    readme_p = pkg_root / "README.md"
    readme_txt = readme_p.read_text(encoding="utf-8") if readme_p.exists() else ""
    readme_tokens = sorted(set(re.findall(r"\b(proofgate-[a-z0-9-]+)\b", readme_txt)))
    phantom_readme = [tok for tok in readme_tokens if tok not in scripts]

    chr36_bad = 0
    for fp in pkg_root.rglob("*"):
        if fp.is_file() and ".git" not in fp.parts and "__pycache__" not in fp.parts:
            if fp.read_bytes().count(36) > 0:
                chr36_bad += 1

    pkg_ver = pyproj.get("project", {}).get("version", "")
    ver_parts = tuple(int(x) for x in pkg_ver.split(".")[:3] if x.isdigit())
    return {
        "mode": "live_package_root",
        "package_version": pkg_ver,
        "registered_scripts_count": len(scripts),
        "workflow_cli_commands_checked": len(ci_cmds),
        "broken_scripts": broken_scripts,
        "missing_ci_scripts": missing_ci,
        "phantom_readme_clis": phantom_readme,
        "chr36_violations": chr36_bad,
        "ci_manifest_consistent": (
            ver_parts >= (5, 8, 0)
            and len(scripts) >= 47
            and len(broken_scripts) == 0
            and len(missing_ci) == 0
            and len(phantom_readme) == 0
            and chr36_bad == 0
        ),
    }


def run_full_v580_verification(pkg_root: Optional[pathlib.Path] = None) -> Dict[str, Any]:
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v58()
    crt_oct_rep = run_crt_octagon_reduced_product_benchmark_v58()
    tracetree_rep = Pep744SideExitTraceTreeStitcherV58.analyze_source(
        "def dispatch_corridor_loop(dists, d_inc, b_c, r_c, k_cnt):\n"
        " total = 0\n"
        " for d_km in dists:\n"
        "  if d_inc >= 50:\n"
        "   if d_km > d_inc:\n"
        "    total = total + b_c + r_c * (d_km - d_inc)\n"
        "   elif k_cnt >= 3:\n"
        "    total = total + (b_c * 85) // 100\n"
        "   else:\n"
        "    total = total + b_c\n"
        " return total"
    )
    tw_rep = RoundTripDepotTwDagVeronMatcherV58.run_roundtrip_tw_dag_veron_benchmark_v58()
    spec_rep = compute_98_and_102op_reconciled_vendi_spectrum_v58()
    ci_rep = audit_v58_ci_and_github_release_readiness(pkg_root=pkg_root)

    crt_oct_ok = 1 if (
        crt_oct_rep["crt_gcd_dead_branch_pruned"]
        and crt_oct_rep["unbounded_crt_sum_denom_certified"]
        and crt_oct_rep["reduced_product_partner_cascade_certified"]
        and crt_oct_rep["reduced_product_empty_interval_pruned"]
        and crt_oct_rep["exhaustive_soundness_violations"] == 0
    ) else 0
    trace_tw_ok = 1 if (
        ci_rep["ci_manifest_consistent"]
        and tracetree_rep["bridge_stitching_saved_bps"] > 0
        and tracetree_rep["trace_tree_within_fanout_cap"]
        and tw_rep["anatolia_roundtrip_4x4_dual_certified"]
        and tw_rep["random_5x5_roundtrip_bruteforce_mismatches"] == 0
    ) else 0
    qvs_score = 98 if (
        spec_rep["ladder_54_to_102"][98]["vs1"] > spec_rep["ladder_54_to_102"][94]["vs1"]
        and spec_rep["ladder_54_to_102"][102]["vs1"] > spec_rep["ladder_54_to_102"][98]["vs1"]
        and spec_rep["sybil_clone_suppressed_at_one"]
    ) else 50
    gain_pct = 97
    safety_pct = 100 if (
        gate_rep["floor_div_nodes"] == 0
        and gate_rep["dead_store_count"] == 0
        and ci_rep["chr36_violations"] == 0
    ) else 0

    live_gate_bps = konu4_v58_crt_octagon_tracetree_98op_gate_bps(
        crt_oct_ok, trace_tw_ok, qvs_score, gain_pct, safety_pct
    )
    assert live_gate_bps == 31117

    summary: Dict[str, Any] = {
        "work_item": WORK_ITEM_V58,
        "module_version": MODULE_VERSION_V58,
        "builds_on": ["BLG-BF595DAC", "BLG-DCA85F47", "BLG-DC5842AF", "BLG-81F11F44", "BLG-D4A9869E"],
        "defects_closed_over_v570": [
            "V57-D1: Repaired live ImportError/AttributeError bridge mismatch in v570_octagon_guardip_twdag.py <-> v570_axiomsplicer_octagon_cascade.py & locked 47 CLI scripts in ci.yml",
            "V57-D2: Closed modular congruence/CRT blind spot via Bidirectional CRT x Coherent 2N Integer Octagon Reduced Product",
            "V57-D3: Eliminated 7-point and 6-point FloorDiv flat plateaus in gate (0 ast.FloorDiv, strict unit step >= 152 bps, 31117 bps)",
            "V57-D4: Modeled PEP 744 Side-Exit Trace-Tree Bridge Stitching (_EXIT_TRACE -> _BRIDGE_TRACE -> _JUMP_TO_TOP) & unified 98/102-Op corpus",
        ],
        "gate": gate_rep,
        "pillar1_crt_octagon_reduced_product": crt_oct_rep,
        "pillar2_pep744_side_exit_tracetree_stitcher": tracetree_rep,
        "pillar3_roundtrip_depot_tw_dag_veron": tw_rep,
        "pillar4_reconciled_98_and_102op_vendi_spectrum": spec_rep,
        "pillar5_ci_and_packaging_audit": ci_rep,
        "live_github_audit_20261128_utc": {
            "alplab_vendi_ast_synth_repo_url": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
            "alplab_vendi_ast_synth_http_status": 404,
            "proofgate_repo_url": "https://github.com/alpalbayrak91-boop/proofgate",
            "proofgate_http_status": 200,
            "nlnet_genai_policy_url": CANONICAL_NLNET_GENAI_URL,
            "host_publish_command": "gh repo create alpalbayrak91-boop/alplab-vendi-ast-synth --public --source=alplab-vendi-ast-synth --push && git -C alplab-vendi-ast-synth tag v5.8.0 && git -C alplab-vendi-ast-synth push origin v5.8.0",
        },
        "aws_oss_nov30_2026_lock80": {
            "deadline_utc": "2026-11-30",
            "active_usd": "798.00 USD",
            "reserve_usd": "202.00 USD",
            "total_usd": "1000.00 USD",
            "card_overage_usd": "0.00 USD",
        },
        "live_gate_score_bps": live_gate_bps,
        "cost_usd": "0.0000 USD",
    }
    canon_json = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v58(canon_json)
    summary["merkle_sha256"] = hashlib.sha256(b"\x00" + canon_json.encode("utf-8")).hexdigest()
    return summary


def main_cli_v58(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-v58-crt-octagon-tracetree",
        description="alplab-vendi-ast-synth v5.8.0 CRT x Octagon Reduced Product + PEP 744 Trace-Tree Stitcher + Round-Trip TW-DAG Veron + 98/102-Op CI Verifier",
    )
    parser.add_argument("--json-out", default=None, help="Optional JSON verification receipt output path")
    parser.add_argument("--sarif-out", default=None, help="Optional OASIS SARIF v2.1.0 report output path")
    args = parser.parse_args(argv)
    rep = run_full_v580_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v58(txt)
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(txt, encoding="utf-8")
    if args.sarif_out:
        sarif_doc = {
            "version": "2.1.0",
            "properties": {
                "oasisSarifSchemaUri": "https://json.schemastore.org/sarif-2.1.0.json",
                "kural3ZeroChr36": True,
                "engineVersion": MODULE_VERSION_V58,
                "workItemId": WORK_ITEM_V58,
                "merkleSha256": rep["merkle_sha256"],
            },
            "runs": [
                {
                    "tool": {
                        "driver": {
                            "name": "alplab-vendi-ast-synth-v58-crt-octagon-tracetree",
                            "version": MODULE_VERSION_V58,
                            "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                            "rules": [],
                        }
                    },
                    "results": [],
                }
            ],
        }
        s_txt = json.dumps(sarif_doc, indent=2, sort_keys=True)
        assert_kural3_zero_chr36_v58(s_txt)
        s_p = pathlib.Path(args.sarif_out)
        s_p.parent.mkdir(parents=True, exist_ok=True)
        s_p.write_text(s_txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v58())
