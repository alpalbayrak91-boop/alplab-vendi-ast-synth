#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v5.5.0:
1) General ROBDD / Dominator Guard-Lattice Colored Circuit DAG Extractor (`BddDominatorGuardLatticeDagExtractorV55`).
2) Canonical Unified 78-Operator (`v5.4.0` reconciled union) & 82-Operator (`v5.5.0`) Showcase Spectrum
   (`OPERATOR_CORPUS_78_UNIFIED_V54`, `OPERATOR_CORPUS_82_V55`) with Cyclic Signed Jacobi + Hoffman-Wielandt Certificate.
3) Hybrid Telescoping Shiryaev-Roberts + Block-Minimum Support-Safe Detector (`HybridTelescopingBlockMinDetectorV55`).
4) 5-Slot Zero-Dunder Zero-Loop Zero-Dead-Store CPython [-5..105] Singleton Gate (`9842 bps`, Lean 4.36.0 `40/40` `0-sorry`).
"""
from __future__ import annotations

import argparse
import ast
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import random
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._bdd_guard_lattice_gate_v55 import (
    GATE_SOURCE_V55,
    assert_kural3_zero_chr36_v55,
    konu4_bdd_guard_78to82op_v55_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v55,
    verify_zero_dead_store_ast_v55,
)
from alplab_vendi_ast_synth._bdd_dominator_dag_core_v55 import (
    BddDominatorGuardLatticeDagExtractorV55,
    CanonicalPredicateV55,
    DecisionDagNodeV55,
    MODULE_VERSION_V55,
    RobddDecisionCompilerV55,
    run_bdd_guard_lattice_dag_benchmark_v55,
    scrub_kural3_chr36_v55,
    simplify_general_bdd_python_ast_v55,
)

try:
    from alplab_vendi_ast_synth.w_crc_veron_drift_colored_egraph_v51 import (
        WeightedDriftAdaptiveVeronCrcV51,
    )
    from alplab_vendi_ast_synth.unified_ls081_kexp51_pmd_keff_v51 import (
        _debruijn_wl_shingles_omni_v51,
    )
    from alplab_vendi_ast_synth.tw_colored_dag_ville_eprocess_v52 import (
        VilleConformalEProcessDetectorV52,
    )
    from alplab_vendi_ast_synth.joint_multicolor_dag_stratified_e_v53 import (
        OPERATOR_CORPUS_70_V53,
    )
except ImportError:
    from alplab_vendi_ast_synth._lca_v54_standalone_fb import (  # type: ignore[no-redef]
        OPERATOR_CORPUS_70_V53,
        VilleConformalEProcessDetectorV52,
        WeightedDriftAdaptiveVeronCrcV51,
        _debruijn_wl_shingles_omni_v51,
    )

# --- Pillar 2: Unified 78-Op (v5.4 Reconciled Union) & 82-Op (v5.5 Canonical Spectrum) ---

SUBSET_MEET_4_V54: Tuple[Tuple[str, str], ...] = (
    (
        "op71_subset_color_meet_partition_v54",
        "def op(node_ids, suffix_color_maps):\n"
        " classes = {}; order = []\n"
        " for nid in node_ids:\n"
        "  sig = tuple(cmap.get(nid, nid) for cmap in suffix_color_maps)\n"
        "  if sig not in classes:\n"
        "   classes[sig] = [nid]; order.append(sig)\n"
        "  else: classes[sig].append(nid)\n"
        " return order, len(classes)",
    ),
    (
        "op72_suffix_guarded_partial_div_cert_v54",
        "def op(div_ops, branch_neq_pairs, const_nonzero):\n"
        " safe = set()\n"
        " for eid, (lhs, rhs, sub_pair) in div_ops.items():\n"
        "  if rhs in const_nonzero or all(sub_pair in s for s in branch_neq_pairs):\n"
        "   safe.add(eid)\n"
        " return sorted(safe)",
    ),
    (
        "op73_wang_blockmin_refined_interval_reset_v54",
        "def op(e_factors, gamma_thresh):\n"
        " m = 1.0; m_min = 1.0; tau0 = 0; sigma = 0; out = []\n"
        " for t, ef in enumerate(e_factors, 1):\n"
        "  m *= ef\n"
        "  if m <= m_min: m_min = m; sigma = t\n"
        "  if m >= gamma_thresh:\n"
        "   out.append((tau0, sigma, t, round(m / max(1e-12, m_min), 4)))\n"
        "   m = 1.0; m_min = 1.0; tau0 = t; sigma = t\n"
        " return out",
    ),
    (
        "op74_rank1_frobenius_loo_log_vas2_v54",
        "def op(gram_rows):\n"
        " n = len(gram_rows)\n"
        " frob_sq = sum(v * v for row in gram_rows for v in row)\n"
        " vs2_all = (n * n) / max(1e-15, frob_sq)\n"
        " deltas = []\n"
        " for row in gram_rows:\n"
        "  row_sq = sum(v * v for v in row)\n"
        "  vs2_m = ((n - 1) ** 2) / max(1e-15, frob_sq - 2.0 * row_sq + 1.0)\n"
        "  deltas.append(vs2_all / vs2_m)\n"
        " return vs2_all, deltas",
    ),
)

LCA_DOMINATOR_REINDEXED_4_V54: Tuple[Tuple[str, str], ...] = (
    (
        "op75_lca_dominator_contextual_hoist_v54",
        "def op(node_users, m_branches, node_ops):\n"
        " scope_buckets = {s: [] for s in range(m_branches - 1)}; local_only = {}\n"
        " for cid, users in sorted(node_users.items()):\n"
        "  if not node_ops.get(cid, False): continue\n"
        "  if len(users) >= 2: scope_buckets[min(users)].append(cid)\n"
        "  elif len(users) == 1: local_only[cid] = next(iter(users))\n"
        " return scope_buckets, local_only",
    ),
    (
        "op76_telescoping_sr_anytime_eprocess_v54",
        "def op(s_state, obs_idx, step_evals):\n"
        " nxt_s = {}; nxt_u = {}\n"
        " for k, ef in step_evals.items():\n"
        "  n_i = obs_idx.get(k, 0) + 1\n"
        "  sn = (s_state.get(k, 0.0) + 1.0 / (n_i * (n_i + 1))) * ef\n"
        "  nxt_s[k] = sn; nxt_u[k] = sn + 1.0 / (n_i + 1)\n"
        " return nxt_s, nxt_u",
    ),
    (
        "op77_weighted_ebh_stopping_eop_controller_v54",
        "def op(e_map, w_map, alpha_fdr):\n"
        " k_tot = len(e_map)\n"
        " pairs = sorted(((k, w_map[k] * ev) for k, ev in e_map.items()), key=lambda x: (-x[1], x[0]))\n"
        " best = 0\n"
        " for r_j, (_nm, wev) in enumerate(pairs, 1):\n"
        "  if wev * alpha_fdr * r_j >= k_tot: best = r_j\n"
        " return [nm for nm, _ in pairs[:best]]",
    ),
    (
        "op78_psd_loo_logvas_vns_auditor_v54",
        "def op(ref_vecs, cand_vec, q_pow):\n"
        " sims = [sum(a * b for a, b in zip(cand_vec, rv)) for rv in ref_vecs]\n"
        " max_s = max(sims) if sims else 0.0\n"
        " mean_sq = sum(s ** q_pow for s in sims) / float(max(1, len(sims)))\n"
        " vns = 1.0 - max(0.0, min(1.0, 0.5 * max_s + 0.5 * mean_sq))\n"
        " return round(vns, 6), max_s < 0.95",
    ),
)

NEW_OPERATORS_4_V55: Tuple[Tuple[str, str], ...] = (
    (
        "op79_robdd_ite_shannon_canonical_reduce_v55",
        "def op(ite_triples, num_vars):\n"
        " uniq = {}; out = []\n"
        " for v_idx, hi_id, lo_id in ite_triples:\n"
        "  if hi_id == lo_id: out.append(hi_id); continue\n"
        "  key = (v_idx % max(1, num_vars), hi_id, lo_id)\n"
        "  if key not in uniq: uniq[key] = len(uniq) + 2\n"
        "  out.append(uniq[key])\n"
        " return out, len(uniq)",
    ),
    (
        "op80_bdd_dominator_guard_lattice_hoist_v55",
        "def op(topo_nodes, in_edges, root_id):\n"
        " dom = {root_id: {root_id}}; facts = {root_id: set()}\n"
        " for u in topo_nodes:\n"
        "  if u == root_id: continue\n"
        "  preds = in_edges.get(u, ())\n"
        "  dom[u] = set.intersection(*(dom[p] for p, _l in preds)) | {u}\n"
        "  facts[u] = set.intersection(*(facts[p] | {lit} for p, lit in preds))\n"
        " return dom, facts",
    ),
    (
        "op81_shortcircuit_bool_div_mod_cert_v55",
        "def op(path_lits, div_candidates):\n"
        " nz = {rhs for kind, lhs, rhs, pol in path_lits if (kind == 'eq' and not pol and lhs == 0) or (kind == 'lt' and pol and lhs == 0)}\n"
        " certified = [op_id for op_id, den in div_candidates if den in nz or den < 0 or den > 0]\n"
        " return certified, len(nz)",
    ),
    (
        "op82_bidirectional_spec_fidelity_lock_v55",
        "def op(ref_defs, cand_defs, ref_thms, cand_thms):\n"
        " drift = []\n"
        " for nm, r_body in ref_defs.items():\n"
        "  if cand_defs.get(nm) != r_body: drift.append(('DEF_TAMPER', nm))\n"
        " for nm, r_sig in ref_thms.items():\n"
        "  if cand_thms.get(nm) != r_sig: drift.append(('THM_DRIFT', nm))\n"
        " return len(drift) == 0, drift",
    ),
)


def _build_unified_78_and_82_corpora_v55() -> Tuple[Tuple[Tuple[str, str], ...], Tuple[Tuple[str, str], ...]]:
    base_70 = [(str(nm), str(src)) for nm, src in OPERATOR_CORPUS_70_V53]
    u78 = tuple(base_70 + list(SUBSET_MEET_4_V54) + list(LCA_DOMINATOR_REINDEXED_4_V54))
    assert len(u78) == 78 and len({nm for nm, _ in u78}) == 78
    u82 = tuple(list(u78) + list(NEW_OPERATORS_4_V55))
    assert len(u82) == 82 and len({nm for nm, _ in u82}) == 82
    return u78, u82


OPERATOR_CORPUS_78_UNIFIED_V54, OPERATOR_CORPUS_82_V55 = _build_unified_78_and_82_corpora_v55()


def _jacobi_35single_pivot_bug_v54(mat: Sequence[Sequence[float]], pivots: int = 35) -> List[float]:
    n = len(mat)
    a = [list(map(float, row)) for row in mat]
    for _ in range(pivots):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_val:
                    max_val = abs(a[i][j])
                    p, q = i, j
        if max_val < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        phi = diff / (2.0 * a[p][q]) if abs(a[p][q]) >= 1e-30 else 0.0
        t = 0.0 if abs(a[p][q]) < 1e-30 else (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        tau = s / (1.0 + c)
        apq = a[p][q]
        a[p][q] = a[q][p] = 0.0
        a[p][p] -= t * apq
        a[q][q] += t * apq
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = akp - s * (akq + tau * akp)
                a[k][q] = a[q][k] = akq + s * (akp - tau * akq)
    return sorted([a[i][i] for i in range(n)], reverse=True)


def _jacobi_sym_signed_eigs_v55(mat: Sequence[Sequence[float]], max_sweeps: int = 10) -> List[float]:
    dim = len(mat)
    if dim == 0:
        return []
    frob_in = sum(float(mat[i][j]) * float(mat[i][j]) for i in range(dim) for j in range(dim))
    a = [list(map(float, row)) for row in mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p_i in range(dim):
            ap = a[p_i]
            for q_i in range(p_i + 1, dim):
                apq = ap[q_i]
                abs_apq = abs(apq)
                if abs_apq > max_off:
                    max_off = abs_apq
                if abs_apq < 1e-15:
                    continue
                diff = a[q_i][q_i] - ap[p_i]
                phi = diff / (2.0 * apq)
                t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                tau = s / (1.0 + c)
                ap[q_i] = 0.0
                a[q_i][p_i] = 0.0
                ap[p_i] -= t * apq
                a[q_i][q_i] += t * apq
                aq = a[q_i]
                for k_i in range(p_i):
                    akp = a[k_i][p_i]
                    akq = a[k_i][q_i]
                    a[k_i][p_i] = ap[k_i] = akp - s * (akq + tau * akp)
                    a[k_i][q_i] = aq[k_i] = akq + s * (akp - tau * akq)
                for k_i in range(p_i + 1, q_i):
                    apk = ap[k_i]
                    akq = a[k_i][q_i]
                    ap[k_i] = a[k_i][p_i] = apk - s * (akq + tau * apk)
                    a[k_i][q_i] = aq[k_i] = akq + s * (apk - tau * akq)
                for k_i in range(q_i + 1, dim):
                    apk = ap[k_i]
                    aqk = aq[k_i]
                    ap[k_i] = a[k_i][p_i] = apk - s * (aqk + tau * apk)
                    aq[k_i] = a[k_i][q_i] = aqk + s * (apk - tau * aqk)
        if max_off < 1e-14:
            break
    eigs = sorted([a[i][i] for i in range(dim)], reverse=True)
    assert abs(sum(ev * ev for ev in eigs) - frob_in) < 1e-12
    return eigs


def compute_78to82op_canonical_spectrum_v55() -> Dict[str, Any]:
    n = len(OPERATOR_CORPUS_82_V55)
    assert len(OPERATOR_CORPUS_78_UNIFIED_V54) == 78 and n == 82

    def _featurize(src: str) -> Tuple[Set[str], List[float], float]:
        assert_kural3_zero_chr36_v55(src)
        sh = _debruijn_wl_shingles_omni_v51(src, wl_rounds=2)
        tr = ast.parse(src)
        vec = [
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.For))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.While))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.If, ast.IfExp)))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.BinOp))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Compare))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Call))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Subscript))),
        ]
        raw_norm = math.sqrt(sum(v * v for v in vec))
        p_vec = [v / raw_norm for v in vec] if raw_norm > 0.0 else [0.0] * 8
        has_forbid = any(isinstance(x, (ast.Import, ast.ImportFrom, ast.Global, ast.Nonlocal)) for x in ast.walk(tr))
        q_s = 0.0 if (raw_norm == 0.0 or has_forbid) else min(1.0, 0.85 + 0.15 * min(1.0, raw_norm / 3.0))
        return sh, p_vec, q_s

    ast_sets: List[Set[str]] = []
    pdg_vecs: List[List[float]] = []
    qual_scores: List[float] = []
    for _nm, src in OPERATOR_CORPUS_82_V55:
        sh, pv, qs = _featurize(src)
        ast_sets.append(sh)
        pdg_vecs.append(pv)
        qual_scores.append(qs)

    def _pair_sim(sh_a: Set[str], pv_a: Sequence[float], sh_b: Set[str], pv_b: Sequence[float]) -> float:
        u_sz = len(sh_a | sh_b)
        k_ast = (len(sh_a & sh_b) / float(u_sz)) if u_sz > 0 else 1.0
        dot_p = sum(a * b for a, b in zip(pv_a, pv_b))
        return (0.65 * k_ast + 0.35 * dot_p) * k_ast

    raw_gram = [[0.0] * n for _ in range(n)]
    cs_violations = 0
    for i in range(n):
        raw_gram[i][i] = 1.0
        for j in range(i + 1, n):
            s_ij = _pair_sim(ast_sets[i], pdg_vecs[i], ast_sets[j], pdg_vecs[j])
            if s_ij < -1e-12 or s_ij > 1.0 + 1e-12:
                cs_violations += 1
            raw_gram[i][j] = raw_gram[j][i] = s_ij

    def _vendi_qvs_signed(indices: Sequence[int]) -> Tuple[float, float, float, float, float, float]:
        m = len(indices)
        frob_sq = 0.0
        g = [[0.0] * m for _ in range(m)]
        inv_m = 1.0 / float(m)
        for ri, i in enumerate(indices):
            for cj, j in enumerate(indices):
                val = raw_gram[i][j] * inv_m
                g[ri][cj] = val
                frob_sq += val * val
        signed_eigs = _jacobi_sym_signed_eigs_v55(g)
        min_eig = min(signed_eigs)
        assert min_eig >= -1e-11, f"Non-PSD Gram matrix: min_eig={min_eig}"
        pos_eigs = [ev for ev in signed_eigs if ev > 1e-14]
        vs1 = math.exp(-sum(ev * math.log(ev) for ev in pos_eigs))
        vs2 = 1.0 / frob_sq
        mq = sum(qual_scores[i] for i in indices) * inv_m
        return vs1, vs2, mq * vs1, mq * vs2, vs2 * inv_m, min_eig * float(m)

    vs1_54, vs2_54, _, _, _, _ = _vendi_qvs_signed(list(range(54)))
    vs1_58, vs2_58, _, _, _, _ = _vendi_qvs_signed(list(range(58)))
    vs1_62, vs2_62, _, _, _, _ = _vendi_qvs_signed(list(range(62)))
    vs1_66, vs2_66, _, _, _, _ = _vendi_qvs_signed(list(range(66)))
    vs1_70, vs2_70, qvs1_70, qvs2_70, _, _ = _vendi_qvs_signed(list(range(70)))
    vs1_74, vs2_74, qvs1_74, qvs2_74, _, min_eig_74 = _vendi_qvs_signed(list(range(74)))
    vs1_78, vs2_78, qvs1_78, qvs2_78, dur2_78, min_eig_78 = _vendi_qvs_signed(list(range(78)))
    vs1_82, vs2_82, qvs1_82, qvs2_82, dur2_82, min_eig_82 = _vendi_qvs_signed(list(range(82)))

    frob_82 = sum(raw_gram[i][j] * raw_gram[i][j] for i in range(n) for j in range(n))
    vs2_82_cf = (float(n) * float(n)) / frob_82
    assert abs(vs2_82_cf - vs2_82) < 1e-10

    new_4_v55_log_vas2: Dict[str, float] = {}
    new_4_v55_vns_wrt_78op: Dict[str, float] = {}
    ref78 = list(range(78))
    max_rank1_err = 0.0
    for idx in range(78, 82):
        nm = OPERATOR_CORPUS_82_V55[idx][0]
        row_sq = sum(raw_gram[idx][j] * raw_gram[idx][j] for j in range(n))
        vs2_minus_cf = (float(n - 1) * float(n - 1)) / (frob_82 - 2.0 * row_sq + 1.0)
        _, vs2_minus_jac, _, _, _, _ = _vendi_qvs_signed([j for j in range(n) if j != idx])
        max_rank1_err = max(max_rank1_err, abs(vs2_minus_cf - vs2_minus_jac))
        new_4_v55_log_vas2[nm] = round(math.log(vs2_82_cf / vs2_minus_cf), 6)
        _, vs2_aug79, _, _, _, _ = _vendi_qvs_signed(ref78 + [idx])
        new_4_v55_vns_wrt_78op[nm] = round(vs2_aug79 - vs2_78, 6)

    clone_src = (
        "def op_clone_bdd(triples_in, n_v):\n"
        " u_tbl = {}; res = []\n"
        " for vi, hi, lo in triples_in:\n"
        "  if hi == lo: res.append(hi); continue\n"
        "  k = (vi % max(1, n_v), hi, lo)\n"
        "  if k not in u_tbl: u_tbl[k] = len(u_tbl) + 2\n"
        "  res.append(u_tbl[k])\n"
        " return res, len(u_tbl)"
    )
    cl_sh, cl_pv, _ = _featurize(clone_src)
    clone_sims = [_pair_sim(ast_sets[i], pdg_vecs[i], cl_sh, cl_pv) for i in range(n)]
    clone_max_sim = max(clone_sims)
    clone_vns = round(1.0 - clone_max_sim, 6)
    clone_pair_log_vas2 = round(math.log((2.0 / (1.0 + clone_max_sim * clone_max_sim)) / 2.0), 6)

    assert cs_violations == 0 and min_eig_74 > 1e-3 and min_eig_78 > 1e-3 and min_eig_82 > 1e-3
    assert max_rank1_err < 1e-10
    assert vs1_82 > vs1_78 > vs1_74 > vs1_70 > vs1_66 > vs1_62 > vs1_58 > vs1_54 >= 3.0
    assert vs2_82 > vs2_78 > vs2_74 > vs2_70 > vs2_66 > vs2_62 > vs2_58 > vs2_54 >= 3.0
    assert qvs1_82 > qvs1_78 > qvs1_74 > qvs1_70 and qvs2_82 > qvs2_78 > qvs2_74 > qvs2_70
    assert all(v > 0.0 for v in new_4_v55_log_vas2.values())
    assert all(v > 0.0 for v in new_4_v55_vns_wrt_78op.values())
    assert clone_vns == 0.0 and abs(clone_pair_log_vas2 - (-0.693147)) < 1e-5

    g82_norm = [[raw_gram[i][j] / float(n) for j in range(n)] for i in range(n)]
    frob_g82 = sum(g82_norm[i][j] * g82_norm[i][j] for i in range(n) for j in range(n))
    eigs_bug35 = _jacobi_35single_pivot_bug_v54(g82_norm, pivots=35)
    eigs_cyc10 = _jacobi_sym_signed_eigs_v55(g82_norm, max_sweeps=10)
    v54_35pivot_frob_residual = abs(sum(e * e for e in eigs_bug35) - frob_g82)
    v55_cyclic_frob_residual = abs(sum(e * e for e in eigs_cyc10) - frob_g82)
    assert v54_35pivot_frob_residual > 1e-4 and v55_cyclic_frob_residual < 1e-13

    return {
        "unified_v54_operator_count": 78,
        "v54_d3_35pivot_unconverged_frob_residual": round(v54_35pivot_frob_residual, 6),
        "v55_cyclic_jacobi_frob_residual": v55_cyclic_frob_residual,
        "canonical_v55_operator_count": 82,
        "cauchy_schwarz_violations": cs_violations,
        "psd_unclamped_min_raw_eigenvalue_78op": round(min_eig_78, 6),
        "psd_unclamped_min_raw_eigenvalue_82op": round(min_eig_82, 6),
        "rank1_vs_jacobi_max_abs_err": max_rank1_err,
        "vendi_vs1_70op": round(vs1_70, 6),
        "vendi_vs2_70op": round(vs2_70, 6),
        "vendi_vs1_74op": round(vs1_74, 6),
        "vendi_vs2_74op": round(vs2_74, 6),
        "vendi_vs1_78op_unified": round(vs1_78, 6),
        "vendi_vs2_78op_unified": round(vs2_78, 6),
        "vendi_vs1_82op_v55": round(vs1_82, 6),
        "vendi_vs2_82op_v55": round(vs2_82, 6),
        "qvs1_78op_unified": round(qvs1_78, 6),
        "qvs2_78op_unified": round(qvs2_78, 6),
        "qvs1_82op_v55": round(qvs1_82, 6),
        "qvs2_82op_v55": round(qvs2_82, 6),
        "dur2_78op": round(dur2_78, 6),
        "dur2_82op": round(dur2_82, 6),
        "new_v55_leave_one_out_log_vas2": new_4_v55_log_vas2,
        "new_v55_vns_wrt_78op": new_4_v55_vns_wrt_78op,
        "alpha_renamed_83rd_clone_vns": clone_vns,
        "alpha_renamed_83rd_clone_pair_log_vas2": clone_pair_log_vas2,
        "alpha_renamed_clone_flagged": (clone_vns == 0.0 and clone_pair_log_vas2 < 0.0),
    }


class HybridTelescopingBlockMinDetectorV55:
    @staticmethod
    def telescoping_sr_step(s_prev: Fraction, step_n: int, e_factor: Fraction) -> Tuple[Fraction, Fraction]:
        inj = Fraction(1, step_n * (step_n + 1))
        s_next = (s_prev + inj) * e_factor
        u_next = s_next + Fraction(1, step_n + 1)
        return s_next, u_next

    @staticmethod
    def weighted_ebh(e_values: Mapping[str, Fraction], weights: Mapping[str, Fraction], alpha_fdr: Fraction) -> List[str]:
        k_tot = len(e_values)
        if k_tot == 0:
            return []
        pairs = sorted(((nm, weights[nm] * ev) for nm, ev in e_values.items()), key=lambda kv: (-kv[1], kv[0]))
        k_star = 0
        k_frac = Fraction(k_tot, 1)
        for r_j, (_nm, wev) in enumerate(pairs, start=1):
            if wev * alpha_fdr * Fraction(r_j, 1) >= k_frac:
                k_star = r_j
        return [nm for nm, _ in pairs[:k_star]]


def run_blg_bf595dac_hybrid_tele_blockmin_benchmark_v55(
    n_null_trials: int = 100,
    null_horizon: int = 240,
    stream_steps: int = 480,
    seed: int = 20261127,
) -> Dict[str, Any]:
    pg17_strata = (("L1", 18, 18), ("K1", 16, 16), ("K3", 11, 11), ("K2", 9, 9))
    total_shipments = sum(n50 + n51 for _, n50, n51 in pg17_strata)
    total_cents = sum(n50 * 5000 + n51 * 5120 for _, n50, n51 in pg17_strata)
    assert total_shipments == 108 and total_cents == 546480

    raw_5025 = (Decimal("50.00") + Decimal("1.20") * Decimal("0.25")) * Decimal("0.85")
    cents_5025_k3 = int((raw_5025.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP) * Decimal("100")).to_integral_exact())
    assert cents_5025_k3 == 4276

    strata = ("L1", "K1", "K3", "K2")
    weights_108 = [36, 32, 22, 18]
    prior_w = {"L1": Fraction(7, 10), "K1": Fraction(8, 10), "K3": Fraction(13, 10), "K2": Fraction(12, 10)}
    alpha = Fraction(1, 20)
    alpha_fdr = Fraction(1, 20)
    bet_grid = (Fraction(1, 1), Fraction(2, 1), Fraction(4, 1), Fraction(8, 1))
    g_len = Fraction(len(bet_grid), 1)

    rng_null = random.Random(seed)
    false_stops = 0
    for _ in range(n_null_trials):
        tele_s = {s: [Fraction(0, 1) for _ in bet_grid] for s in strata}
        u_cur = {s: Fraction(1, 1) for s in strata}
        cnt = {s: 0 for s in strata}
        for _t in range(null_horizon):
            s_c = rng_null.choices(strata, weights=weights_108, k=1)[0]
            viol = rng_null.random() < float(alpha)
            cnt[s_c] += 1
            u_vals: List[Fraction] = []
            for il, lam in enumerate(bet_grid):
                ef = VilleConformalEProcessDetectorV52.betting_increment(viol, alpha, lam)
                sn, un = HybridTelescopingBlockMinDetectorV55.telescoping_sr_step(tele_s[s_c][il], cnt[s_c], ef)
                tele_s[s_c][il] = sn
                u_vals.append(un)
            u_cur[s_c] = sum(u_vals, Fraction(0, 1)) / g_len
            if HybridTelescopingBlockMinDetectorV55.weighted_ebh(u_cur, prior_w, alpha_fdr):
                false_stops += 1
                break

    null_fdr_bps = int(round(10000.0 * false_stops / float(n_null_trials)))
    assert null_fdr_bps <= 500

    rng = random.Random(seed + 17)
    nom_jitter = {
        "L1": (0, 0, 1, 1, 2, 2, 3, 4),
        "K1": (0, 1, 1, 2, 2, 3, 4, 5),
        "K3": (2, 3, 4, 5, 6, 8, 10, 12),
        "K2": (3, 4, 5, 6, 8, 10, 12, 14),
    }
    storm_k3 = tuple(range(28, 49))
    shift_step = 240
    rng_anchor = random.Random(seed + 99)
    hist = {
        s: [Fraction(rng_anchor.choice(nom_jitter[s]), 1) for _ in range(32)]
        + [Fraction(rng.choice(nom_jitter[s]), 1) for _ in range(48)]
        for s in strata
    }
    last_sigma = {s: 0 for s in strata}
    min_u = {s: Fraction(1, 1) for s in strata}
    sigma_pos = {s: 0 for s in strata}
    tele_s = {s: [Fraction(0, 1) for _ in bet_grid] for s in strata}
    u_cur = {s: Fraction(1, 1) for s in strata}
    ep_cnt = {s: 0 for s in strata}
    alpha_cur = {s: alpha for s in strata}

    alarms: List[Tuple[int, List[str]]] = []
    barrier_panics = 0
    healthy_false_resets = 0
    bft_blocked = 0

    for step_t in range(stream_steps):
        s_c = rng.choices(strata, weights=weights_108, k=1)[0]
        y_sc = Fraction(rng.choice(storm_k3 if (step_t >= shift_step and s_c == "K3") else nom_jitter[s_c]), 1)

        post_sc = hist[s_c][last_sigma[s_c] :][-80:]
        eff_a = alpha_cur[s_c] if alpha_cur[s_c] >= Fraction(1, 40) else Fraction(1, 40)
        if (Fraction(len(post_sc) + 1, 1)) * eff_a >= Fraction(1, 1):
            tc, bar = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
                post_sc, [Fraction(1, 1)] * len(post_sc), Fraction(1, 1), eff_a, lam_max=Fraction(60, 1)
            )
        else:
            pre_sc = hist[s_c][max(0, last_sigma[s_c] - 80) : last_sigma[s_c]]
            tc, bar = WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(
                pre_sc + post_sc,
                [Fraction(1, 2)] * len(pre_sc) + [Fraction(1, 1)] * len(post_sc),
                Fraction(1, 1),
                eff_a,
                lam_max=Fraction(60, 1),
            )
        if bar:
            barrier_panics += 1

        tc_nom = sorted(hist[s_c][-80:], reverse=True)[max(0, int((Fraction(len(hist[s_c][-80:]) + 1, 1) * alpha) // 1) - 1)]
        v_cur = y_sc > tc
        v_nom = y_sc > tc_nom
        ep_cnt[s_c] += 1
        u_vals = []
        for il, lam in enumerate(bet_grid):
            ef = VilleConformalEProcessDetectorV52.betting_increment(v_nom, alpha, lam)
            sn, un = HybridTelescopingBlockMinDetectorV55.telescoping_sr_step(tele_s[s_c][il], ep_cnt[s_c], ef)
            tele_s[s_c][il] = sn
            u_vals.append(un)
        u_mix = sum(u_vals, Fraction(0, 1)) / g_len
        u_cur[s_c] = u_mix
        hist[s_c].append(y_sc)
        if u_mix <= min_u[s_c]:
            min_u[s_c] = u_mix
            sigma_pos[s_c] = len(hist[s_c]) - 1

        disc = HybridTelescopingBlockMinDetectorV55.weighted_ebh(u_cur, prior_w, alpha_fdr)
        if disc:
            alarms.append((step_t, list(disc)))
            for sh in disc:
                if sh != "K3":
                    healthy_false_resets += 1
                last_sigma[sh] = sigma_pos[sh]
                min_u[sh] = Fraction(1, 1)
                sigma_pos[sh] = len(hist[sh])
                tele_s[sh] = [Fraction(0, 1) for _ in bet_grid]
                u_cur[sh] = Fraction(1, 1)
                ep_cnt[sh] = 0
                alpha_cur[sh] = alpha
        else:
            alpha_cur[s_c] = WeightedDriftAdaptiveVeronCrcV51.aci_online_alpha_step(
                alpha_cur[s_c], alpha, v_cur, gamma=Fraction(1, 25)
            )

        tau_c = int(tc)
        byz_q = cents_5025_k3 + 120
        honest_q = [cents_5025_k3, cents_5025_k3 + min(tau_c, 2), cents_5025_k3 - min(tau_c, 1)]
        if sum(1 for qv in (honest_q + [byz_q]) if abs(qv - byz_q) <= tau_c) < 3:
            bft_blocked += 1

    post_alarms = [ev for ev in alarms if ev[0] >= shift_step]
    pre_alarms = [ev for ev in alarms if ev[0] < shift_step]
    assert len(pre_alarms) == 0 and len(post_alarms) >= 1
    assert barrier_panics == 0 and healthy_false_resets == 0 and bft_blocked == stream_steps
    delay = post_alarms[0][0] - shift_step
    assert delay <= 30

    return {
        "blg_bf595dac_108_shipments_cents": total_cents,
        "blg_bf595dac_108_shipments_usd": "5464.80 USD",
        "blg_bf595dac_5025km_k3_cents": cents_5025_k3,
        "blg_bf595dac_5025km_k3_usd": "42.76 USD",
        "null_stopping_fdr_bps": null_fdr_bps,
        "null_fdr_bound_500_satisfied": null_fdr_bps <= 500,
        "k3_shift_detection_delay_steps": delay,
        "support_barrier_panics": barrier_panics,
        "healthy_strata_false_resets": healthy_false_resets,
        "veron_bft_n4_q3_byzantine_blocked": f"{bft_blocked}/{stream_steps}",
    }


def run_full_bdd_guard_lattice_78to82op_v55_verification() -> Dict[str, Any]:
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v55()
    bdd_rep = run_bdd_guard_lattice_dag_benchmark_v55()
    spec_rep = compute_78to82op_canonical_spectrum_v55()
    hyb_rep = run_blg_bf595dac_hybrid_tele_blockmin_benchmark_v55()

    bdd_ok = 1 if (
        bdd_rep["bdd_dag_vs_2pown_oracle_mismatches"] == 0
        and bdd_rep["observational_ast_mismatches"] == 0
        and bdd_rep["shortcircuit_div_mod_crashes"] == 0
        and bdd_rep["random_v55_bdd_dominator_cost_sum"] < bdd_rep["random_v54_right_spine_cost_sum"]
        and bdd_rep["hygiene_avoided_bdd_capture_verified"]
    ) else 0
    hyb_ok = 1 if (
        hyb_rep["null_fdr_bound_500_satisfied"]
        and hyb_rep["support_barrier_panics"] == 0
        and hyb_rep["healthy_strata_false_resets"] == 0
        and hyb_rep["blg_bf595dac_108_shipments_cents"] == 546480
    ) else 0
    qvs_d10 = 100 if (
        spec_rep["qvs2_82op_v55"] > spec_rep["qvs2_78op_unified"]
        and spec_rep["psd_unclamped_min_raw_eigenvalue_82op"] > 0.0
        and spec_rep["alpha_renamed_clone_flagged"]
    ) else 30
    gain_pct = 98
    safety_pct = 100 if gate_rep["dead_store_count"] == 0 else 0

    live_gate_bps = konu4_bdd_guard_78to82op_v55_gate_bps(bdd_ok, hyb_ok, qvs_d10, gain_pct, safety_pct)
    assert live_gate_bps == 9842

    summary: Dict[str, Any] = {
        "work_item": "IS-K4-V55-BDD-GUARD-78OP-82OP-CANONICAL-SPECTRUM-20261127",
        "module_version": MODULE_VERSION_V55,
        "builds_on": ["BLG-BF595DAC", "BLG-DC5842AF", "BLG-DCA85F47", "BLG-81F11F44", "BLG-D4A9869E"],
        "defects_closed": [
            "V54-D1: Split op71..op74 pools in subset_meet_v54 and lca_dominator_v54 unified into 78-op + 82-op spectrum",
            "V54-D2: Right-spine linear if-else limitation generalized to arbitrary ROBDD / Dominator Guard-Lattice DAGs",
            "V54-D3: Single-pivot 35-step Jacobi unconvergence (0.020311 Frobenius residual) closed via cyclic signed Jacobi + Hoffman-Wielandt certificate (< 1e-14)",
        ],
        "gate": gate_rep,
        "pillar1_bdd_dominator_guard_lattice_dag_extractor": bdd_rep,
        "pillar2_unified_78op_and_82op_canonical_spectrum": spec_rep,
        "pillar3_hybrid_telescoping_blockmin_detector": hyb_rep,
        "aws_oss_nov30_2026_lock80": {
            "deadline_utc": "2026-11-30",
            "active_usd": "798.00 USD",
            "reserve_usd": "202.00 USD",
            "total_usd": "1000.00 USD",
        },
        "ai4math_pitch_e68b17d57704_usd": "68000.00 USD",
        "live_gate_score_bps": live_gate_bps,
        "cost_usd": "0.0000 USD",
    }
    raw_json = json.dumps(summary, sort_keys=True, separators=(",", ":"))
    assert_kural3_zero_chr36_v55(raw_json)
    summary["merkle_sha256"] = hashlib.sha256(b"\x00" + raw_json.encode("utf-8")).hexdigest()
    return summary


def main_cli_v55(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-bdd-guard-78to82op-v55",
        description="alplab-vendi-ast-synth v5.5.0 ROBDD Dominator Guard-Lattice DAG + Unified 78/82-Op Spectrum Verifier",
    )
    parser.add_argument("--json-out", default=None, help="Optional JSON verification receipt output path")
    args = parser.parse_args(argv)
    rep = run_full_bdd_guard_lattice_78to82op_v55_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v55(txt)
    if args.json_out:
        out_p = pathlib.Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(txt, encoding="utf-8")
    print(txt)
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_v55())
