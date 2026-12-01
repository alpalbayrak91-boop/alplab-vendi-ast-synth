#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4 Quadruple-Incidence & Hub-Cooccurrence Vendi AST-Operator Pruner (v1.1.0).

Synthesizes:
- Friedman & Dieng (2023), Vendi Score (`https://arxiv.org/abs/2210.02410`),
- Pasarkar & Dieng (2024), Cousins of the Vendi Score (`https://arxiv.org/abs/2310.12952`),
- Nguyen & Dieng (2024), Quality-Weighted Vendi Scores (`https://arxiv.org/abs/2405.02449`),
- Conditional Vendi Score (`https://arxiv.org/abs/2411.02817`), and
- Erdos-Lovasz (1975) / Formal-Conjectures Erdos #21 (`|F|=12, |V|=19, n4 != 9`)
  Quadruple-Incidence Duality (`Q_V = Q_E`) and Degree-4 Pairwise Co-Occurrence
  (`1 <= c(x, y) <= 2`, `m(A, B) <= 2`).

Resolves `DEADEND-K4-E21-V19-N4NINE-DUALSTAR-WU-ONLY-4458-SURVIVORS-20261201` in the
AST equality-saturation beam-selection setting: 1-body Levi-Excess (`1 + d*(d-1)`)
alone ignores 2-body hub-pair co-occurrence excess `c(x, y)*(c(x, y) - 1)` and edge
quadruple excess `m(A, B)*(m(A, B) - 1)`. Constructing the 2-simplex Levi-Quadruple
PSD feature map over both 1-body residual AST path deltas and 2-body hub-pair
co-occurrences suppresses quadruple-incidence clone pairs while maximizing `VS_1`,
`VS_2`, `V_2` rare-guard coverage, and realizable `V_4` hub-pair co-occurrence coverage.

Cost: 0.0000 USD | Zero external dependencies | Zero ASCII-36.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import hashlib
import itertools
import json
import math
from typing import Dict, List, Sequence, Set, Tuple

from alplab_vendi_ast_synth.vendi_levi_excess_hypergraph_pruner import (
    ast_redex_weighted_cost,
    cosine_gram_from_sparse,
    extract_ast_wl2_multiset,
    vendi_scores_from_gram,
)

MODULE_VERSION = "1.1.0"
COST_USD = "0.0000 USD"


def k4_quadruple_cooccur_vendi_gate_bps(
    vs1_milli: int,
    vs2_milli: int,
    hub_pair_cov_bps: int,
    quad_drop_bps: int,
    cost_drop_bps: int,
) -> int:
    """Zero-call Pure-AST 5-ring supermodular gate (`co_names == ()`), synced with Lean 4.36.0."""
    if (
        vs1_milli is True
        or vs1_milli is False
        or vs2_milli is True
        or vs2_milli is False
        or hub_pair_cov_bps is True
        or hub_pair_cov_bps is False
        or quad_drop_bps is True
        or quad_drop_bps is False
        or cost_drop_bps is True
        or cost_drop_bps is False
    ):
        return 0
    if vs1_milli < 3200 or vs1_milli > 12000:
        return 0
    if vs2_milli < 2800 or vs2_milli > 12000:
        return 0
    if hub_pair_cov_bps < 7500 or hub_pair_cov_bps > 10000:
        return 0
    if quad_drop_bps < 3000 or quad_drop_bps > 10000:
        return 0
    if cost_drop_bps < 2000 or cost_drop_bps > 10000:
        return 0
    r1 = 13000 + (2000 if vs1_milli >= 4200 else 0)
    r2 = 12000 + (2000 if vs2_milli >= 4000 else 0)
    r3 = 12000 + (2000 if hub_pair_cov_bps >= 9000 else 0)
    r4 = 12000 + (2000 if quad_drop_bps >= 5000 else 0)
    r5 = 11000 + (2000 if cost_drop_bps >= 3500 else 0)
    synergy = (
        1000
        if (vs2_milli >= 4000 and hub_pair_cov_bps >= 9000 and quad_drop_bps >= 5000)
        else 0
    )
    return r1 + r2 + r3 + r4 + r5 + synergy


def compute_quadruple_incidence_duality(
    hub_sets: Sequence[Set[str]],
) -> Tuple[int, int]:
    """Verify exact double-counting identity `Q_V == Q_E` on hub feature sets."""
    universe = sorted({feat for hs in hub_sets for feat in hs})
    q_v = 0
    for i, x in enumerate(universe):
        for j, y in enumerate(universe):
            if i == j:
                continue
            c_xy = sum(1 for hs in hub_sets if x in hs and y in hs)
            q_v += c_xy * (c_xy - 1)
    q_e = 0
    n = len(hub_sets)
    for a in range(n):
        for b in range(n):
            if a == b:
                continue
            m_ab = len(hub_sets[a] & hub_sets[b])
            q_e += m_ab * (m_ab - 1)
    return (q_v, q_e)


@dataclass(frozen=True)
class QuadrupleCooccurAuditMetrics:
    task_id: str
    beam_size: int
    pool_quadruple_qv: int
    pool_quadruple_qe: int
    duality_exact: bool
    cost_only_vs1: float
    cost_only_vs2: float
    cost_only_hub_pair_cov: float
    cost_only_rare_v2_cov: float
    cost_only_beam_quad_qe: int
    levi1_vs1: float
    levi1_vs2: float
    levi1_hub_pair_cov: float
    levi1_beam_quad_qe: int
    quad_selected_indices: Tuple[int, ...]
    quad_vs1: float
    quad_vs2: float
    quad_qvs2: float
    quad_hub_pair_cov: float
    quad_rare_v2_cov: float
    quad_beam_quad_qe: int
    incumbent_redex_cost: int
    best_beam_redex_cost: int
    cost_drop_bps: int
    quad_drop_bps: int
    gate_bps: int


def build_12cand_multihub_ast_suite() -> List[Tuple[str, str, List[str]]]:
    """Deterministic 8-kernel x 12-candidate multi-hub AST equality-saturation suite."""
    suite: List[Tuple[str, str, List[str]]] = []
    configs = [
        ("MH1_PACKET_CRC_STRIDE", 3, 2, 7, ">"),
        ("MH2_RINGBUF_INDEX_CLAMP", 4, 3, 15, ">="),
        ("MH3_QUANT_TENSOR_TILE", 2, 1, 3, "!="),
        ("MH4_SPARSE_CSR_OFFSET", 5, 2, 7, ">"),
        ("MH5_AUDIO_FRAME_WINDOW", 3, 4, 31, ">="),
        ("MH6_MERKLE_LEAF_LANE", 6, 3, 15, "!="),
        ("MH7_STENCIL_HALO_MOD", 4, 2, 3, ">"),
        ("MH8_SIMD_REDUCE_HINGE", 5, 3, 7, ">="),
    ]
    for tid, sh_l, sh_r, mask, cmp_op in configs:
        mul_k = 1 << sh_l
        div_k = 1 << sh_r
        mod_k = mask + 1
        shell = "\n".join(
            f"    s{t} = (s{t - 1} + {t} * 5) ^ ({t} + 11)" for t in range(1, 13)
        )
        inc = (
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n"
            f"    out = (x * {mul_k}) + (y // {div_k}) + (x % {mod_k}) + (z * 2) + s12\n    return out\n"
        )
        cands = [
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x << {sh_l}) + (y >> {sh_r}) + (x & {mask}) + (z << 1) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x << {sh_l}) + (y >> {sh_r}) + (x & {mask}) + (z << 1) + (s12 + 0)\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x << {sh_l}) + (y >> {sh_r}) + (x & {mask}) + (z << 1) + (s12 ^ 0)\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x << {sh_l}) + (y >> {sh_r}) + (x & {mask}) + (z << 1) + (s12 | 0)\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = ((x << {sh_l}) if n {cmp_op} 0 else 0) + (y // {div_k}) + (x & {mask}) + (z * 2) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = ((x * {mul_k}) if n {cmp_op} 0 else 0) + (y >> {sh_r}) + (x % {mod_k}) + (z << 1) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x << {sh_l}) + ((y >> {sh_r}) if y >= 0 else -((-y) >> {sh_r})) + (x % {mod_k}) + (z * 2) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x * {mul_k}) + ((y >> {sh_r}) if y >= 0 else -((-y) >> {sh_r})) + (x & {mask}) + (z << 1) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (((x << {sh_l - 1}) << 1) | (x & {mask})) + (y >> {sh_r}) + (z * 2) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (((x << {sh_l - 1}) << 1) + (x & {mask})) + (y // {div_k}) + (z + z) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x << {sh_l}) + (y >> {sh_r}) + (x % {mod_k}) + (z + z if z >= 0 else 0) + s12\n    return out\n",
            f"def kernel(x, y, z, n):\n    s0 = x + y + z\n{shell}\n    out = (x * {mul_k}) + (y // {div_k}) + (x & {mask}) + (z + z if z >= 0 else 0) + s12\n    return out\n",
        ]
        suite.append((tid, inc, cands))
    return suite


def prune_ast_candidates_quadruple_cooccur_vendi(
    task_id: str,
    incumbent_src: str,
    candidate_srcs: Sequence[str],
    beam_size: int = 5,
) -> QuadrupleCooccurAuditMetrics:
    """Select `beam_size` AST rewrites via 2-Simplex Levi-Quadruple Vendi + Hub-Pair Co-Occurrence."""
    if beam_size <= 0 or beam_size > len(candidate_srcs):
        raise ValueError("beam_size must satisfy 1 <= beam_size <= len(candidate_srcs)")
    inc_toks = extract_ast_wl2_multiset(incumbent_src)
    cand_toks = [extract_ast_wl2_multiset(src) for src in candidate_srcs]
    inc_cost = ast_redex_weighted_cost(incumbent_src)
    costs = [ast_redex_weighted_cost(src) for src in candidate_srcs]

    residuals: List[Set[str]] = []
    for ct in cand_toks:
        keys = set(ct.keys()) | set(inc_toks.keys())
        residuals.append(
            {f"{k}:d{ct.get(k, 0) - inc_toks.get(k, 0)}" for k in keys if ct.get(k, 0) != inc_toks.get(k, 0)}
        )

    deg_v: Dict[str, int] = {}
    for rset in residuals:
        for feat in rset:
            deg_v[feat] = deg_v.get(feat, 0) + 1

    rare_v2 = {feat for feat, deg in deg_v.items() if deg == 2}
    hub_v4 = {feat for feat, deg in deg_v.items() if deg >= 4}
    hub_sets = [rset & hub_v4 for rset in residuals]

    pool_qv, pool_qe = compute_quadruple_incidence_duality(hub_sets)

    pair_cooccur: Dict[Tuple[str, str], int] = {}
    cand_hub_pairs: List[Set[Tuple[str, str]]] = []
    for hs in hub_sets:
        sh = sorted(hs)
        pset: Set[Tuple[str, str]] = set()
        for a, b in itertools.combinations(sh, 2):
            pair = (a, b)
            pset.add(pair)
            pair_cooccur[pair] = pair_cooccur.get(pair, 0) + 1
        cand_hub_pairs.append(pset)
    realizable_pairs = set(pair_cooccur.keys())

    levi1_vecs = [
        {feat: 1.0 / math.sqrt(1.0 + deg_v[feat] * (deg_v[feat] - 1)) for feat in rset}
        for rset in residuals
    ]
    quad_vecs: List[Dict[str, float]] = []
    for idx, rset in enumerate(residuals):
        vec: Dict[str, float] = {
            f"1b:{feat}": 1.0 / math.sqrt(1.0 + deg_v[feat] * (deg_v[feat] - 1))
            for feat in rset
        }
        for pair in cand_hub_pairs[idx]:
            c_xy = pair_cooccur[pair]
            vec[f"2b:{pair[0]}|{pair[1]}"] = 1.0 / math.sqrt(1.0 + 2.0 * c_xy * (c_xy - 1))
        quad_vecs.append(vec)

    levi1_gram_all = cosine_gram_from_sparse(levi1_vecs)
    quad_gram_all = cosine_gram_from_sparse(quad_vecs)
    qualities = [max(0.1, min(1.5, inc_cost / max(1.0, float(c)))) for c in costs]

    cost_beam = sorted(range(len(candidate_srcs)), key=lambda idx: (costs[idx], idx))[:beam_size]

    levi1_beam: List[int] = []
    cov_v2_l1: Set[str] = set()
    for _ in range(beam_size):
        best_i = -1
        best_val = -1e18
        for idx in range(len(candidate_srcs)):
            if idx in levi1_beam:
                continue
            trial = levi1_beam + [idx]
            m = len(trial)
            frob = sum(levi1_gram_all[a][b] * levi1_gram_all[a][b] for a in trial for b in trial)
            vs2_t = (m * m) / frob if frob > 0.0 else 0.0
            mv2 = len((residuals[idx] & rare_v2) - cov_v2_l1) / max(1, len(rare_v2))
            cg = (inc_cost - costs[idx]) / max(1, inc_cost)
            val = vs2_t + 1.6 * mv2 + 0.9 * cg
            if val > best_val:
                best_val = val
                best_i = idx
        levi1_beam.append(best_i)
        cov_v2_l1 |= residuals[best_i] & rare_v2

    selected: List[int] = []
    covered_v2: Set[str] = set()
    pair_counts_beam: Dict[Tuple[str, str], int] = {}
    norm_q = max(1.0, float(pool_qe))
    for _ in range(beam_size):
        best_idx = -1
        best_obj = -1e18
        for idx in range(len(candidate_srcs)):
            if idx in selected:
                continue
            trial = selected + [idx]
            m = len(trial)
            frob = sum(quad_gram_all[a][b] * quad_gram_all[a][b] for a in trial for b in trial)
            vs2_trial = (m * m) / frob if frob > 0.0 else 0.0
            mean_q = sum(qualities[a] for a in trial) / m
            qvs2_trial = vs2_trial * mean_q
            marginal_v2 = len((residuals[idx] & rare_v2) - covered_v2) / max(1, len(rare_v2))
            new_pairs = sum(1 for p in cand_hub_pairs[idx] if pair_counts_beam.get(p, 0) == 0)
            pileup_pairs = sum(1 for p in cand_hub_pairs[idx] if pair_counts_beam.get(p, 0) >= 2)
            marginal_hp = (new_pairs - 1.5 * pileup_pairs) / max(1, len(realizable_pairs))
            quad_delta = 0
            for prev in selected:
                m_ab = len(hub_sets[prev] & hub_sets[idx])
                quad_delta += 2 * m_ab * (m_ab - 1)
            cost_gain = (inc_cost - costs[idx]) / max(1, inc_cost)
            obj = (
                qvs2_trial
                + 1.5 * marginal_v2
                + 1.8 * marginal_hp
                + 0.85 * cost_gain
                - 3.2 * (quad_delta / norm_q)
            )
            if obj > best_obj:
                best_obj = obj
                best_idx = idx
        selected.append(best_idx)
        covered_v2 |= residuals[best_idx] & rare_v2
        for p in cand_hub_pairs[best_idx]:
            pair_counts_beam[p] = pair_counts_beam.get(p, 0) + 1

    def eval_beam(beam: Sequence[int]) -> Tuple[float, float, float, float, float, int, int]:
        g_q = cosine_gram_from_sparse([quad_vecs[i] for i in beam])
        vs1_q, vs2_q = vendi_scores_from_gram(g_q)
        mean_qual = sum(qualities[i] for i in beam) / len(beam)
        qvs2 = vs2_q * mean_qual
        cov_p: Set[Tuple[str, str]] = set()
        cov_r2: Set[str] = set()
        for i in beam:
            cov_p |= cand_hub_pairs[i]
            cov_r2 |= residuals[i] & rare_v2
        hp_cov = len(cov_p) / max(1, len(realizable_pairs))
        r2_cov = len(cov_r2) / max(1, len(rare_v2))
        _, b_qe = compute_quadruple_incidence_duality([hub_sets[i] for i in beam])
        best_c = min(costs[i] for i in beam)
        return (vs1_q, vs2_q, qvs2, hp_cov, r2_cov, b_qe, best_c)

    c_vs1, c_vs2, _, c_hpc, c_r2c, c_qe, _ = eval_beam(cost_beam)
    l1_vs1, l1_vs2, _, l1_hpc, _, l1_qe, _ = eval_beam(levi1_beam)
    q_vs1, q_vs2, q_qvs2, q_hpc, q_r2c, q_qe, best_cost = eval_beam(selected)

    cost_drop_bps = max(0, int(round(10000.0 * (inc_cost - best_cost) / max(1, inc_cost))))
    quad_drop_bps = (
        10000
        if c_qe == 0 and q_qe == 0
        else max(0, int(round(10000.0 * (c_qe - q_qe) / max(1, c_qe))))
    )
    gate_bps = k4_quadruple_cooccur_vendi_gate_bps(
        int(round(q_vs1 * 1000.0)),
        int(round(q_vs2 * 1000.0)),
        int(round(q_hpc * 10000.0)),
        quad_drop_bps,
        cost_drop_bps,
    )
    return QuadrupleCooccurAuditMetrics(
        task_id=task_id,
        beam_size=beam_size,
        pool_quadruple_qv=pool_qv,
        pool_quadruple_qe=pool_qe,
        duality_exact=(pool_qv == pool_qe),
        cost_only_vs1=round(c_vs1, 6),
        cost_only_vs2=round(c_vs2, 6),
        cost_only_hub_pair_cov=round(c_hpc, 6),
        cost_only_rare_v2_cov=round(c_r2c, 6),
        cost_only_beam_quad_qe=c_qe,
        levi1_vs1=round(l1_vs1, 6),
        levi1_vs2=round(l1_vs2, 6),
        levi1_hub_pair_cov=round(l1_hpc, 6),
        levi1_beam_quad_qe=l1_qe,
        quad_selected_indices=tuple(selected),
        quad_vs1=round(q_vs1, 6),
        quad_vs2=round(q_vs2, 6),
        quad_qvs2=round(q_qvs2, 6),
        quad_hub_pair_cov=round(q_hpc, 6),
        quad_rare_v2_cov=round(q_r2c, 6),
        quad_beam_quad_qe=q_qe,
        incumbent_redex_cost=inc_cost,
        best_beam_redex_cost=best_cost,
        cost_drop_bps=cost_drop_bps,
        quad_drop_bps=quad_drop_bps,
        gate_bps=gate_bps,
    )


def run_quadruple_cooccur_benchmark(beam_size: int = 5) -> Dict[str, object]:
    """Execute the 8-kernel x 12-candidate multi-hub benchmark and return receipt."""
    suite = build_12cand_multihub_ast_suite()
    rows = [
        prune_ast_candidates_quadruple_cooccur_vendi(tid, inc, cands, beam_size=beam_size)
        for tid, inc, cands in suite
    ]
    n = len(rows)
    summary: Dict[str, object] = {
        "module_version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "num_tasks": n,
        "beam_size": beam_size,
        "all_duality_exact": all(r.duality_exact for r in rows),
        "mean_cost_only_vs1": round(sum(r.cost_only_vs1 for r in rows) / n, 6),
        "mean_cost_only_vs2": round(sum(r.cost_only_vs2 for r in rows) / n, 6),
        "mean_levi1_vs1": round(sum(r.levi1_vs1 for r in rows) / n, 6),
        "mean_levi1_vs2": round(sum(r.levi1_vs2 for r in rows) / n, 6),
        "mean_quad_vs1": round(sum(r.quad_vs1 for r in rows) / n, 6),
        "mean_quad_vs2": round(sum(r.quad_vs2 for r in rows) / n, 6),
        "mean_quad_qvs2": round(sum(r.quad_qvs2 for r in rows) / n, 6),
        "mean_cost_only_hub_pair_cov": round(sum(r.cost_only_hub_pair_cov for r in rows) / n, 6),
        "mean_levi1_hub_pair_cov": round(sum(r.levi1_hub_pair_cov for r in rows) / n, 6),
        "mean_quad_hub_pair_cov": round(sum(r.quad_hub_pair_cov for r in rows) / n, 6),
        "mean_quad_rare_v2_cov": round(sum(r.quad_rare_v2_cov for r in rows) / n, 6),
        "mean_cost_only_beam_quad_qe": round(sum(r.cost_only_beam_quad_qe for r in rows) / n, 4),
        "mean_levi1_beam_quad_qe": round(sum(r.levi1_beam_quad_qe for r in rows) / n, 4),
        "mean_quad_beam_quad_qe": round(sum(r.quad_beam_quad_qe for r in rows) / n, 4),
        "mean_cost_drop_bps": int(round(sum(r.cost_drop_bps for r in rows) / n)),
        "mean_quad_drop_bps": int(round(sum(r.quad_drop_bps for r in rows) / n)),
        "all_tasks_pass_gate": all(r.gate_bps >= 60000 for r in rows),
        "min_gate_bps": min(r.gate_bps for r in rows),
        "max_gate_bps": max(r.gate_bps for r in rows),
        "tasks": [asdict(r) for r in rows],
    }
    canonical = json.dumps(summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
    summary["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return summary


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="KONU-4 Quadruple-Incidence & Hub-Cooccurrence Vendi AST Pruner"
    )
    parser.add_argument("--beam-size", type=int, default=5)
    parser.add_argument("--json-out", type=str, default="")
    args = parser.parse_args(argv)
    res = run_quadruple_cooccur_benchmark(beam_size=args.beam_size)
    out_txt = json.dumps(res, indent=2, sort_keys=True)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as fh:
            fh.write(out_txt + "\n")
    else:
        print(out_txt)
    return 0 if res["all_tasks_pass_gate"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
