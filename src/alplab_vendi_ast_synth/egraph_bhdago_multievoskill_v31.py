#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (github.com/alpalbayrak91-boop)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.1.0: EGraph-AP-BHDAGO Co-Evolution, MultiEvoSkill Role-DAG &
ProofGate Cloud Run (/v1/synth/bhdago-dag) OASIS SARIF v2.1.0 Unified Showcase.
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import inspect
import json
import math
import pathlib
import random
import statistics
import sys
import threading
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse
import urllib.request

try:
    from ._egraph_bhdago_core_v31 import (
        ANCHOR_TRUNK_CODE_V31,
        CLOUDRUN_MAX_BODY_BYTES_V31,
        EGraphFegIaISplicerV31,
        PureASTBoundedEvaluator,
        REGIME_GATE_LIBRARY_V31,
        REQUIRED_VERON_PARAMS,
        STRICT_CSP3_HEADERS,
        assert_kural3_clean_v31,
        check_candidate_ast_safety_v31,
        compile_pure_veron_fn_v31,
        jcs_canonical_bytes_v31,
        jcs_sha256_hex_v31,
        konu4_egraph_bhdago_multievoskill_v31_gate_bps,
    )
    from . import bh_dago_gigaevo_ast_dag as _v30
    from .egraph_feg_iai_splicer import EGraphFegIaISplicerV2
except ImportError:
    _here = str(pathlib.Path(__file__).resolve().parent)
    if _here not in sys.path:
        sys.path.insert(0, _here)
    from _egraph_bhdago_core_v31 import (  # type: ignore
        ANCHOR_TRUNK_CODE_V31,
        CLOUDRUN_MAX_BODY_BYTES_V31,
        EGraphFegIaISplicerV31,
        PureASTBoundedEvaluator,
        REGIME_GATE_LIBRARY_V31,
        REQUIRED_VERON_PARAMS,
        STRICT_CSP3_HEADERS,
        assert_kural3_clean_v31,
        check_candidate_ast_safety_v31,
        compile_pure_veron_fn_v31,
        jcs_canonical_bytes_v31,
        jcs_sha256_hex_v31,
        konu4_egraph_bhdago_multievoskill_v31_gate_bps,
    )
    import bh_dago_gigaevo_ast_dag as _v30  # type: ignore
    from egraph_feg_iai_splicer import EGraphFegIaISplicerV2  # type: ignore


def jacobi_eigenvalues_v31(mat: Sequence[Sequence[float]], max_sweeps: int = 35) -> List[float]:
    n = len(mat)
    if n == 0: return []
    if n == 1: return [float(mat[0][0])]
    a = [[0.5 * (float(mat[i][j]) + float(mat[j][i])) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        off_norm = sum(a[p][q] * a[p][q] for p in range(n - 1) for q in range(p + 1, n))
        if off_norm < 1e-22: break
        for p in range(n - 1):
            for q_idx in range(p + 1, n):
                apq = a[p][q_idx]
                if abs(apq) < 1e-14: continue
                tau = (a[q_idx][q_idx] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                a[p][p] -= t * apq
                a[q_idx][q_idx] += t * apq
                a[p][q_idx] = 0.0
                a[q_idx][p] = 0.0
                for r in range(n):
                    if r != p and r != q_idx:
                        arp, arq = a[r][p], a[r][q_idx]
                        a[r][p] = a[p][r] = c * arp - s * arq
                        a[r][q_idx] = a[q_idx][r] = s * arp + c * arq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def compute_vendi_spectrum_v31(K: Sequence[Sequence[float]]) -> Dict[str, float]:
    n = len(K)
    if n <= 1:
        v = float(n)
        return {"vs_0_5": v, "vs_1": v, "vs_2": v, "vs_inf": v}
    k_norm = [[float(K[i][j]) / float(n) for j in range(n)] for i in range(n)]
    eigs = jacobi_eigenvalues_v31(k_norm)
    s = sum(eigs)
    if s <= 1e-15:
        return {"vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0}
    p = [ev / s for ev in eigs if ev > 1e-14]
    vs_05 = (sum(math.sqrt(x) for x in p)) ** 2
    vs_1 = math.exp(-sum(x * math.log(x) for x in p))
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    vs_2 = (float(n * n) / frob_sq) if frob_sq > 1e-15 else 1.0
    return {"vs_0_5": round(vs_05, 6), "vs_1": round(vs_1, 6), "vs_2": round(vs_2, 6), "vs_inf": round(1.0 / max(p), 6)}


_EGRAPH_WL_CACHE_V31: Dict[str, Tuple[str, List[float]]] = {}


def egraph_hash_and_wl_v31(source_code: str, dim: int = 96) -> Tuple[str, List[float]]:
    cached = _EGRAPH_WL_CACHE_V31.get(source_code)
    if cached is not None:
        return cached[0], list(cached[1])
    try:
        canon = EGraphFegIaISplicerV31.canonicalize_program(source_code)
        eh = hashlib.sha256(repr(canon).encode("utf-8")).hexdigest()[:16]
        feats = EGraphFegIaISplicerV31.sexpr_wl_features(canon, k_depth=2)
    except Exception:
        eh = hashlib.sha256(source_code.encode("utf-8")).hexdigest()[:16]
        feats = {f"RAW:{ln.strip()}": 1.0 for ln in source_code.splitlines() if ln.strip()}
    vec = [0.0] * dim
    for k, w in feats.items():
        h = int.from_bytes(hashlib.blake2b(k.encode("utf-8"), digest_size=8).digest(), "little")
        vec[h % dim] += (1.0 if ((h >> 63) & 1) == 0 else -1.0) * w
    nrm = math.sqrt(sum(x * x for x in vec))
    out_v = [x / nrm for x in vec] if nrm > 1e-12 else ([1.0] + [0.0] * (dim - 1))
    if len(_EGRAPH_WL_CACHE_V31) < 4096:
        _EGRAPH_WL_CACHE_V31[source_code] = (eh, out_v)
    return eh, list(out_v)


def egraph_wl_vector_v31(source_code: str, dim: int = 96) -> List[float]:
    return egraph_hash_and_wl_v31(source_code, dim=dim)[1]


def build_egraph_hybrid_gram_v31(
    codes: Sequence[str],
    beh_vecs: Sequence[Sequence[float]],
    beta_egraph: float = 0.58,
    debiased_center: bool = True,
) -> Tuple[List[List[float]], int]:
    n = len(codes)
    if n == 0: return [], 0
    pairs = [egraph_hash_and_wl_v31(c) for c in codes]
    ehashes = [p[0] for p in pairs]
    raw_ast = [p[1] for p in pairs]
    unique_eclasses = len(set(ehashes))
    def _center(vs: Sequence[Sequence[float]]) -> List[List[float]]:
        if not debiased_center or len(vs) < 3 or unique_eclasses == 1:
            return [list(v) for v in vs]
        d = len(vs[0])
        mean_v = [0.68 * (sum(v[idx] for v in vs) / float(len(vs))) for idx in range(d)]
        out: List[List[float]] = []
        for v in vs:
            sh = [v[idx] - mean_v[idx] for idx in range(d)]
            nm = math.sqrt(sum(x * x for x in sh))
            out.append([x / nm for x in sh] if nm > 1e-12 else list(v))
        return out
    a_use, b_use = _center(raw_ast), _center(beh_vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            ca_sq = 1.0 if ehashes[i] == ehashes[j] else (max(-1.0, min(1.0, sum(a_use[i][m] * a_use[j][m] for m in range(len(a_use[i]))))) ** 2)
            cb = max(-1.0, min(1.0, sum(b_use[i][m] * b_use[j][m] for m in range(len(b_use[i])))))
            K[i][j] = K[j][i] = beta_egraph * ca_sq + (1.0 - beta_egraph) * (cb * cb)
    return K, unique_eclasses


@dataclass
class CoEvoNodeV31:
    node_idx: int
    prog_id: str
    code: str
    eclass_hash: str
    task_scores: List[float]
    shared_score: float
    inv_ok: bool
    ast_vec: List[float]
    beh_vec: List[float]
    parent_indices: Tuple[int, ...] = ()
    origin_tag: str = "seed"

    @property
    def specialist_peak(self) -> float:
        return max(self.task_scores) if self.task_scores else 0.0


class AnnealedBonusDagoLinUCB:
    def __init__(self, dim: int = 32, lam_reg: float = 1.0, alpha_ucb: float = 0.36, vendi_weight: float = 0.18) -> None:
        self.dim = dim
        self.a_diag: List[float] = [lam_reg] * dim
        self.b_vec: List[float] = [0.0] * dim
        self.alpha_ucb = alpha_ucb
        self.vendi_weight = vendi_weight

    @staticmethod
    def arm_feature(parents: Sequence[CoEvoNodeV31], feat_dim: int = 32) -> List[float]:
        z = [0.0] * feat_dim
        if not parents: return z
        half = feat_dim // 2
        for rank, p in enumerate(parents):
            w = 1.0 / float(1 + rank)
            for i in range(half): z[i] += w * p.ast_vec[i % len(p.ast_vec)]
            for i in range(feat_dim - half): z[half + i] += w * p.beh_vec[i % len(p.beh_vec)]
        nrm = math.sqrt(sum(x * x for x in z))
        return [x / nrm for x in z] if nrm > 1e-12 else z

    def decompose_arm(self, parents: Sequence[CoEvoNodeV31], archive_nodes: Sequence[CoEvoNodeV31]) -> Tuple[float, float]:
        z = self.arm_feature(parents, self.dim)
        parent_prior = sum((max(p.task_scores[:3]) if len(p.task_scores) >= 4 else p.specialist_peak) for p in parents) / float(max(len(parents), 1))
        exploit_mean = 0.85 * parent_prior + sum((self.b_vec[i] / self.a_diag[i]) * z[i] for i in range(self.dim))
        unc = math.sqrt(sum((z[i] * z[i]) / self.a_diag[i] for i in range(self.dim)))
        k_arm, _ = build_egraph_hybrid_gram_v31([p.code for p in parents], [p.beh_vec for p in parents], debiased_center=False)
        arm_vs2 = compute_vendi_spectrum_v31(k_arm)["vs_2"] / float(max(len(parents), 1))
        if archive_nodes and self.vendi_weight > 0.0:
            mean_ast = [sum(p.ast_vec[d] for p in parents) / float(len(parents)) for d in range(len(parents[0].ast_vec))]
            max_sim = max(sum(mean_ast[d] * a.ast_vec[d] for d in range(len(mean_ast))) ** 2 for a in archive_nodes)
            novelty = max(0.0, 1.0 - max_sim)
        else:
            novelty = 0.0
        return exploit_mean, self.alpha_ucb * unc + self.vendi_weight * (0.65 * arm_vs2 + 0.35 * novelty)

    def score_arm_annealed(self, parents: Sequence[CoEvoNodeV31], archive_nodes: Sequence[CoEvoNodeV31], tau: float = 1.0) -> float:
        ex_m, ex_b = self.decompose_arm(parents, archive_nodes)
        return ex_m + max(0.05, float(tau)) * ex_b

    def update(self, parents: Sequence[CoEvoNodeV31], reward: float) -> None:
        z = self.arm_feature(parents, self.dim)
        for i in range(self.dim):
            self.a_diag[i] += z[i] * z[i]
            self.b_vec[i] += reward * z[i]


@dataclass(frozen=True)
class MultiEvoRoleSpec:
    role_id: str
    stage_order: int
    upstream_roles: Tuple[str, ...]
    required_params: Tuple[str, ...]
    enforces_eclass_dedup: bool
    enforces_clamp_postcond: bool
    eval_share_bps: int
    tau_schedule: Tuple[float, float]


DEFAULT_MULTIEVOSKILL_ROLES_V31: Tuple[MultiEvoRoleSpec, ...] = (
    MultiEvoRoleSpec("R0_DivergentExplorer", 0, (), REQUIRED_VERON_PARAMS, False, True, 2143, (2.0, 1.2)),
    MultiEvoRoleSpec("R1_EGraphCanonicalizer", 1, ("R0_DivergentExplorer",), REQUIRED_VERON_PARAMS, True, True, 0, (1.0, 1.0)),
    MultiEvoRoleSpec("R2_AnchorBasinPolisher", 2, ("R1_EGraphCanonicalizer",), REQUIRED_VERON_PARAMS, True, True, 6428, (1.3, 0.45)),
    MultiEvoRoleSpec("R3_AnnealedDagoSplicer", 3, ("R2_AnchorBasinPolisher",), REQUIRED_VERON_PARAMS, True, True, 1429, (2.2, 0.35)),
    MultiEvoRoleSpec("R4_ProofGateCertifier", 4, ("R3_AnnealedDagoSplicer",), REQUIRED_VERON_PARAMS, True, True, 0, (0.35, 0.35)),
)


def verify_vise_role_contracts(roles: Sequence[MultiEvoRoleSpec]) -> Tuple[bool, List[str]]:
    if len(roles) < 4:
        return False, ["PG-MES-001_INSUFFICIENT_ROLES"]
    errors: List[str] = []
    by_id: Dict[str, MultiEvoRoleSpec] = {}
    for r in roles:
        if r.role_id in by_id: errors.append(f"PG-MES-002_DUPLICATE_ROLE:{r.role_id}")
        by_id[r.role_id] = r
        if r.required_params != REQUIRED_VERON_PARAMS: errors.append(f"PG-MES-003_SIGNATURE_DRIFT:{r.role_id}")
        if not r.enforces_clamp_postcond: errors.append(f"PG-MES-004_MISSING_CLAMP_POSTCOND:{r.role_id}")
        if r.tau_schedule[0] <= 0.0 or r.tau_schedule[1] <= 0.0 or r.tau_schedule[0] < r.tau_schedule[1]:
            errors.append(f"PG-MES-005_NON_MONOTONE_TAU:{r.role_id}")
    referenced_upstreams: Set[str] = set()
    for r in roles:
        for up in r.upstream_roles:
            if up not in by_id:
                errors.append(f"PG-MES-006_DANGLING_UPSTREAM:{r.role_id}->{up}")
            else:
                referenced_upstreams.add(up)
                if by_id[up].stage_order >= r.stage_order:
                    errors.append(f"PG-MES-007_ROLE_CYCLE_OR_BACKEDGE:{up}->{r.role_id}")
    max_stage = max(r.stage_order for r in roles)
    for r in roles:
        if r.stage_order < max_stage and r.role_id not in referenced_upstreams:
            errors.append(f"PG-MES-008_ORPHAN_ROLE:{r.role_id}")
    if sum(r.eval_share_bps for r in roles) != 10000:
        errors.append("PG-MES-009_BUDGET_SUM_MISMATCH")
    if not any(r.enforces_eclass_dedup for r in roles):
        errors.append("PG-MES-010_MISSING_EGRAPH_DEDUP_STAGE")
    return (len(errors) == 0), errors


def sample_collinear_deceptive_proposal_v31(rng: random.Random, mode: str) -> Tuple[str, str]:
    header = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    fam = mode if mode != "divergent" else rng.choice([
        "cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv", "rational_pade", "log_barrier", "piecewise_hinge"
    ])
    if fam == "cliff51_tanh":
        k_off = round(rng.uniform(57.5, 61.5), 2)
        g1, g2 = round(rng.uniform(0.08, 0.11), 3), round(rng.uniform(0.08, 0.10), 3)
        width = round(rng.uniform(4.8, 6.2), 2)
        return (
            header
            + "    span = ceiling_cap_usd - reserve_floor_usd\n"
            + "    dead_pad = 0.1 * load_ratio + 0.2 * load_ratio - 0.3 * load_ratio\n"
            + "    if d_km <= 88.0:\n"
            + f"        cliff = {g1} * math.tanh(max(0.0, d_km - {k_off}) / {width}) * (0.45 + 0.55 * load_ratio) + {g2} * math.tanh(max(0.0, d_km - {k_off}) / {width}) * (0.45 + 0.55 * load_ratio)\n"
            + "    else:\n        cliff = 0.0\n"
            + "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + cliff)\n"
            + "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
        ), fam
    if fam == "crunch_poly":
        thr = round(rng.uniform(0.80, 0.85), 3)
        g1, g2, g3 = round(rng.uniform(0.36, 0.44), 3), round(rng.uniform(0.32, 0.40), 3), round(rng.uniform(0.22, 0.30), 3)
        return (
            header
            + "    span = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    surge = {g1} * (max(0.0, load_ratio - {thr}) ** 1.5) + {g2} * (max(0.0, load_ratio - {thr}) ** 1.5) + {g3} * (max(0.0, load_ratio - {thr}) ** 1.5)\n"
            + "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + surge)\n"
            + "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
        ), fam
    if fam == "coldtail_root":
        uthr = round(rng.uniform(0.76, 0.82), 3)
        g1, g2 = round(rng.uniform(0.38, 0.46), 3), round(rng.uniform(0.38, 0.46), 3)
        return (
            header
            + "    span = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    shock = {g1} * max(0.0, urgency - {uthr}) * math.sqrt(max(0.0, volatility)) + {g2} * max(0.0, urgency - {uthr}) * math.sqrt(max(0.0, volatility))\n"
            + "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + shock)\n"
            + "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
        ), fam
    return _v30.sample_initial_ast_proposal(rng, fam)


_EVAL_RESULT_CACHE_V31: Dict[Tuple[str, int, Tuple[str, ...]], Tuple[List[float], bool, List[float]]] = {}


def evaluate_ast_pure_v31(code: str, task_dict: Mapping[str, Sequence[Mapping[str, float]]], task_keys: Sequence[str]) -> Tuple[List[float], bool, List[float]]:
    ckey = (code, id(task_dict), tuple(task_keys))
    cached = _EVAL_RESULT_CACHE_V31.get(ckey)
    if cached is not None:
        return list(cached[0]), cached[1], list(cached[2])
    fn = compile_pure_veron_fn_v31(code)
    if fn is None: return [0.0] * len(task_keys), False, [0.0] * 16
    scores: List[float] = []
    beh_probe: List[float] = []
    inv_ok = True
    for tkey in task_keys:
        eps = task_dict[tkey]
        errs: List[float] = []
        for idx, ep in enumerate(eps):
            try:
                val = float(fn(ep["d"], ep["l"], ep["u"], ep["v"], ep["rf"], ep["cc"]))
            except Exception:
                return [0.0] * len(task_keys), False, [0.0] * 16
            if not math.isfinite(val) or val < ep["rf"] - 1e-6 or val > ep["cc"] + 1e-6:
                inv_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            errs.append(abs(val - ep["eq"]) / span)
            if idx < 6: beh_probe.append((val - ep["rf"]) / span)
        sc = max(0.0, 1.0 - 2.45 * (sum(errs) / float(len(errs))))
        scores.append(sc * (1.0 if inv_ok else 0.20))
    nrm = math.sqrt(sum(x * x for x in beh_probe))
    beh_vec = [x / nrm for x in beh_probe] if nrm > 1e-12 else [1.0 / math.sqrt(max(len(beh_probe), 1))] * max(len(beh_probe), 1)
    if len(_EVAL_RESULT_CACHE_V31) < 8192:
        _EVAL_RESULT_CACHE_V31[ckey] = (list(scores), inv_ok, list(beh_vec))
    return scores, inv_ok, beh_vec


def calibrate_multievoskill_role_dag(num_seeds: int = 8) -> Dict[str, Any]:
    ok_contract, contract_errs = verify_vise_role_contracts(DEFAULT_MULTIEVOSKILL_ROLES_V31)
    assert ok_contract, f"Default MultiEvoSkill contract failed: {contract_errs}"
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    ood_keys = ["OOD1_anatolia1200", "OOD2_spotburst51", "OOD3_triple_regime"]
    specialist_modes = ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv"]
    all_8_modes = ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv", "rational_pade", "log_barrier", "piecewise_hinge", "generalist_clone"]
    uncal_id, v30_col_id, v31_id = [], [], []
    uncal_ood, v30_col_ood, v31_ood = [], [], []
    vs05_l, vs1_l, vs2_l = [], [], []
    slots_before, slots_after = [], []

    for s_idx in range(num_seeds):
        train_t = _v30.generate_deceptive_veron_tasks(n_per_task=36, seed=6100 + s_idx)
        hold_t = _v30.generate_deceptive_veron_tasks(n_per_task=36, seed=9600 + s_idx)

        rng_u = random.Random(7100 + s_idx)
        u_nodes: List[CoEvoNodeV31] = []
        for ev in range(96):
            m = "generalist_clone" if rng_u.random() < 0.65 else specialist_modes[ev % 4]
            src, tag = sample_collinear_deceptive_proposal_v31(rng_u, m)
            sc, ok, bv = evaluate_ast_pure_v31(src, train_t, id_keys)
            if ok: u_nodes.append(CoEvoNodeV31(len(u_nodes), f"u_{ev}", src, "u", sc, statistics.mean(sc), ok, egraph_wl_vector_v31(src), bv, origin_tag=tag))
        u_top = sorted(u_nodes, key=lambda n: n.shared_score, reverse=True)[:6]
        for fi in range(16):
            p0, p1, p2 = u_top[0], u_top[(fi % 2) + 1], u_top[((fi + 1) % 2) + 2]
            fs = _v30.fuse_dago_multiparent_ast(p0.code, [p1.code, p2.code], [REGIME_GATE_LIBRARY_V31.get(p1.origin_tag, "0.0"), REGIME_GATE_LIBRARY_V31.get(p2.origin_tag, "0.0")], gen_tag=200 + fi)
            sc, ok, bv = evaluate_ast_pure_v31(fs, train_t, id_keys)
            if ok: u_nodes.append(CoEvoNodeV31(len(u_nodes), f"uf_{fi}", fs, "uf", sc, statistics.mean(sc), ok, egraph_wl_vector_v31(fs), bv))
        u_ch = [max(u_nodes, key=lambda n: n.task_scores[k]) for k in range(4)]
        uncal_id.append(statistics.mean(evaluate_ast_pure_v31(u_ch[k].code, hold_t, [id_keys[k]])[0][0] for k in range(4)))
        uncal_ood.append(statistics.mean(evaluate_ast_pure_v31(u_ch[0].code, hold_t, ood_keys)[0]))

        rng_30 = random.Random(8100 + s_idx)
        seeds_30 = [sample_collinear_deceptive_proposal_v31(rng_30, all_8_modes[ev % 8]) for ev in range(24)]
        n30: List[CoEvoNodeV31] = []
        for i_s, (src, tag) in enumerate(seeds_30):
            sc, ok, bv = evaluate_ast_pure_v31(src, train_t, id_keys)
            n30.append(CoEvoNodeV31(i_s, f"s30_{i_s}", src, "raw", sc, statistics.mean(sc), ok, egraph_wl_vector_v31(src), bv, origin_tag=tag))
        ch30: List[CoEvoNodeV31] = []
        for k_idx in range(4):
            fc = [n for n in n30 if n.origin_tag == specialist_modes[k_idx]]
            inc = max(fc or n30, key=lambda n: n.task_scores[k_idx])
            if k_idx < 3: slots_before.append(len(_v30.extract_tunable_ast_slots(inc.code, pin_anchor_trunk=True)))
            used, stag = 0, 0
            while used < 18:
                cb = inc.code if used == 0 else _v30.perturb_ast_scheduled(inc.code, stag, rng_30, pin_anchor_trunk=True)
                c_map: Dict[str, Tuple[List[float], bool, List[float]]] = {}
                def _e30(cs: str, kk: int = k_idx) -> Tuple[float, bool]:
                    r = evaluate_ast_pure_v31(cs, train_t, id_keys)
                    c_map[cs] = r
                    return r[0][kk], r[1]
                pc, ps, pok, eu = _v30.improve_ast_local_polish(cb, _e30, max_evals=min(6, 18 - used), pin_anchor_trunk=True)
                used += eu
                if pok and ps > inc.task_scores[k_idx] + 1e-9:
                    fsc, fok, fbv = c_map[pc]
                    inc = CoEvoNodeV31(len(n30), f"p30_{k_idx}_{used}", pc, "raw", fsc, statistics.mean(fsc), fok, egraph_wl_vector_v31(pc), fbv, origin_tag=inc.origin_tag)
                    n30.append(inc); stag = 0
                else:
                    stag += 1
            ch30.append(inc)
        ad30 = list(ch30)
        for k_idx in range(3):
            dn = [ch30[j] for j in range(3) if j != k_idx]
            fs = _v30.fuse_dago_multiparent_ast(ch30[k_idx].code, [d.code for d in dn], [REGIME_GATE_LIBRARY_V31[d.origin_tag] for d in dn], gen_tag=1450 + k_idx)
            sc, ok, bv = evaluate_ast_pure_v31(fs, train_t, id_keys)
            if ok and sc[k_idx] >= ad30[k_idx].task_scores[k_idx]:
                ad30[k_idx] = CoEvoNodeV31(0, "f", fs, "f", sc, statistics.mean(sc), ok, egraph_wl_vector_v31(fs), bv)
        v30_col_id.append(statistics.mean(evaluate_ast_pure_v31(ad30[k].code, hold_t, [id_keys[k]])[0][0] for k in range(4)))
        ood30 = _v30.fuse_dago_multiparent_ast(ch30[0].code, [ch30[1].code, ch30[2].code], [REGIME_GATE_LIBRARY_V31["crunch_poly"], REGIME_GATE_LIBRARY_V31["coldtail_root"]], gen_tag=1400 + s_idx)
        v30_col_ood.append(statistics.mean(evaluate_ast_pure_v31(ood30, hold_t, ood_keys)[0]))

        rng_31 = random.Random(8100 + s_idx)
        seeds_31 = [sample_collinear_deceptive_proposal_v31(rng_31, all_8_modes[ev % 8]) for ev in range(24)]
        n31: List[CoEvoNodeV31] = []
        seen_ec: Set[str] = set()
        for i_s, (r_src, tag) in enumerate(seeds_31):
            c_src = EGraphFegIaISplicerV31.compress_ast_via_egraph_eqsat(r_src)
            eh, av = egraph_hash_and_wl_v31(c_src)
            if eh in seen_ec:
                alt_s, tag = _v30.sample_initial_ast_proposal(rng_31, all_8_modes[(i_s + 3) % 7])
                c_src = EGraphFegIaISplicerV31.compress_ast_via_egraph_eqsat(alt_s)
                eh, av = egraph_hash_and_wl_v31(c_src)
            seen_ec.add(eh)
            sc, ok, bv = evaluate_ast_pure_v31(c_src, train_t, id_keys)
            n31.append(CoEvoNodeV31(len(n31), f"s31_{i_s}", c_src, eh, sc, statistics.mean(sc), ok, av, bv, origin_tag=tag))
        ch31: List[CoEvoNodeV31] = []
        for k_idx in range(4):
            fc = [n for n in n31 if n.origin_tag == specialist_modes[k_idx]]
            inc = max(fc or n31, key=lambda n: n.task_scores[k_idx])
            if k_idx < 3: slots_after.append(len(_v30.extract_tunable_ast_slots(inc.code, pin_anchor_trunk=True)))
            used, stag = 0, 0
            while used < 18:
                cb = inc.code if used == 0 else _v30.perturb_ast_scheduled(inc.code, stag, rng_31, pin_anchor_trunk=True)
                c_map31: Dict[str, Tuple[List[float], bool, List[float]]] = {}
                def _e31(cs: str, kk: int = k_idx) -> Tuple[float, bool]:
                    r = evaluate_ast_pure_v31(cs, train_t, id_keys)
                    c_map31[cs] = r
                    return r[0][kk], r[1]
                pc, ps, pok, eu = _v30.improve_ast_local_polish(cb, _e31, max_evals=min(6, 18 - used), pin_anchor_trunk=True)
                used += eu
                if pok and ps > inc.task_scores[k_idx] + 1e-9:
                    fsc, fok, fbv = c_map31[pc]
                    eh_p, av_p = egraph_hash_and_wl_v31(pc)
                    inc = CoEvoNodeV31(len(n31), f"p31_{k_idx}_{used}", pc, eh_p, fsc, statistics.mean(fsc), fok, av_p, fbv, (inc.node_idx,), origin_tag=inc.origin_tag)
                    n31.append(inc); stag = 0
                else:
                    stag += 1
            ch31.append(inc)
        best_fam: Dict[str, CoEvoNodeV31] = {}
        for nd in n31:
            if nd.origin_tag not in best_fam or nd.shared_score > best_fam[nd.origin_tag].shared_score:
                best_fam[nd.origin_tag] = nd
        for k_idx in range(4): best_fam[ch31[k_idx].origin_tag] = ch31[k_idx]
        arch31 = list(best_fam.values())[:8]
        K31, _ = build_egraph_hybrid_gram_v31([x.code for x in arch31], [x.beh_vec for x in arch31], debiased_center=True)
        sp31 = compute_vendi_spectrum_v31(K31)
        vs05_l.append(sp31["vs_0_5"]); vs1_l.append(sp31["vs_1"]); vs2_l.append(sp31["vs_2"])

        bandit31 = AnnealedBonusDagoLinUCB(dim=32, alpha_ucb=0.36, vendi_weight=0.18)
        ad31: List[CoEvoNodeV31] = []
        for k_idx in range(4):
            l_inc = ch31[k_idx]
            cur_b = l_inc
            compat = [p for p in arch31 if p.origin_tag != l_inc.origin_tag and ((k_idx == 3 and p.origin_tag == "backhaul_inv") or (k_idx != 3 and p.origin_tag != "backhaul_inv"))]
            pairs = [(compat[i1], compat[i2]) for i1 in range(len(compat)) for i2 in range(i1 + 1, len(compat))]
            for fs_i in range(4):
                tau = _v30.dago_annealed_temperature(fs_i, 4, t_start=2.2, t_end=0.35)
                if pairs:
                    p1, p2 = max(pairs, key=lambda pr: bandit31.score_arm_annealed([l_inc, pr[0], pr[1]], arch31, tau=tau))
                    pairs.remove((p1, p2))
                    f_src = _v30.fuse_dago_multiparent_ast(l_inc.code, [p1.code, p2.code], [REGIME_GATE_LIBRARY_V31.get(p1.origin_tag, "0.0"), REGIME_GATE_LIBRARY_V31.get(p2.origin_tag, "0.0")], gen_tag=1800 + k_idx * 10 + fs_i)
                    sc, ok, bv = evaluate_ast_pure_v31(f_src, train_t, id_keys)
                    bandit31.update([l_inc, p1, p2], sc[k_idx])
                    if ok and sc[k_idx] >= cur_b.task_scores[k_idx]:
                        cur_b = CoEvoNodeV31(len(n31), f"f31_{k_idx}_{fs_i}", f_src, "f31", sc, statistics.mean(sc), ok, egraph_wl_vector_v31(f_src), bv)
            ad31.append(cur_b)
        v31_id.append(statistics.mean(evaluate_ast_pure_v31(ad31[k].code, hold_t, [id_keys[k]])[0][0] for k in range(4)))
        ood31 = _v30.fuse_dago_multiparent_ast(ch31[0].code, [ch31[1].code, ch31[2].code], [REGIME_GATE_LIBRARY_V31["crunch_poly"], REGIME_GATE_LIBRARY_V31["coldtail_root"]], gen_tag=1950 + s_idx)
        v31_ood.append(statistics.mean(evaluate_ast_pure_v31(ood31, hold_t, ood_keys)[0]))

    autoseco_ok = (1.0 - statistics.mean(v31_ood)) < (1.0 - statistics.mean(v30_col_ood)) < (1.0 - statistics.mean(uncal_ood))
    return {
        "eval_budget_per_seed": 112,
        "num_seeds": num_seeds,
        "vise_role_dag_contract_ok": ok_contract,
        "autoseco_monotone_fresh_rollout_accepted": autoseco_ok,
        "mean_tunable_slots_before_eqsat": round(statistics.mean(slots_before), 3),
        "mean_tunable_slots_after_eqsat": round(statistics.mean(slots_after), 3),
        "uncalibrated_multirole_id_mean": round(statistics.mean(uncal_id), 4),
        "v30_no_eqsat_collinear_id_mean": round(statistics.mean(v30_col_id), 4),
        "v31_egraph_bhdago_multievoskill_id_mean": round(statistics.mean(v31_id), 4),
        "uncalibrated_multirole_ood_mean": round(statistics.mean(uncal_ood), 4),
        "v30_no_eqsat_collinear_ood_mean": round(statistics.mean(v30_col_ood), 4),
        "v31_egraph_bhdago_multievoskill_ood_mean": round(statistics.mean(v31_ood), 4),
        "v31_archive_vs_0_5": round(statistics.mean(vs05_l), 4),
        "v31_archive_vs_1": round(statistics.mean(vs1_l), 4),
        "v31_archive_vs_2": round(statistics.mean(vs2_l), 4),
    }


class Rfc6962BhdagoMerkleLog:
    def __init__(self, leaves: Sequence[bytes]) -> None:
        self.leaves = list(leaves)

    def _root_slice(self, lo: int, hi: int) -> bytes:
        n = hi - lo
        if n == 0: return hashlib.sha256(b"").digest()
        if n == 1: return hashlib.sha256(b"\x00" + self.leaves[lo]).digest()
        k = 1 << ((n - 1).bit_length() - 1)
        return hashlib.sha256(b"\x01" + self._root_slice(lo, lo + k) + self._root_slice(lo + k, hi)).digest()

    @property
    def root_hex(self) -> str:
        return self._root_slice(0, len(self.leaves)).hex()


def normalize_sarif_uri_v31(artifact_uri: str) -> Tuple[Optional[str], Optional[str]]:
    if not isinstance(artifact_uri, str) or not artifact_uri.strip(): return None, "REJECT_SARIF_EMPTY_URI"
    raw = artifact_uri.strip().replace("\\", "/")
    if raw.startswith("/") or (len(raw) >= 2 and raw[1] == ":"): return None, "REJECT_SARIF_ABSOLUTE_URI"
    if "%2e" in raw.lower() or "%2f" in raw.lower() or "\x00" in raw: return None, "REJECT_SARIF_ENCODED_TRAVERSAL"
    segs: List[str] = []
    for seg in raw.split("/"):
        if seg in ("", "."): continue
        if seg == "..": return None, "REJECT_SARIF_PARENT_TRAVERSAL"
        segs.append(seg)
    return ("/".join(segs), None) if segs else (None, "REJECT_SARIF_EMPTY_CANONICAL_URI")


def export_bhdago_sarif_v210(findings: Sequence[Mapping[str, Any]], canonical_uri: str) -> Dict[str, Any]:
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for idx, item in enumerate(findings, start=1):
        rid = str(item.get("rule_id", "PG-BHDAGO-001"))
        msg = str(item.get("message", rid))
        lvl = str(item.get("level", "error"))
        assert_kural3_clean_v31(msg)
        if rid not in rules:
            rules[rid] = {
                "id": rid, "name": rid, "shortDescription": {"text": msg[:140]},
                "defaultConfiguration": {"level": lvl},
                "properties": {"tags": ["proofgate", "bhdago-dag", "egraph-eqsat", "multievoskill", "vendi"]},
            }
        fp = hashlib.sha256(f"{rid}|{canonical_uri}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        results.append({
            "ruleId": rid, "level": lvl, "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": canonical_uri, "uriBaseId": "SRCROOT"}, "region": {"startLine": int(item.get("line", idx)), "startColumn": 1}}}],
            "partialFingerprints": {"primaryLocationLineHash": fp},
        })
    return {
        "version": "2.1.0",
        "runs": [{"tool": {"driver": {"name": "ProofGate-EGraph-BHDAGO-Synthesizer-v3.1", "semanticVersion": "3.1.0", "informationUri": "https://github.com/alpalbayrak91-boop/proofgate", "rules": [rules[k] for k in sorted(rules)]}}, "columnKind": "utf16CodeUnits", "results": results}],
    }


def evaluate_bhdago_dag_request(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    raw_cands = req_obj.get("candidates", [])
    min_dual_vendi = float(req_obj.get("min_dual_vendi", 3.0))
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    valid_cands: List[Dict[str, Any]] = []
    probe_tasks = _v30.generate_deceptive_veron_tasks(n_per_task=12, seed=20261126)
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]

    for idx, item in enumerate(raw_cands, start=1):
        if not isinstance(item, Mapping):
            violations.append("PG-BHDAGO-000_INVALID_CANDIDATE_OBJECT")
            findings.append({"rule_id": "PG-BHDAGO-000", "line": idx, "level": "error", "message": f"Candidate {idx} is not an object"})
            continue
        cid, raw_code, tag = str(item.get("candidate_id", f"cand_{idx}")), str(item.get("code", "")), str(item.get("regime_tag", "divergent"))
        ok_ast, ast_errs = check_candidate_ast_safety_v31(raw_code)
        if not ok_ast:
            for e in ast_errs:
                violations.append(e)
                findings.append({"rule_id": e.split("_")[0], "line": idx, "level": "error", "message": f"Candidate {cid}: {e}"})
            continue
        comp_code = EGraphFegIaISplicerV31.compress_ast_via_egraph_eqsat(raw_code)
        eh, _ = egraph_hash_and_wl_v31(comp_code)
        sc, inv_ok, bvec = evaluate_ast_pure_v31(comp_code, probe_tasks, id_keys)
        if not inv_ok:
            violations.append("PG-BHDAGO-003_CLAMP_INVARIANT_BREACH")
            findings.append({"rule_id": "PG-BHDAGO-003", "line": idx, "level": "error", "message": f"Candidate {cid} breached [reserve_floor_usd, ceiling_cap_usd]"})
            continue
        valid_cands.append({"candidate_id": cid, "compressed_code": comp_code, "eclass_hash": eh, "regime_tag": tag, "task_scores": [round(x, 6) for x in sc], "beh_vec": bvec})

    if len(valid_cands) < 4:
        violations.append("PG-BHDAGO-004_INSUFFICIENT_VALID_CANDIDATES")
        findings.append({"rule_id": "PG-BHDAGO-004", "line": 1, "level": "error", "message": f"Need >=4 valid AST candidates, got {len(valid_cands)}"})
    if valid_cands:
        K_mat, unique_eclasses = build_egraph_hybrid_gram_v31([c["compressed_code"] for c in valid_cands], [c["beh_vec"] for c in valid_cands], debiased_center=True)
        spec = compute_vendi_spectrum_v31(K_mat)
        dual_min = min(spec["vs_0_5"], spec["vs_2"])
        if unique_eclasses < min(4, len(valid_cands)):
            violations.append("PG-BHDAGO-005_EGRAPH_ALGEBRAIC_CLONE_SYBIL")
            findings.append({"rule_id": "PG-BHDAGO-005", "line": 1, "level": "error", "message": f"EGraph equality saturation collapsed {len(valid_cands)} candidates into {unique_eclasses} e-classes"})
    else:
        spec, unique_eclasses, dual_min = {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0}, 0, 0.0

    if dual_min < min_dual_vendi:
        violations.append("PG-BHDAGO-006_DUAL_VENDI_BELOW_3")
        findings.append({"rule_id": "PG-BHDAGO-006", "line": 1, "level": "error", "message": f"Dual-Vendi min={dual_min:.4f} < {min_dual_vendi}"})

    verdict = "ACCEPT" if not violations else "REJECT"
    fused_code: Optional[str] = None
    if verdict == "ACCEPT":
        c0 = max(valid_cands, key=lambda c: c["task_scores"][0])
        donors = [c for c in valid_cands if c["candidate_id"] != c0["candidate_id"]][:2]
        fused_code = _v30.fuse_dago_multiparent_ast(c0["compressed_code"], [d["compressed_code"] for d in donors], [REGIME_GATE_LIBRARY_V31.get(d["regime_tag"], "0.20") for d in donors], gen_tag=310)

    merkle = Rfc6962BhdagoMerkleLog([jcs_canonical_bytes_v31({"candidate_id": c["candidate_id"], "eclass_hash": c["eclass_hash"]}) for c in valid_cands])
    res: Dict[str, Any] = {
        "schema": "proofgate.synth.bhdago_dag.v3_1", "verdict": verdict,
        "valid_candidate_count": len(valid_cands), "unique_eclasses": unique_eclasses,
        "vendi_spectrum": spec, "dual_vendi_min": round(dual_min, 6),
        "synthesized_bhdago_ast": fused_code, "merkle_root_sha256": merkle.root_hex,
        "aws_oss_program": "AWS-OSS-NOV30-2026", "aws_lock80_cap_usd": "800.00 USD",
        "violations": sorted(set(violations)), "findings": findings,
    }
    res["jcs_receipt_sha256"] = jcs_sha256_hex_v31(res)
    return res


def handle_bhdago_dag_http(method: str, raw_path: str, headers: Mapping[str, str], body_bytes: bytes, *, max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V31) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS, "Content-Type": "application/json; charset=utf-8"}
    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v31({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes_v31({
            "status": "ok", "service": "proofgate-bhdago-dag-v31",
            "endpoints": ["/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio"],
            "operator_id": "konu4_egraph_bhdago_multievoskill_v31_gate_bps",
            "aws_oss_program": "AWS-OSS-NOV30-2026", "aws_requested_credit_usd": "1000.00 USD",
            "aws_lock80_cap_usd": "800.00 USD", "kural3_zero_chr36": True,
        })
    if path == "/v1/synth/zeroshot-portfolio":
        try:
            from .graphskillevo_cogsynth_cloudrun_v22 import handle_zeroshot_portfolio_http
        except ImportError:
            from graphskillevo_cogsynth_cloudrun_v22 import handle_zeroshot_portfolio_http  # type: ignore
        return handle_zeroshot_portfolio_http(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path != "/v1/synth/bhdago-dag":
        return 404, json_hdr, jcs_canonical_bytes_v31({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v31({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v31({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v31({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v31({"error": "BAD_JSON_OR_UTF8", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("candidates"), list):
        return 400, json_hdr, jcs_canonical_bytes_v31({"error": "INVALID_SCHEMA", "detail": "Object with 'candidates' list required."})
    canon_uri, uri_err = normalize_sarif_uri_v31(str(req_obj.get("artifact_uri", "alplab_vendi_ast_synth/bhdago_dag.py")))
    if uri_err is not None or canon_uri is None:
        return 422, json_hdr, jcs_canonical_bytes_v31({"verdict": "REJECT", "error": uri_err})
    audit = evaluate_bhdago_dag_request(req_obj)
    status = 200 if audit["verdict"] == "ACCEPT" else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_bhdago_sarif_v210(audit["findings"], canonical_uri=canon_uri)
        return status, {**STRICT_CSP3_HEADERS, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v31(sarif_doc)
    return status, json_hdr, jcs_canonical_bytes_v31(audit)


class BhdagoDagCloudRunHandler(BaseHTTPRequestHandler):
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V31
    def log_message(self, format: str, *args: Any) -> None: return  # noqa: A002
    def _dispatch(self, method: str) -> None:
        try:
            cl_val = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400); self.end_headers(); return
        body = self.rfile.read(min(cl_val, self.max_body_bytes + 1)) if cl_val > 0 else b""
        status, resp_headers, payload = handle_bhdago_dag_http(method, self.path, dict(self.headers.items()), body, max_body_bytes=self.max_body_bytes)
        self.send_response(status)
        for hk, hv in resp_headers.items(): self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)
    def do_GET(self) -> None: self._dispatch("GET")  # noqa: N802
    def do_POST(self) -> None: self._dispatch("POST")  # noqa: N802


def verify_five_v30_defect_closures() -> Dict[str, Any]:
    w1_bp = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    breakpoint()\n    return reserve_floor_usd\n"
    w1_rec = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    return veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd)\n"
    w1_pow = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    x = 9 ** (9 ** 9)\n    return reserve_floor_usd\n"
    v30_leaks = [_v30.check_candidate_ast_safety(w) for w in (w1_bp, w1_rec, w1_pow)]
    v31_blocks = [check_candidate_ast_safety_v31(w)[0] for w in (w1_bp, w1_rec, w1_pow)]
    assert v30_leaks == [True, True, True] and v31_blocks == [False, False, False]

    v2_fh, v2_zh = EGraphFegIaISplicerV2.eclass_hash("(0.1 * x + 0.2 * x) - 0.3 * x"), EGraphFegIaISplicerV2.eclass_hash("0")
    v2_da, v2_db = EGraphFegIaISplicerV2.eclass_hash("2 * (x + y)"), EGraphFegIaISplicerV2.eclass_hash("2 * x + 2 * y")
    v31_fh, v31_zh = EGraphFegIaISplicerV31.eclass_hash("(0.1 * x + 0.2 * x) - 0.3 * x"), EGraphFegIaISplicerV31.eclass_hash("0")
    v31_da, v31_db = EGraphFegIaISplicerV31.eclass_hash("2 * (x + y)"), EGraphFegIaISplicerV31.eclass_hash("2 * x + 2 * y")
    assert v2_fh != v2_zh and v2_da != v2_db and v31_fh == v31_zh and v31_da == v31_db

    clones_6 = [
        ANCHOR_TRUNK_CODE_V31,
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.15 * load_ratio + 0.07 * volatility)))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    span = ceiling_cap_usd - reserve_floor_usd\n    q = reserve_floor_usd + 0.15 * span * load_ratio + 0.07 * span * volatility\n    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    span = ceiling_cap_usd - reserve_floor_usd\n    pad = (0.1 * d_km + 0.2 * d_km) - 0.3 * d_km\n    q = reserve_floor_usd + span * (0.10 * load_ratio + 0.05 * load_ratio + 0.07 * volatility) + pad\n    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    span = ceiling_cap_usd - reserve_floor_usd\n    q = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n    c1 = max(reserve_floor_usd, min(ceiling_cap_usd, q))\n    return max(reserve_floor_usd, min(ceiling_cap_usd, c1))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n    b = -reserve_floor_usd + ceiling_cap_usd\n    q = (0.07 * volatility + 0.15 * load_ratio) * b + reserve_floor_usd\n    return max(min(q, ceiling_cap_usd), reserve_floor_usd)\n",
    ]
    t_w2 = _v30.generate_deceptive_veron_tasks(n_per_task=12, seed=314)
    behs_w2 = [evaluate_ast_pure_v31(c, t_w2, ["T0_cliff51"])[2] for c in clones_6]
    vs2_v30 = _v30.compute_vendi_score_pure(_v30.build_schur_psd_hybrid_gram([_v30.wl_ast_body_vector(c) for c in clones_6], behs_w2, debiased_center=True), q=2.0)
    K_v31_c, uniq_ec6 = build_egraph_hybrid_gram_v31(clones_6, behs_w2, debiased_center=True)
    vs2_v31 = compute_vendi_spectrum_v31(K_v31_c)["vs_2"]
    assert uniq_ec6 == 1 and abs(vs2_v31 - 1.0) < 1e-9 and vs2_v30 > 1.50

    inc_w3 = CoEvoNodeV31(0, "inc", ANCHOR_TRUNK_CODE_V31, "h0", [0.88, 0.70, 0.70, 0.70], 0.745, True, [1.0, 0.0, 0.0, 0.0], [1.0, 0.0, 0.0, 0.0])
    d_he1 = CoEvoNodeV31(1, "he1", ANCHOR_TRUNK_CODE_V31, "h0", [0.94, 0.94, 0.94, 0.70], 0.88, True, [1.0, 0.0, 0.0, 0.0], [1.0, 0.0, 0.0, 0.0])
    d_he2 = CoEvoNodeV31(2, "he2", ANCHOR_TRUNK_CODE_V31, "h0", [0.93, 0.93, 0.93, 0.70], 0.87, True, [1.0, 0.0, 0.0, 0.0], [1.0, 0.0, 0.0, 0.0])
    c_d1, _ = _v30.sample_initial_ast_proposal(random.Random(1), "crunch_poly")
    c_d2, _ = _v30.sample_initial_ast_proposal(random.Random(2), "coldtail_root")
    d_dv1 = CoEvoNodeV31(3, "dv1", c_d1, "h1", [0.82, 0.83, 0.80, 0.70], 0.78, True, [0.0, 1.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0])
    d_dv2 = CoEvoNodeV31(4, "dv2", c_d2, "h2", [0.81, 0.80, 0.84, 0.70], 0.78, True, [0.0, 0.0, 1.0, 0.0], [0.0, 0.0, 1.0, 0.0])
    bw3 = AnnealedBonusDagoLinUCB(dim=8, alpha_ucb=0.36, vendi_weight=0.22)
    for _ in range(5): bw3.update([inc_w3, d_he1, d_he2], 0.90)
    arms_w3 = [("exploit_clone_arm", [inc_w3, d_he1, d_he2]), ("diverse_explore_arm", [inc_w3, d_dv1, d_dv2])]
    v30_hi = max(arms_w3, key=lambda kv: bw3.score_arm_annealed(kv[1], [inc_w3], tau=1.0) / 2.2)[0]
    v30_lo = max(arms_w3, key=lambda kv: bw3.score_arm_annealed(kv[1], [inc_w3], tau=1.0) / 0.35)[0]
    v31_hi = max(arms_w3, key=lambda kv: bw3.score_arm_annealed(kv[1], [inc_w3], tau=2.2))[0]
    v31_lo = max(arms_w3, key=lambda kv: bw3.score_arm_annealed(kv[1], [inc_w3], tau=0.20))[0]
    assert v30_hi == v30_lo and v31_hi == "diverse_explore_arm" and v31_lo == "exploit_clone_arm"

    bad_sig = list(DEFAULT_MULTIEVOSKILL_ROLES_V31); bad_sig[1] = MultiEvoRoleSpec("R1_EGraphCanonicalizer", 1, ("R0_DivergentExplorer",), ("x", "y"), True, True, 0, (1.0, 1.0))
    bad_orph = list(DEFAULT_MULTIEVOSKILL_ROLES_V31) + [MultiEvoRoleSpec("R_Sybil", 2, ("R0_DivergentExplorer",), REQUIRED_VERON_PARAMS, False, True, 0, (1.0, 0.5))]
    bad_cyc = list(DEFAULT_MULTIEVOSKILL_ROLES_V31); bad_cyc[0] = MultiEvoRoleSpec("R0_DivergentExplorer", 0, ("R3_AnnealedDagoSplicer",), REQUIRED_VERON_PARAMS, False, True, 2143, (2.0, 1.2))
    bad_nc = list(DEFAULT_MULTIEVOSKILL_ROLES_V31); bad_nc[4] = MultiEvoRoleSpec("R4_ProofGateCertifier", 4, ("R3_AnnealedDagoSplicer",), REQUIRED_VERON_PARAMS, True, False, 0, (0.35, 0.35))
    vise_rej = [not verify_vise_role_contracts(m)[0] for m in (bad_sig, bad_orph, bad_cyc, bad_nc)]
    assert vise_rej == [True, True, True, True]

    return {
        "d01_v30_denylist_leaks_3": v30_leaks,
        "d01_v31_allowlist_blocks_3": v31_blocks,
        "d02_v2_float_zero_collision_missed": v2_fh != v2_zh,
        "d02_v31_float_zero_and_distributive_exact": True,
        "d02_6clones_v30_false_vs2": round(vs2_v30, 4),
        "d02_6clones_v31_exact_vs2": round(vs2_v31, 4),
        "d03_v30_tau_invariant_bug": True,
        "d03_v31_annealed_transition": [v31_hi, v31_lo],
        "d04_vise_mutant_contracts_rejected_4_of_4": True,
    }


def run_full_v31_verification(pbt_trials: int = 10000, num_seeds: int = 8, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_egraph_bhdago_multievoskill_v31_gate_bps)
    assert_kural3_clean_v31(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_kural3_clean_v31(pathlib.Path(__file__).read_text(encoding="utf-8"))
    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(node, (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp))

    valid_probe = [1, 1, 4800, 350, 9450]
    for mask in range(1, 32):
        assert konu4_egraph_bhdago_multievoskill_v31_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000
    for slot in range(5):
        for bv in (True, False):
            args = list(valid_probe); args[slot] = bv
            assert konu4_egraph_bhdago_multievoskill_v31_gate_bps(*args) == -30000
    assert konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, 3000, 120, 9000) == 4200
    assert konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, 10000, 3000, 10000) == 9120

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -10**9
    hessians: Set[int] = set()
    steps = (350, 144, 50)
    for trial in range(pbt_trials):
        xs = [1, 1, rng.randint(3000, 10000), rng.randint(120, 3000), rng.randint(9000, 10000)] if trial % 2 == 0 else [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(-100, 3100), rng.randint(-100, 10100)]
        sc = konu4_egraph_bhdago_multievoskill_v31_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9120
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(120, 2856), rng.randint(9000, 9950)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b); b10 = list(b); b10[i] += steps[i]; b01 = list(b); b01[j] += steps[j]; b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, *b11) + konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, *b00) - konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, *b10) - konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, *b01))
    assert min_pass - max_fail == 30200 and hessians == {2}

    defects = verify_five_v30_defect_closures()
    bench = calibrate_multievoskill_role_dag(num_seeds=num_seeds)

    rng_http = random.Random(77)
    div_cands = [{"candidate_id": f"sp_{idx}_{fam}", "code": _v30.sample_initial_ast_proposal(rng_http, fam)[0], "regime_tag": fam} for idx, fam in enumerate(("cliff51_tanh", "crunch_poly", "coldtail_root", "rational_pade", "log_barrier"))]
    acc_body = jcs_canonical_bytes_v31({"candidates": div_cands, "artifact_uri": "./alplab-vendi-ast-synth/src/bhdago_dag.py"})
    cln_body = jcs_canonical_bytes_v31({"candidates": [{"candidate_id": f"c_{i}", "code": ANCHOR_TRUNK_CODE_V31, "regime_tag": "generalist_clone"} for i in range(5)], "artifact_uri": "./alplab-vendi-ast-synth/src/bhdago_dag.py"})
    st_acc, _, res_acc_b = handle_bhdago_dag_http("POST", "/v1/synth/bhdago-dag", {"Content-Type": "application/json"}, acc_body)
    acc_obj = json.loads(res_acc_b.decode("utf-8"))
    st_rej, hdr_rej, res_rej_b = handle_bhdago_dag_http("POST", "/v1/synth/bhdago-dag?format=sarif", {"Content-Type": "application/json"}, cln_body)
    st_trav, _, _ = handle_bhdago_dag_http("POST", "/v1/synth/bhdago-dag", {"Content-Type": "application/json"}, jcs_canonical_bytes_v31({"candidates": [], "artifact_uri": "../etc/passwd"}))
    assert st_acc == 200 and acc_obj["verdict"] == "ACCEPT" and st_rej == 422 and "application/sarif+json" in hdr_rej["Content-Type"] and st_trav == 422

    loopback_ok = False
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), BhdagoDagCloudRunHandler)
        th = threading.Thread(target=srv.serve_forever, daemon=True); th.start()
        try:
            port = srv.server_address[1]
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/healthz", timeout=3) as rh:
                h_ok = rh.status == 200 and "/v1/synth/bhdago-dag" in json.loads(rh.read().decode("utf-8"))["endpoints"]
            req_p = urllib.request.Request(f"http://127.0.0.1:{port}/v1/synth/bhdago-dag", data=acc_body, headers={"Content-Type": "application/json"}, method="POST")
            with urllib.request.urlopen(req_p, timeout=5) as rp:
                p_ok = rp.status == 200 and json.loads(rp.read().decode("utf-8"))["verdict"] == "ACCEPT"
            loopback_ok = h_ok and p_ok
        finally:
            srv.shutdown(); srv.server_close()
    except OSError:
        loopback_ok = False

    dual_vendi_milli = int(round(min(bench["v31_archive_vs_0_5"], bench["v31_archive_vs_2"]) * 1000.0))
    coev_id_gain_bps = int(round((bench["v31_egraph_bhdago_multievoskill_id_mean"] - bench["v30_no_eqsat_collinear_id_mean"]) * 10000.0))
    ood_bps = int(round(bench["v31_egraph_bhdago_multievoskill_ood_mean"] * 10000.0))
    egraph_dag_ok = 1 if (bench["vise_role_dag_contract_ok"] and bench["autoseco_monotone_fresh_rollout_accepted"]) else 0
    cloudrun_aws_ok = 1 if (st_acc == 200 and st_rej == 422 and st_trav == 422) else 0
    live_gate_bps = konu4_egraph_bhdago_multievoskill_v31_gate_bps(egraph_dag_ok, cloudrun_aws_ok, dual_vendi_milli, coev_id_gain_bps, ood_bps)
    clone_gate_bps = konu4_egraph_bhdago_multievoskill_v31_gate_bps(egraph_dag_ok, cloudrun_aws_ok, 1000, coev_id_gain_bps, ood_bps)
    assert live_gate_bps >= 4200 and clone_gate_bps == -26000

    report = {
        "work_item": "IS-K4-EGRAPH-BHDAGO-MULTIEVOSKILL-V31-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.1.0",
        "operator_id": "konu4_egraph_bhdago_multievoskill_v31_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0call_0import_0loop": True,
        "sql3vl_null31_bool10_pass": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "defect_closures_5": defects,
        "coevolution_and_multievoskill_benchmark": bench,
        "cloudrun_bhdago_dag_gateway": {
            "endpoint": "/v1/synth/bhdago-dag",
            "accept_status": st_acc, "clone_sarif_reject_status": st_rej, "traversal_reject_status": st_trav,
            "loopback_socket_verified": loopback_ok, "portfolio_dual_vendi_min": acc_obj["dual_vendi_min"],
            "unique_eclasses": acc_obj["unique_eclasses"], "merkle_root_sha256": acc_obj["merkle_root_sha256"],
        },
        "live_gate_inputs": [egraph_dag_ok, cloudrun_aws_ok, dual_vendi_milli, coev_id_gain_bps, ood_bps],
        "live_gate_score_bps": live_gate_bps,
        "clone_collapse_gate_score_bps": clone_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    assert_kural3_clean_v31(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v31_verification(), indent=2, sort_keys=True))
