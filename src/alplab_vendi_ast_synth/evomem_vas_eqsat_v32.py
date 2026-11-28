#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (github.com/alpalbayrak91-boop)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.2.0: EvoMem-GabaReplay Cross-Episode AST Co-Evolution,
Exact-Rational Hash-Consed DAG EqSat, Leave-One-Out Vendi Anomaly Score (VAS_2) Sybil Gate,
and ProofGate Cloud Run (/v1/synth/evomem-vas-dag) OASIS SARIF v2.1.0 Unified Showcase.

Work Item: IS-K4-EVOMEM-VAS-EXACTRAT-EQSAT-V32-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-BF595DAC, BLG-81F11F44, BLG-DC5842AF, V15-TUR-20261126203910-D70269
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from collections import Counter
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
    from ._evomem_vas_core_v32 import (
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        ExactRatEqSatSplicerV32,
        PureASTBoundedEvaluatorV32,
        REGIME_GATE_LIBRARY_V32,
        REQUIRED_VERON_PARAMS_V32,
        STRICT_CSP3_HEADERS_V32,
        ThreadSafeBoundedLRU,
        assert_kural3_clean_v32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        compute_task_dict_digest_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
        konu4_evomem_vas_exactrat_v32_gate_bps,
    )
    from . import bh_dago_gigaevo_ast_dag as _v30
    from . import egraph_bhdago_multievoskill_v31 as _v31
except ImportError:
    _here = str(pathlib.Path(__file__).resolve().parent)
    if _here not in sys.path:
        sys.path.insert(0, _here)
    from _evomem_vas_core_v32 import (  # type: ignore
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        ExactRatEqSatSplicerV32,
        PureASTBoundedEvaluatorV32,
        REGIME_GATE_LIBRARY_V32,
        REQUIRED_VERON_PARAMS_V32,
        STRICT_CSP3_HEADERS_V32,
        ThreadSafeBoundedLRU,
        assert_kural3_clean_v32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        compute_task_dict_digest_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
        konu4_evomem_vas_exactrat_v32_gate_bps,
    )
    import bh_dago_gigaevo_ast_dag as _v30  # type: ignore
    import egraph_bhdago_multievoskill_v31 as _v31  # type: ignore


_EGRAPH_WL_LRU_V32 = ThreadSafeBoundedLRU(maxsize=2048)
_EVAL_RESULT_LRU_V32 = ThreadSafeBoundedLRU(maxsize=4096)


def exactrat_hash_and_wl_v32(source_code: str, dim: int = 96) -> Tuple[str, List[float]]:
    cached = _EGRAPH_WL_LRU_V32.get(source_code)
    if cached is not None:
        return cached[0], list(cached[1])
    try:
        eg, root_id = ExactRatEqSatSplicerV32.build_egraph_root(source_code)
        eh = eg.hashes[root_id]
        feats = eg.reachable_wl_features(root_id, k_depth=2)
    except Exception:
        eh = hashlib.sha256(source_code.encode("utf-8")).hexdigest()[:16]
        feats = {f"RAW:{ln.strip()}": 1.0 for ln in source_code.splitlines() if ln.strip()}
    vec = [0.0] * dim
    for k, w in feats.items():
        h = int.from_bytes(hashlib.blake2b(k.encode("utf-8"), digest_size=8).digest(), "little")
        vec[h % dim] += (1.0 if ((h >> 63) & 1) == 0 else -1.0) * w
    nrm = math.sqrt(sum(x * x for x in vec))
    out_v = [x / nrm for x in vec] if nrm > 1e-12 else ([1.0] + [0.0] * (dim - 1))
    _EGRAPH_WL_LRU_V32.put(source_code, (eh, out_v))
    return eh, list(out_v)


def build_exactrat_hybrid_gram_v32(
    codes: Sequence[str],
    beh_vecs: Sequence[Sequence[float]],
    beta_egraph: float = 0.58,
    debiased_center: bool = True,
) -> Tuple[List[List[float]], List[str], int]:
    n = len(codes)
    if n == 0:
        return [], [], 0
    pairs = [exactrat_hash_and_wl_v32(c) for c in codes]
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
            if ehashes[i] == ehashes[j]:
                ca_sq = 1.0
            else:
                dot_a = max(-1.0, min(1.0, sum(a_use[i][m] * a_use[j][m] for m in range(len(a_use[i])))))
                ca_sq = dot_a * dot_a
            dot_b = max(-1.0, min(1.0, sum(b_use[i][m] * b_use[j][m] for m in range(len(b_use[i])))))
            K[i][j] = K[j][i] = beta_egraph * ca_sq + (1.0 - beta_egraph) * (dot_b * dot_b)
    return K, ehashes, unique_eclasses


def compute_leave_one_out_vas_v32(
    K: Sequence[Sequence[float]],
    ehashes: Sequence[str],
    qualities: Optional[Sequence[float]] = None,
) -> Dict[str, Any]:
    n = len(K)
    spec = _v31.compute_vendi_spectrum_v31(K)
    vs2_full = spec["vs_2"]
    mean_q = (sum(qualities) / float(len(qualities))) if qualities else 1.0
    qvs2 = round(mean_q * vs2_full, 6)
    counts = Counter(ehashes)
    if n <= 1:
        return {
            "spectrum": spec, "qvs_2": qvs2, "loo_vs2": [0.0] * n,
            "vas_2": [round(vs2_full, 6)] * n, "min_vas_2": round(vs2_full, 6),
            "eclass_multiplicity": [counts[h] for h in ehashes],
            "sybil_indices": [], "uniqueness_ratio": 1.0 if n == 1 else 0.0,
        }
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    loo_vs2: List[float] = []
    vas_2: List[float] = []
    sybil_indices: List[int] = []
    for i in range(n):
        row_sq = sum(float(K[i][j]) * float(K[i][j]) for j in range(n))
        diag_sq = float(K[i][i]) * float(K[i][i])
        rem_frob = max(1e-12, frob_sq - 2.0 * row_sq + diag_sq)
        vs2_minus_i = float((n - 1) * (n - 1)) / rem_frob
        delta_i = vs2_full - vs2_minus_i
        loo_vs2.append(round(vs2_minus_i, 6))
        vas_2.append(round(delta_i, 6))
        if counts[ehashes[i]] > 1 or delta_i < -0.02:
            sybil_indices.append(i)
    return {
        "spectrum": spec, "qvs_2": qvs2, "loo_vs2": loo_vs2, "vas_2": vas_2,
        "min_vas_2": round(min(vas_2), 6), "eclass_multiplicity": [counts[h] for h in ehashes],
        "sybil_indices": sybil_indices, "uniqueness_ratio": round(len(counts) / float(n), 6),
    }


def evaluate_ast_pure_v32(
    code: str,
    task_dict: Mapping[str, Sequence[Mapping[str, float]]],
    task_keys: Sequence[str],
    *,
    dataset_digest: Optional[str] = None,
) -> Tuple[List[float], bool, List[float]]:
    ds_hash = dataset_digest if dataset_digest is not None else compute_task_dict_digest_v32(task_dict, task_keys)
    ckey = (code, ds_hash, tuple(task_keys))
    cached = _EVAL_RESULT_LRU_V32.get(ckey)
    if cached is not None:
        return list(cached[0]), cached[1], list(cached[2])
    fn = compile_pure_veron_fn_v32(code)
    if fn is None:
        return [0.0] * len(task_keys), False, [0.0] * 16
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
                _EVAL_RESULT_LRU_V32.put(ckey, ([0.0] * len(task_keys), False, [0.0] * 16))
                return [0.0] * len(task_keys), False, [0.0] * 16
            if not math.isfinite(val) or val < ep["rf"] - 1e-6 or val > ep["cc"] + 1e-6:
                inv_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            errs.append(abs(val - ep["eq"]) / span)
            if idx < 6:
                beh_probe.append((val - ep["rf"]) / span)
        sc = max(0.0, 1.0 - 2.45 * (sum(errs) / float(len(errs))))
        scores.append(sc * (1.0 if inv_ok else 0.20))
    try:
        q50 = float(fn(50.0, 0.72, 0.55, 0.30, 40.0, 75.0))
        q51 = float(fn(51.0, 0.72, 0.55, 0.30, 40.0, 75.0))
        if abs(q51 - q50) > 0.35 * (75.0 - 40.0):
            inv_ok = False
    except Exception:
        inv_ok = False
    nrm = math.sqrt(sum(x * x for x in beh_probe))
    beh_vec = [x / nrm for x in beh_probe] if nrm > 1e-12 else [1.0 / math.sqrt(max(len(beh_probe), 1))] * max(len(beh_probe), 1)
    _EVAL_RESULT_LRU_V32.put(ckey, (list(scores), inv_ok, list(beh_vec)))
    return scores, inv_ok, beh_vec


@dataclass
class EvoMemGabaReplayBankV32:
    dim: int = 32
    lam_reg: float = 1.0
    shrinkage_gamma: float = 0.82
    alpha_ucb: float = 0.34
    vendi_weight: float = 0.20

    def __post_init__(self) -> None:
        self.a_diag: List[float] = [self.lam_reg] * self.dim
        self.b_vec: List[float] = [0.0] * self.dim
        self.triad_bonus: Dict[Tuple[str, str, str], float] = {}
        self.triad_counts: Dict[Tuple[str, str, str], int] = {}
        self.gaba_dead_eclasses: Set[str] = set()
        self.total_cycling_skips: int = 0
        self.episodes_transferred: int = 0

    def begin_new_episode(self) -> None:
        if self.episodes_transferred > 0:
            for i in range(self.dim):
                self.a_diag[i] = self.lam_reg + self.shrinkage_gamma * (self.a_diag[i] - self.lam_reg)
                self.b_vec[i] = self.shrinkage_gamma * self.b_vec[i]
        self.episodes_transferred += 1

    @staticmethod
    def _triad_key(inc_tag: str, d1_tag: str, d2_tag: str) -> Tuple[str, str, str]:
        a, b = (d1_tag, d2_tag) if d1_tag <= d2_tag else (d2_tag, d1_tag)
        return (inc_tag, a, b)

    def arm_feature(self, parents: Sequence[_v31.CoEvoNodeV31]) -> List[float]:
        return _v31.AnnealedBonusDagoLinUCB.arm_feature(parents, self.dim)

    def score_arm_evomem(
        self,
        parents: Sequence[_v31.CoEvoNodeV31],
        archive_nodes: Sequence[_v31.CoEvoNodeV31],
        tau: float = 1.0,
    ) -> float:
        if len({p.eclass_hash for p in parents}) < len(parents):
            return -1e6
        if any(p.eclass_hash in self.gaba_dead_eclasses for p in parents):
            return -1e6
        z = self.arm_feature(parents)
        if parents and len(parents[0].task_scores) >= 4:
            parent_prior = sum(max(p.task_scores[j] for p in parents) for j in range(3)) / 3.0
        else:
            parent_prior = sum(p.specialist_peak for p in parents) / float(max(len(parents), 1))
        lin_pred = sum((self.b_vec[i] / self.a_diag[i]) * z[i] for i in range(self.dim))
        tkey = self._triad_key(parents[0].origin_tag, parents[1].origin_tag, parents[2].origin_tag)
        triad_adv = self.triad_bonus.get(tkey, 0.0)
        exploit_mean = 0.82 * parent_prior + lin_pred + 0.12 * triad_adv
        unc = math.sqrt(sum((z[i] * z[i]) / self.a_diag[i] for i in range(self.dim)))
        k_arm, ehs, _ = build_exactrat_hybrid_gram_v32([p.code for p in parents], [p.beh_vec for p in parents], debiased_center=False)
        vas_arm = compute_leave_one_out_vas_v32(k_arm, ehs)
        arm_vs2 = vas_arm["spectrum"]["vs_2"] / float(max(len(parents), 1))
        min_vas_norm = max(0.0, vas_arm["min_vas_2"])
        if archive_nodes and self.vendi_weight > 0.0:
            mean_ast = [sum(p.ast_vec[d] for p in parents) / float(len(parents)) for d in range(len(parents[0].ast_vec))]
            max_sim = max(sum(mean_ast[d] * a.ast_vec[d] for d in range(len(mean_ast))) ** 2 for a in archive_nodes)
            novelty = max(0.0, 1.0 - max_sim)
        else:
            novelty = 0.0
        explore_bonus = self.alpha_ucb * unc + self.vendi_weight * (0.50 * arm_vs2 + 0.25 * min_vas_norm + 0.25 * novelty)
        return exploit_mean + max(0.05, float(tau)) * explore_bonus

    def record_outcome(
        self,
        parents: Sequence[_v31.CoEvoNodeV31],
        reward: float,
        baseline_score: float,
        fused_eclass: str,
        inv_ok: bool,
    ) -> None:
        if not inv_ok:
            self.gaba_dead_eclasses.add(fused_eclass)
            return
        z = self.arm_feature(parents)
        for i in range(self.dim):
            self.a_diag[i] += z[i] * z[i]
            self.b_vec[i] += reward * z[i]
        gain = reward - baseline_score
        tkey = self._triad_key(parents[0].origin_tag, parents[1].origin_tag, parents[2].origin_tag)
        n_prev = self.triad_counts.get(tkey, 0)
        prev_b = self.triad_bonus.get(tkey, 0.0)
        self.triad_counts[tkey] = n_prev + 1
        self.triad_bonus[tkey] = (prev_b * n_prev + gain) / float(n_prev + 1)
        if gain < -0.10:
            self.gaba_dead_eclasses.add(fused_eclass)


def fuse_calibrated_regime_ast_v32(
    incumbent_code: str,
    donor_codes: Sequence[str],
    donor_tags: Sequence[str],
    gate_scales: Optional[Sequence[float]] = None,
    gen_tag: int = 320,
) -> str:
    calibrated_gates: Dict[str, str] = {
        "cliff51_tanh": "1.0 if d_km <= 88.0 else 0.0",
        "crunch_poly": "1.0 if load_ratio > 0.70 else 0.0",
        "coldtail_root": "1.0 if urgency > 0.65 else 0.0",
        "backhaul_inv": "0.0",
        "rational_pade": "0.20 if (load_ratio > 0.78 and urgency > 0.72) else 0.0",
        "log_barrier": "0.18 if (load_ratio > 0.80 and urgency > 0.74) else 0.0",
        "piecewise_hinge": "0.20 if (load_ratio + urgency > 1.40) else 0.0",
        "generalist_clone": "0.0",
    }
    scales = list(gate_scales) if gate_scales is not None else [1.0] * len(donor_codes)
    exprs = [
        (
            calibrated_gates.get(tag, REGIME_GATE_LIBRARY_V32.get(tag, "0.0"))
            if abs(float(sc) - 1.0) < 1e-6
            else f"{round(float(sc), 4)} * ({calibrated_gates.get(tag, REGIME_GATE_LIBRARY_V32.get(tag, '0.0'))})"
        )
        for tag, sc in zip(donor_tags, scales)
    ]
    return _v30.fuse_dago_multiparent_ast(
        incumbent_code, donor_codes, exprs, anchor_code=ANCHOR_TRUNK_CODE_V32, gen_tag=gen_tag
    )


def run_evomem_vas_v32_benchmark(num_seeds: int = 8) -> Dict[str, Any]:
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    ood_keys = ["OOD1_anatolia1200", "OOD2_spotburst51", "OOD3_triple_regime"]
    specialist_modes = ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv"]
    all_8_modes = [
        "cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv",
        "rational_pade", "log_barrier", "piecewise_hinge", "generalist_clone",
    ]
    v31_base = _v31.calibrate_multievoskill_role_dag(num_seeds=num_seeds)
    evomem_bank = EvoMemGabaReplayBankV32(dim=32, shrinkage_gamma=0.82, alpha_ucb=0.34, vendi_weight=0.20)
    v32_id_list, v32_ood_list = [], []
    v32_vs05_l, v32_vs1_l, v32_vs2_l, v32_qvs2_l, v32_min_vas2_l = [], [], [], [], []
    evals_per_seed: List[int] = []

    for s_idx in range(num_seeds):
        evomem_bank.begin_new_episode()
        train_t = _v30.generate_deceptive_veron_tasks(n_per_task=36, seed=6100 + s_idx)
        hold_t = _v30.generate_deceptive_veron_tasks(n_per_task=36, seed=9600 + s_idx)
        tr_digest = compute_task_dict_digest_v32(train_t, id_keys)
        ho_id_digests = [compute_task_dict_digest_v32(hold_t, [k]) for k in id_keys]
        ho_ood_digest = compute_task_dict_digest_v32(hold_t, ood_keys)
        rng = random.Random(8100 + s_idx)
        eval_budget_used = 0
        visited_eclasses: Dict[str, Tuple[List[float], bool, List[float]]] = {}

        def _counted_train_eval(src_code: str) -> Tuple[List[float], bool, List[float]]:
            nonlocal eval_budget_used
            eh_c, _ = exactrat_hash_and_wl_v32(src_code)
            if eh_c in visited_eclasses:
                evomem_bank.total_cycling_skips += 1
                prev = visited_eclasses[eh_c]
                return list(prev[0]), prev[1], list(prev[2])
            eval_budget_used += 1
            res = evaluate_ast_pure_v32(src_code, train_t, id_keys, dataset_digest=tr_digest)
            visited_eclasses[eh_c] = res
            return res

        seeds_raw = [_v31.sample_collinear_deceptive_proposal_v31(rng, all_8_modes[ev % 8]) for ev in range(24)]
        nodes_32: List[_v31.CoEvoNodeV31] = []
        for i_s, (r_src, tag) in enumerate(seeds_raw):
            c_src = ExactRatEqSatSplicerV32.compress_ast_via_exactrat_eqsat(r_src)
            eh, av = exactrat_hash_and_wl_v32(c_src)
            if eh in visited_eclasses or eh in evomem_bank.gaba_dead_eclasses:
                alt_s, tag = _v30.sample_initial_ast_proposal(rng, all_8_modes[(i_s + 3) % 7])
                c_src = ExactRatEqSatSplicerV32.compress_ast_via_exactrat_eqsat(alt_s)
                eh, av = exactrat_hash_and_wl_v32(c_src)
            sc, ok, bv = _counted_train_eval(c_src)
            nodes_32.append(_v31.CoEvoNodeV31(len(nodes_32), f"s32_{i_s}", c_src, eh, sc, statistics.mean(sc), ok, av, bv, origin_tag=tag))

        champs_32: List[_v31.CoEvoNodeV31] = []
        for k_idx in range(4):
            fc = [n for n in nodes_32 if n.origin_tag == specialist_modes[k_idx]]
            inc = max(fc or nodes_32, key=lambda n: n.task_scores[k_idx])
            target_cap = eval_budget_used + (19 if k_idx < 3 else 15)
            stag = 0
            guard_iters = 0
            while eval_budget_used < target_cap and guard_iters < 30:
                guard_iters += 1
                if stag == 0:
                    cb = inc.code
                else:
                    cb = _v30.perturb_ast_scheduled(inc.code, stag, rng, pin_anchor_trunk=True)
                    eh_try, _ = exactrat_hash_and_wl_v32(cb)
                    if eh_try in visited_eclasses:
                        evomem_bank.total_cycling_skips += 1
                        cb = _v30.perturb_ast_scheduled(inc.code, stag + 2, rng, pin_anchor_trunk=True)
                rem = min(8, target_cap - eval_budget_used)
                if rem <= 0:
                    break
                local_map: Dict[str, Tuple[List[float], bool, List[float]]] = {}

                def _e32(cs: str, kk: int = k_idx) -> Tuple[float, bool]:
                    r = _counted_train_eval(cs)
                    local_map[cs] = r
                    return r[0][kk], r[1]

                pc, ps, pok, _ = _v30.improve_ast_local_polish(cb, _e32, max_evals=rem, pin_anchor_trunk=True)
                if pok and ps > inc.task_scores[k_idx] + 1e-9 and pc in local_map:
                    fsc, fok, fbv = local_map[pc]
                    eh_p, av_p = exactrat_hash_and_wl_v32(pc)
                    inc = _v31.CoEvoNodeV31(
                        len(nodes_32), f"p32_{k_idx}_{guard_iters}", pc, eh_p, fsc, statistics.mean(fsc), fok, av_p, fbv, (inc.node_idx,), origin_tag=inc.origin_tag
                    )
                    nodes_32.append(inc)
                    stag = 0
                else:
                    stag += 1
            champs_32.append(inc)

        best_fam: Dict[str, _v31.CoEvoNodeV31] = {}
        seen_arch_eh: Set[str] = set()
        for k_idx in range(4):
            best_fam[champs_32[k_idx].origin_tag] = champs_32[k_idx]
            seen_arch_eh.add(champs_32[k_idx].eclass_hash)
        for nd in sorted(nodes_32, key=lambda x: x.shared_score, reverse=True):
            if nd.origin_tag not in best_fam and nd.eclass_hash not in seen_arch_eh:
                best_fam[nd.origin_tag] = nd
                seen_arch_eh.add(nd.eclass_hash)
        arch32 = list(best_fam.values())[:8]
        K32, ehs32, _ = build_exactrat_hybrid_gram_v32([x.code for x in arch32], [x.beh_vec for x in arch32], debiased_center=True)
        vas_rep = compute_leave_one_out_vas_v32(K32, ehs32, qualities=[x.specialist_peak for x in arch32])
        v32_vs05_l.append(vas_rep["spectrum"]["vs_0_5"])
        v32_vs1_l.append(vas_rep["spectrum"]["vs_1"])
        v32_vs2_l.append(vas_rep["spectrum"]["vs_2"])
        v32_qvs2_l.append(vas_rep["qvs_2"])
        v32_min_vas2_l.append(vas_rep["min_vas_2"])

        adapted_32: List[_v31.CoEvoNodeV31] = []
        for k_idx in range(4):
            l_inc = champs_32[k_idx]
            cur_b = l_inc
            compat = [
                p for p in arch32
                if p.eclass_hash != l_inc.eclass_hash
                and p.origin_tag != l_inc.origin_tag
                and ((k_idx == 3 and p.origin_tag == "backhaul_inv") or (k_idx != 3 and p.origin_tag != "backhaul_inv"))
            ]
            pairs = [
                (compat[i1], compat[i2])
                for i1 in range(len(compat))
                for i2 in range(i1 + 1, len(compat))
                if compat[i1].eclass_hash != compat[i2].eclass_hash
            ]
            for fs_i in range(4 if k_idx < 3 else 1):
                if eval_budget_used >= 110 or not pairs:
                    break
                tau = _v30.dago_annealed_temperature(fs_i, 4, t_start=1.8, t_end=0.25)
                p1, p2 = max(pairs, key=lambda pr: evomem_bank.score_arm_evomem([l_inc, pr[0], pr[1]], arch32, tau=tau))
                pairs.remove((p1, p2))
                f_src = fuse_calibrated_regime_ast_v32(
                    l_inc.code, [p1.code, p2.code], [p1.origin_tag, p2.origin_tag], gen_tag=2200 + k_idx * 10 + fs_i
                )
                sc, ok, bv = _counted_train_eval(f_src)
                eh_f, av_f = exactrat_hash_and_wl_v32(f_src)
                evomem_bank.record_outcome([l_inc, p1, p2], sc[k_idx], l_inc.task_scores[k_idx], eh_f, ok)
                if ok and sc[k_idx] >= cur_b.task_scores[k_idx]:
                    cur_b = _v31.CoEvoNodeV31(len(nodes_32), f"f32_{k_idx}_{fs_i}", f_src, eh_f, sc, statistics.mean(sc), ok, av_f, bv)
            adapted_32.append(cur_b)

        best_ood_src = fuse_calibrated_regime_ast_v32(
            champs_32[0].code, [champs_32[1].code, champs_32[2].code],
            ["crunch_poly", "coldtail_root"], gate_scales=(1.0, 1.0), gen_tag=2400 + s_idx * 10,
        )
        best_ood_train = -1.0
        for g_idx, g_pair in enumerate(((1.0, 1.0), (0.94, 0.96), (1.05, 1.02), (0.88, 0.92))):
            if eval_budget_used >= 112:
                break
            cand_ood = fuse_calibrated_regime_ast_v32(
                champs_32[0].code, [champs_32[1].code, champs_32[2].code],
                ["crunch_poly", "coldtail_root"], gate_scales=g_pair, gen_tag=2400 + s_idx * 10 + g_idx,
            )
            sc_o, ok_o, _ = _counted_train_eval(cand_ood)
            joint_sc = (sc_o[0] + sc_o[1] + sc_o[2]) / 3.0
            if ok_o and joint_sc > best_ood_train:
                best_ood_train = joint_sc
                best_ood_src = cand_ood

        evals_per_seed.append(eval_budget_used)
        v32_id_list.append(
            statistics.mean(
                evaluate_ast_pure_v32(adapted_32[k].code, hold_t, [id_keys[k]], dataset_digest=ho_id_digests[k])[0][0]
                for k in range(4)
            )
        )
        v32_ood_list.append(
            statistics.mean(evaluate_ast_pure_v32(best_ood_src, hold_t, ood_keys, dataset_digest=ho_ood_digest)[0])
        )

    assert max(evals_per_seed) <= 112
    return {
        "eval_budget_cap": 112,
        "max_evals_used_v32": max(evals_per_seed),
        "mean_evals_used_v32": round(statistics.mean(evals_per_seed), 2),
        "evoreplay_cycling_skips_total": evomem_bank.total_cycling_skips,
        "evomem_episodes_transferred": evomem_bank.episodes_transferred,
        "uncalibrated_multirole_id_mean": v31_base["uncalibrated_multirole_id_mean"],
        "v30_no_eqsat_collinear_id_mean": v31_base["v30_no_eqsat_collinear_id_mean"],
        "v31_coldstart_id_mean": v31_base["v31_egraph_bhdago_multievoskill_id_mean"],
        "v32_evomem_vas_exactrat_id_mean": round(statistics.mean(v32_id_list), 4),
        "uncalibrated_multirole_ood_mean": v31_base["uncalibrated_multirole_ood_mean"],
        "v30_no_eqsat_collinear_ood_mean": v31_base["v30_no_eqsat_collinear_ood_mean"],
        "v31_coldstart_ood_mean": v31_base["v31_egraph_bhdago_multievoskill_ood_mean"],
        "v32_evomem_vas_exactrat_ood_mean": round(statistics.mean(v32_ood_list), 4),
        "v32_archive_vs_0_5": round(statistics.mean(v32_vs05_l), 4),
        "v32_archive_vs_1": round(statistics.mean(v32_vs1_l), 4),
        "v32_archive_vs_2": round(statistics.mean(v32_vs2_l), 4),
        "v32_archive_qvs_2": round(statistics.mean(v32_qvs2_l), 4),
        "v32_archive_min_vas_2": round(statistics.mean(v32_min_vas2_l), 4),
    }


def export_evomem_vas_sarif_v210(
    findings: Sequence[Mapping[str, Any]],
    canonical_uri: str,
    run_id: str = "proofgate-evomem-vas-v32",
) -> Dict[str, Any]:
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for idx, item in enumerate(findings, start=1):
        rid = str(item.get("rule_id", "PG-VAS-001"))
        msg = str(item.get("message", rid))
        lvl = str(item.get("level", "error"))
        sev = str(item.get("security_severity", "8.5" if lvl == "error" else "5.0"))
        assert_kural3_clean_v32(msg)
        if rid not in rules:
            rules[rid] = {
                "id": rid, "name": rid, "shortDescription": {"text": msg[:140]},
                "help": {
                    "text": f"ProofGate EvoMem-VAS v3.2.0 deterministic verification rule {rid}.",
                    "markdown": f"**{rid}**: ProofGate EvoMem-VAS v3.2.0 deterministic AST, EqSat, and Vendi Anomaly Sybil check.",
                },
                "defaultConfiguration": {"level": lvl},
                "properties": {
                    "security-severity": sev,
                    "tags": ["security", "proofgate", "evomem-vas", "exactrat-eqsat", "vendi-anomaly-score"],
                },
            }
        fp = hashlib.sha256(f"{rid}|{canonical_uri}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        results.append({
            "ruleId": rid, "level": lvl, "message": {"text": msg},
            "locations": [{"physicalLocation": {"artifactLocation": {"uri": canonical_uri, "uriBaseId": "SRCROOT"}, "region": {"startLine": int(item.get("line", idx)), "startColumn": 1}}}],
            "partialFingerprints": {"primaryLocationLineHash": fp},
        })
    return {
        "version": "2.1.0",
        "runs": [{
            "automationDetails": {"id": f"{run_id}/sarif-v2.1.0"},
            "tool": {"driver": {"name": "ProofGate-EvoMem-VAS-Synthesizer-v3.2", "semanticVersion": "3.2.0", "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth", "rules": [rules[k] for k in sorted(rules)]}},
            "invocations": [{"executionSuccessful": True}],
            "columnKind": "utf16CodeUnits",
            "results": results,
        }],
    }


def evaluate_evomem_vas_dag_request(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    raw_cands = req_obj.get("candidates", [])
    min_dual_vendi = float(req_obj.get("min_dual_vendi", 3.0))
    min_uniq_ratio = float(req_obj.get("min_uniqueness_ratio", 0.80))
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    valid_cands: List[Dict[str, Any]] = []
    probe_tasks = _v30.generate_deceptive_veron_tasks(n_per_task=12, seed=20261126)
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    probe_digest = compute_task_dict_digest_v32(probe_tasks, id_keys)

    for idx, item in enumerate(raw_cands, start=1):
        if not isinstance(item, Mapping):
            violations.append("PG-VAS-000_INVALID_CANDIDATE_OBJECT")
            findings.append({"rule_id": "PG-VAS-000", "line": idx, "level": "error", "message": f"Candidate {idx} is not an object"})
            continue
        cid, raw_code, tag = str(item.get("candidate_id", f"cand_{idx}")), str(item.get("code", "")), str(item.get("regime_tag", "divergent"))
        ok_ast, ast_errs = check_candidate_ast_safety_v32(raw_code)
        if not ok_ast:
            for e in ast_errs:
                violations.append(e)
                findings.append({"rule_id": e.split("_")[0], "line": idx, "level": "error", "message": f"Candidate {cid}: {e}"})
            continue
        try:
            comp_code = ExactRatEqSatSplicerV32.compress_ast_via_exactrat_eqsat(raw_code)
            eh, _ = exactrat_hash_and_wl_v32(comp_code)
        except ValueError as exc:
            violations.append("PG-VAS-001_DAG_ENODE_BUDGET_EXCEEDED")
            findings.append({"rule_id": "PG-VAS-001", "line": idx, "level": "error", "message": f"Candidate {cid}: {exc}"})
            continue
        sc, inv_ok, bvec = evaluate_ast_pure_v32(comp_code, probe_tasks, id_keys, dataset_digest=probe_digest)
        if not inv_ok:
            violations.append("PG-VAS-003_CLAMP_OR_MAGNITUDE_BREACH")
            findings.append({"rule_id": "PG-VAS-003", "line": idx, "level": "error", "message": f"Candidate {cid} breached Veron clamp, continuity, or magnitude guard"})
            continue
        valid_cands.append({
            "candidate_id": cid, "compressed_code": comp_code, "eclass_hash": eh, "regime_tag": tag,
            "task_scores": [round(x, 6) for x in sc], "quality": round(0.45 * statistics.mean(sc) + 0.55 * max(sc), 6), "beh_vec": bvec,
        })

    if len(valid_cands) < 4:
        violations.append("PG-VAS-004_INSUFFICIENT_VALID_CANDIDATES")
        findings.append({"rule_id": "PG-VAS-004", "line": 1, "level": "error", "message": f"Need >=4 valid AST candidates, got {len(valid_cands)}"})
    if valid_cands:
        K_mat, ehashes, unique_eclasses = build_exactrat_hybrid_gram_v32([c["compressed_code"] for c in valid_cands], [c["beh_vec"] for c in valid_cands], debiased_center=True)
        vas_info = compute_leave_one_out_vas_v32(K_mat, ehashes, qualities=[c["quality"] for c in valid_cands])
        spec = vas_info["spectrum"]
        dual_min = min(spec["vs_0_5"], spec["vs_2"])
        uniq_ratio = vas_info["uniqueness_ratio"]
        if uniq_ratio + 1e-9 < min_uniq_ratio or vas_info["sybil_indices"]:
            violations.append("PG-VAS-005_SYBIL_SUBPOPULATION_CONTAMINATION")
            findings.append({"rule_id": "PG-VAS-005", "line": 1, "level": "error", "message": f"VAS Sybil contamination: unique={unique_eclasses}/{len(valid_cands)}, min_vas2={vas_info['min_vas_2']:.4f}"})
    else:
        spec = {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0}
        vas_info = {"qvs_2": 0.0, "vas_2": [], "min_vas_2": 0.0, "sybil_indices": [], "uniqueness_ratio": 0.0}
        unique_eclasses, dual_min = 0, 0.0
    if dual_min < min_dual_vendi:
        violations.append("PG-VAS-006_DUAL_VENDI_BELOW_3")
        findings.append({"rule_id": "PG-VAS-006", "line": 1, "level": "error", "message": f"Dual-Vendi min={dual_min:.4f} < {min_dual_vendi}"})

    verdict = "ACCEPT" if not violations else "REJECT"
    fused_code: Optional[str] = None
    fused_parent_eclasses: List[str] = []
    if verdict == "ACCEPT":
        c0_idx = max(range(len(valid_cands)), key=lambda i: valid_cands[i]["task_scores"][0])
        c0 = valid_cands[c0_idx]
        ranked_others = sorted(
            [(i, valid_cands[i]) for i in range(len(valid_cands)) if valid_cands[i]["eclass_hash"] != c0["eclass_hash"]],
            key=lambda iv: (0.60 * iv[1]["quality"] + 0.40 * vas_info["vas_2"][iv[0]]), reverse=True,
        )
        donors: List[Dict[str, Any]] = []
        used_eh = {c0["eclass_hash"]}
        for _, cand in ranked_others:
            if cand["eclass_hash"] not in used_eh:
                donors.append(cand); used_eh.add(cand["eclass_hash"])
                if len(donors) == 2: break
        if len(donors) == 2:
            fused_code = fuse_calibrated_regime_ast_v32(c0["compressed_code"], [d["compressed_code"] for d in donors], [d["regime_tag"] for d in donors], gen_tag=320)
            fused_parent_eclasses = [c0["eclass_hash"], donors[0]["eclass_hash"], donors[1]["eclass_hash"]]

    merkle = _v31.Rfc6962BhdagoMerkleLog([jcs_canonical_bytes_v32({"candidate_id": c["candidate_id"], "eclass_hash": c["eclass_hash"]}) for c in valid_cands])
    res: Dict[str, Any] = {
        "schema": "proofgate.synth.evomem_vas_dag.v3_2", "verdict": verdict,
        "valid_candidate_count": len(valid_cands), "unique_eclasses": unique_eclasses, "uniqueness_ratio": vas_info["uniqueness_ratio"],
        "vendi_spectrum": spec, "qvs_2": vas_info["qvs_2"], "vas_2_per_candidate": vas_info["vas_2"], "min_vas_2": vas_info["min_vas_2"],
        "dual_vendi_min": round(dual_min, 6), "fused_parent_unique_eclasses": len(set(fused_parent_eclasses)),
        "synthesized_evomem_vas_ast": fused_code, "merkle_root_sha256": merkle.root_hex,
        "aws_oss_program": "AWS-OSS-NOV30-2026", "aws_lock80_cap_usd": "800.00 USD",
        "violations": sorted(set(violations)), "findings": findings,
    }
    res["jcs_domain_receipt_sha256"] = jcs_domain_sha256_hex_v32(res, domain_tag="proofgate.evomem_vas_dag.v3_2")
    return res


def handle_evomem_vas_http(
    method: str, raw_path: str, headers: Mapping[str, str], body_bytes: bytes, *, max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/json; charset=utf-8"}
    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes_v32({
            "status": "ok", "service": "proofgate-evomem-vas-dag-v32", "version": "3.2.0",
            "endpoints": ["/v1/synth/evomem-vas-dag", "/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio"],
            "operator_id": "konu4_evomem_vas_exactrat_v32_gate_bps",
            "aws_oss_program": "AWS-OSS-NOV30-2026", "aws_requested_credit_usd": "1000.00 USD", "aws_lock80_cap_usd": "800.00 USD", "kural3_zero_chr36": True,
        })
    if path in ("/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio"):
        return _v31.handle_bhdago_dag_http(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path != "/v1/synth/evomem-vas-dag":
        return 404, json_hdr, jcs_canonical_bytes_v32({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v32({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v32({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "BAD_JSON_OR_UTF8", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("candidates"), list):
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "INVALID_SCHEMA", "detail": "Object with 'candidates' list required."})
    canon_uri, uri_err = _v31.normalize_sarif_uri_v31(str(req_obj.get("artifact_uri", "alplab_vendi_ast_synth/evomem_vas_dag.py")))
    if uri_err is not None or canon_uri is None:
        return 422, json_hdr, jcs_canonical_bytes_v32({"verdict": "REJECT", "error": uri_err})
    audit = evaluate_evomem_vas_dag_request(req_obj)
    status = 200 if audit["verdict"] == "ACCEPT" else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_evomem_vas_sarif_v210(audit["findings"], canonical_uri=canon_uri)
        return status, {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v32(sarif_doc)
    return status, json_hdr, jcs_canonical_bytes_v32(audit)


class EvoMemVasCloudRunHandler(BaseHTTPRequestHandler):
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32
    def log_message(self, format: str, *args: Any) -> None: return  # noqa: A002
    def _dispatch(self, method: str) -> None:
        try:
            cl_val = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400); self.end_headers(); return
        body = self.rfile.read(min(cl_val, self.max_body_bytes + 1)) if cl_val > 0 else b""
        status, resp_headers, payload = handle_evomem_vas_http(method, self.path, dict(self.headers.items()), body, max_body_bytes=self.max_body_bytes)
        self.send_response(status)
        for hk, hv in resp_headers.items(): self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)
    def do_GET(self) -> None: self._dispatch("GET")  # noqa: N802
    def do_POST(self) -> None: self._dispatch("POST")  # noqa: N802


def verify_five_v31_defect_closures() -> Dict[str, Any]:
    v31_nan_out = _v31.konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, float("nan"), 350, 9450)
    v31_str_typeerror = False
    try:
        _v31.konu4_egraph_bhdago_multievoskill_v31_gate_bps("1", 1, 5734, 350, 9450)
    except TypeError:
        v31_str_typeerror = True
    v31_float_out = _v31.konu4_egraph_bhdago_multievoskill_v31_gate_bps(1.0, 1.0, 5734.8, 368.9, 9288.4)
    v32_nan_out = konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, float("nan"), 350, 9450)
    v32_float_out = konu4_evomem_vas_exactrat_v32_gate_bps(1.0, 1.0, 5734.8, 368.9, 9288.4)
    v32_str_out = konu4_evomem_vas_exactrat_v32_gate_bps("1", 1, 5734, 368, 9450)
    assert math.isnan(v31_nan_out) and not (v31_nan_out < 0) and v31_str_typeerror and isinstance(v31_float_out, float) and v31_float_out > 0
    assert v32_nan_out == -30000 and v32_float_out == -30000 and v32_str_out == -30000

    dag14_lines = ["def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):", "    x0 = math.sin(d_km)"]
    for k in range(1, 15):
        dag14_lines.append(f"    x{k} = math.hypot(x{k-1}, x{k-1} + 0.5)")
    dag14_lines.append("    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + x14))")
    dag14_code = "\n".join(dag14_lines) + "\n"
    inlined_v31_expr, _ = _v31.EGraphFegIaISplicerV31.inline_function_to_expr(dag14_code)
    v31_ast_nodes_k14 = sum(1 for _ in ast.walk(inlined_v31_expr))
    eg_v32, _ = ExactRatEqSatSplicerV32.build_egraph_root(dag14_code)
    v32_enodes_k14 = len(eg_v32.nodes)
    assert v31_ast_nodes_k14 > 30000 and v32_enodes_k14 <= 64

    v31_div3_miss = _v31.EGraphFegIaISplicerV31.eclass_hash("(x / 3.0) * 30.0") != _v31.EGraphFegIaISplicerV31.eclass_hash("10 * x")
    v31_div7_miss = _v31.EGraphFegIaISplicerV31.eclass_hash("((x / 7.0) * 7.0) - x") != _v31.EGraphFegIaISplicerV31.eclass_hash("0")
    v32_div3_hit = ExactRatEqSatSplicerV32.eclass_hash("(x / 3.0) * 30.0") == ExactRatEqSatSplicerV32.eclass_hash("10 * x")
    v32_div7_hit = ExactRatEqSatSplicerV32.eclass_hash("((x / 7.0) * 7.0) - x") == ExactRatEqSatSplicerV32.eclass_hash("0")
    v32_dec_hit = ExactRatEqSatSplicerV32.eclass_hash("(0.1 * x + 0.2 * x) - 0.3 * x") == ExactRatEqSatSplicerV32.eclass_hash("0")
    assert v31_div3_miss and v31_div7_miss and v32_div3_hit and v32_div7_hit and v32_dec_hit

    complex_smuggle = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    z = (-4.0) ** 0.5\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + abs(z)))\n"
    )
    pow_chain_bomb = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    a0 = int(10 ** 16)\n"
        "    a1 = a0 ** 16\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + (0.0 if a1 > 0 else 1.0)))\n"
    )
    fn31_cx = _v31.compile_pure_veron_fn_v31(complex_smuggle)
    fn31_pw = _v31.compile_pure_veron_fn_v31(pow_chain_bomb)
    v31_cx_leaked = (fn31_cx is not None and fn31_cx(50.0, 0.5, 0.5, 0.2, 40.0, 80.0) == 42.0)
    v31_pw_leaked = (fn31_pw is not None and fn31_pw(50.0, 0.5, 0.5, 0.2, 40.0, 80.0) == 40.0)
    fn32_cx = compile_pure_veron_fn_v32(complex_smuggle)
    fn32_pw = compile_pure_veron_fn_v32(pow_chain_bomb)
    v32_cx_blocked, v32_pw_blocked = False, False
    try:
        if fn32_cx is not None: fn32_cx(50.0, 0.5, 0.5, 0.2, 40.0, 80.0)
    except ValueError:
        v32_cx_blocked = True
    try:
        if fn32_pw is not None: fn32_pw(50.0, 0.5, 0.5, 0.2, 40.0, 80.0)
    except ValueError:
        v32_pw_blocked = True
    assert v31_cx_leaked and v31_pw_leaked and v32_cx_blocked and v32_pw_blocked

    rng_syb = random.Random(2026)
    base_fams = ["cliff51_tanh", "crunch_poly", "coldtail_root", "rational_pade", "log_barrier", "piecewise_hinge", "backhaul_inv"]
    distinct_7 = [_v30.sample_initial_ast_proposal(rng_syb, f)[0] for f in base_fams]
    sybil_9_cands = [
        {"candidate_id": f"syb_clone_{i}", "code": distinct_7[0], "regime_tag": "cliff51_tanh"} for i in range(3)
    ] + [
        {"candidate_id": f"gen_spec_{i}", "code": distinct_7[i + 1], "regime_tag": base_fams[i + 1]} for i in range(6)
    ]
    res_v31_syb = _v31.evaluate_bhdago_dag_request({"candidates": sybil_9_cands})
    res_v32_syb = evaluate_evomem_vas_dag_request({"candidates": sybil_9_cands})
    assert res_v31_syb["verdict"] == "ACCEPT"
    assert res_v32_syb["verdict"] == "REJECT" and "PG-VAS-005_SYBIL_SUBPOPULATION_CONTAMINATION" in res_v32_syb["violations"]
    assert res_v32_syb["min_vas_2"] < 0.0

    ds_a = {"T0_cliff51": [{"d": 52.0, "l": 0.85, "u": 0.80, "v": 0.50, "rf": 40.0, "cc": 80.0, "eq": 42.0}]}
    ds_b = {"T0_cliff51": [{"d": 52.0, "l": 0.85, "u": 0.80, "v": 0.50, "rf": 40.0, "cc": 80.0, "eq": 78.0}]}
    assert abs(evaluate_ast_pure_v32(ANCHOR_TRUNK_CODE_V32, ds_a, ["T0_cliff51"])[0][0] - evaluate_ast_pure_v32(ANCHOR_TRUNK_CODE_V32, ds_b, ["T0_cliff51"])[0][0]) > 0.30
    thread_errs: List[str] = []
    def _worker(tid: int) -> None:
        try:
            r_loc = random.Random(900 + tid)
            for _ in range(40):
                c_loc, _ = _v30.sample_initial_ast_proposal(r_loc, base_fams[tid % len(base_fams)])
                eh_l, vec_l = exactrat_hash_and_wl_v32(c_loc)
                sc_l, ok_l, _ = evaluate_ast_pure_v32(c_loc, ds_a, ["T0_cliff51"])
                if not eh_l or len(vec_l) != 96 or not ok_l or sc_l[0] <= 0.0:
                    thread_errs.append(f"bad:{tid}")
        except Exception as exc:
            thread_errs.append(repr(exc))
    threads = [threading.Thread(target=_worker, args=(i,)) for i in range(8)]
    for t in threads: t.start()
    for t in threads: t.join()
    assert not thread_errs

    return {
        "d01_v31_nan_silent_poison_and_float_leak": True,
        "d01_v32_match_strict_int_blocks_all": True,
        "d02_k14_v31_inlined_ast_nodes": v31_ast_nodes_k14,
        "d02_k14_v32_hashconsed_enodes": v32_enodes_k14,
        "d02_exactrat_div3_div7_canonicalized": True,
        "d02_complex_and_pow_chain_blocked": True,
        "d03_sybil9_v31_false_verdict": res_v31_syb["verdict"],
        "d03_sybil9_v32_verdict": res_v32_syb["verdict"],
        "d03_sybil9_min_vas2": res_v32_syb["min_vas_2"],
        "d04_content_digest_and_8x40_threads_race_free": True,
    }


def run_full_v32_verification(pbt_trials: int = 10000, num_seeds: int = 8, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_evomem_vas_exactrat_v32_gate_bps)
    assert_kural3_clean_v32(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_kural3_clean_v32(pathlib.Path(__file__).read_text(encoding="utf-8"))
    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(node, (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp))
    valid_probe = [1, 1, 5600, 480, 9480]
    for mask in range(1, 32):
        assert konu4_evomem_vas_exactrat_v32_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000
    for slot in range(5):
        for bad_v in (True, False, 1.0, float("nan"), float("inf"), "1", (1,), [1]):
            args = list(valid_probe); args[slot] = bad_v
            assert konu4_evomem_vas_exactrat_v32_gate_bps(*args) == -30000
    assert konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 3000, 150, 9200) == 4200
    assert konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 10000, 3000, 10000) == 8998

    rng = random.Random(seed)
    min_pass = konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 3000, 150, 9200)
    max_fail = konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, 2999, 430, 9327)
    hessians: Set[int] = set()
    steps = (350, 150, 40)
    for trial in range(pbt_trials):
        xs = [1, 1, rng.randint(3000, 10000), rng.randint(150, 3000), rng.randint(9200, 10000)] if trial % 2 == 0 else [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(-100, 3100), rng.randint(-100, 10100)]
        sc = konu4_evomem_vas_exactrat_v32_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8998; min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000); max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(150, 2850), rng.randint(9200, 9960)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b); b10 = list(b); b10[i] += steps[i]; b01 = list(b); b01[j] += steps[j]; b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, *b11) + konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, *b00) - konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, *b10) - konu4_evomem_vas_exactrat_v32_gate_bps(1, 1, *b01))
    assert min_pass - max_fail == 30200 and hessians == {2}

    defects = verify_five_v31_defect_closures()
    bench = run_evomem_vas_v32_benchmark(num_seeds=num_seeds)
    rng_http = random.Random(88)
    div_cands = [{"candidate_id": f"sp_{idx}_{fam}", "code": _v30.sample_initial_ast_proposal(rng_http, fam)[0], "regime_tag": fam} for idx, fam in enumerate(("cliff51_tanh", "crunch_poly", "coldtail_root", "rational_pade", "log_barrier"))]
    acc_body = jcs_canonical_bytes_v32({"candidates": div_cands, "artifact_uri": "./alplab-vendi-ast-synth/src/evomem_vas_dag.py"})
    syb_body = jcs_canonical_bytes_v32({"candidates": div_cands[:4] + [{"candidate_id": "syb_dup_0", "code": div_cands[0]["code"], "regime_tag": "cliff51_tanh"}, {"candidate_id": "syb_dup_1", "code": div_cands[0]["code"], "regime_tag": "cliff51_tanh"}], "artifact_uri": "./alplab-vendi-ast-synth/src/evomem_vas_dag.py"})
    st_acc, _, res_acc_b = handle_evomem_vas_http("POST", "/v1/synth/evomem-vas-dag", {"Content-Type": "application/json"}, acc_body)
    acc_obj = json.loads(res_acc_b.decode("utf-8"))
    st_syb, hdr_syb, res_syb_b = handle_evomem_vas_http("POST", "/v1/synth/evomem-vas-dag?format=sarif", {"Content-Type": "application/json"}, syb_body)
    sarif_obj = json.loads(res_syb_b.decode("utf-8"))
    st_trav, _, _ = handle_evomem_vas_http("POST", "/v1/synth/evomem-vas-dag", {"Content-Type": "application/json"}, jcs_canonical_bytes_v32({"candidates": [], "artifact_uri": "../etc/passwd"}))
    assert st_acc == 200 and acc_obj["verdict"] == "ACCEPT" and acc_obj["fused_parent_unique_eclasses"] == 3
    assert st_syb == 422 and "application/sarif+json" in hdr_syb["Content-Type"] and sarif_obj["version"] == "2.1.0" and st_trav == 422

    loopback_ok = False
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), EvoMemVasCloudRunHandler)
        th = threading.Thread(target=srv.serve_forever, daemon=True); th.start()
        try:
            port = srv.server_address[1]
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/healthz", timeout=3) as rh:
                h_ok = rh.status == 200 and "/v1/synth/evomem-vas-dag" in json.loads(rh.read().decode("utf-8"))["endpoints"]
            req_p = urllib.request.Request(f"http://127.0.0.1:{port}/v1/synth/evomem-vas-dag", data=acc_body, headers={"Content-Type": "application/json"}, method="POST")
            with urllib.request.urlopen(req_p, timeout=5) as rp:
                p_ok = rp.status == 200 and json.loads(rp.read().decode("utf-8"))["verdict"] == "ACCEPT"
            loopback_ok = h_ok and p_ok
        finally:
            srv.shutdown(); srv.server_close()
    except OSError:
        loopback_ok = False

    dual_vendi_milli = int(round(min(bench["v32_archive_vs_0_5"], bench["v32_archive_vs_2"]) * 1000.0))
    evomem_id_gain_bps = int(round((bench["v32_evomem_vas_exactrat_id_mean"] - bench["v30_no_eqsat_collinear_id_mean"]) * 10000.0))
    ood_vas_bps = int(round(bench["v32_evomem_vas_exactrat_ood_mean"] * 10000.0))
    contract_ok = 1 if (bench["v32_evomem_vas_exactrat_id_mean"] >= bench["v31_coldstart_id_mean"] and bench["v32_evomem_vas_exactrat_ood_mean"] > bench["v31_coldstart_ood_mean"] and bench["v32_archive_min_vas_2"] > 0.0) else 0
    cloudrun_ok = 1 if (st_acc == 200 and st_syb == 422 and st_trav == 422) else 0
    live_gate_bps = konu4_evomem_vas_exactrat_v32_gate_bps(contract_ok, cloudrun_ok, dual_vendi_milli, evomem_id_gain_bps, ood_vas_bps)
    sybil_gate_bps = konu4_evomem_vas_exactrat_v32_gate_bps(contract_ok, cloudrun_ok, 1000, evomem_id_gain_bps, ood_vas_bps)
    assert live_gate_bps >= 4200 and sybil_gate_bps == -26000

    report = {
        "work_item": "IS-K4-EVOMEM-VAS-EXACTRAT-EQSAT-V32-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.2.0",
        "operator_id": "konu4_evomem_vas_exactrat_v32_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0call_0import_0loop": True,
        "strict_match_int_nan_float_guard_pass": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "v31_defect_closures": defects,
        "evomem_vas_benchmark": bench,
        "cloudrun_evomem_vas_gateway": {
            "endpoint": "/v1/synth/evomem-vas-dag",
            "accept_status": st_acc, "sybil_sarif_reject_status": st_syb, "traversal_reject_status": st_trav,
            "loopback_socket_verified": loopback_ok, "portfolio_dual_vendi_min": acc_obj["dual_vendi_min"],
            "portfolio_qvs_2": acc_obj["qvs_2"], "portfolio_min_vas_2": acc_obj["min_vas_2"],
            "fused_parent_unique_eclasses": acc_obj["fused_parent_unique_eclasses"], "merkle_root_sha256": acc_obj["merkle_root_sha256"],
        },
        "live_gate_inputs": [contract_ok, cloudrun_ok, dual_vendi_milli, evomem_id_gain_bps, ood_vas_bps],
        "live_gate_score_bps": live_gate_bps,
        "sybil_collapse_gate_score_bps": sybil_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    assert_kural3_clean_v32(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


def main_cli_v32(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entrypoint for alplab-vendi-ast-synth v3.2.0 verification and SARIF v2.1.0 export."""
    import argparse
    parser = argparse.ArgumentParser(
        description="Run EvoMem-GabaReplay + ExactRat EqSat + VAS_2 v3.2.0 verification and SARIF export."
    )
    parser.add_argument("--pbt-trials", type=int, default=2500)
    parser.add_argument("--num-seeds", type=int, default=8)
    parser.add_argument("--json-out", type=str, default="")
    parser.add_argument("--sarif-out", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)
    rep = run_full_v32_verification(pbt_trials=args.pbt_trials, num_seeds=args.num_seeds)
    if args.json_out:
        pathlib.Path(args.json_out).write_bytes(jcs_canonical_bytes_v32(rep))
    if args.sarif_out:
        sarif_doc = export_evomem_vas_sarif_v210(
            [], canonical_uri="src/alplab_vendi_ast_synth/evomem_vas_eqsat_v32.py"
        )
        pathlib.Path(args.sarif_out).write_bytes(jcs_canonical_bytes_v32(sarif_doc))
    print(json.dumps(rep, indent=2, sort_keys=True))
    return 0 if rep["live_gate_score_bps"] >= 4200 else 1


if __name__ == "__main__":
    raise SystemExit(main_cli_v32())
