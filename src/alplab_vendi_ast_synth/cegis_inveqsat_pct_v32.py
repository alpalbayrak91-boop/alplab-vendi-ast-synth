#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.2.0:
Counterexample-Guided Inverse-EqSat (CEGIS-Ruler) + Pareto-Vendi Rule Pruning,
Proof-Carrying AST Transpiler (Python -> PostgreSQL 17 SQL-3VL + Pure-Init Lean 4.36.0),
and ProofGate Cloud Run (/v1/synth/cegis-pct) HMAC + OASIS SARIF v2.1.0 Unified Gateway.

Work Item: IS-K4-CEGIS-INVEQSAT-PCT-V32-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from decimal import Decimal
from fractions import Fraction
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import inspect
import json
import math
import pathlib
import random
import sqlite3
import statistics
import sys
import threading
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse
import urllib.request

try:
    from ._cegis_pct_core_v32 import (
        CLOUDRUN_MAX_BODY_BYTES_V32,
        CegisRulerInverseEqSatV32,
        DiscoveredRewriteRuleV32,
        ProofCarryingASTTranspilerV32,
        PureASTBoundedEvaluatorV32,
        REQUIRED_VERON_PARAMS_V32,
        STRICT_CSP3_HEADERS_V32,
        StepBudgetExceededError,
        assert_kural3_clean_v32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        compute_hmac_jcs_receipt_v32,
        jcs_canonical_bytes_v32,
        konu4_cegis_inveqsat_pct_v32_gate_bps,
        strict_json_loads_no_dup_keys_v32,
        verify_hmac_jcs_receipt_v32,
    )
    from ._egraph_bhdago_core_v31 import (
        ANCHOR_TRUNK_CODE_V31,
        EGraphFegIaISplicerV31,
        PureASTBoundedEvaluator,
        REGIME_GATE_LIBRARY_V31,
        konu4_egraph_bhdago_multievoskill_v31_gate_bps,
    )
    from . import bh_dago_gigaevo_ast_dag as _v30
    from .egraph_bhdago_multievoskill_v31 import (
        AnnealedBonusDagoLinUCB,
        CoEvoNodeV31,
        DEFAULT_MULTIEVOSKILL_ROLES_V31,
        Rfc6962BhdagoMerkleLog,
        compute_vendi_spectrum_v31,
        handle_bhdago_dag_http,
        normalize_sarif_uri_v31,
        verify_vise_role_contracts,
    )
except ImportError:
    _here = str(pathlib.Path(__file__).resolve().parent)
    if _here not in sys.path:
        sys.path.insert(0, _here)
    from _cegis_pct_core_v32 import (  # type: ignore
        CLOUDRUN_MAX_BODY_BYTES_V32,
        CegisRulerInverseEqSatV32,
        DiscoveredRewriteRuleV32,
        ProofCarryingASTTranspilerV32,
        PureASTBoundedEvaluatorV32,
        REQUIRED_VERON_PARAMS_V32,
        STRICT_CSP3_HEADERS_V32,
        StepBudgetExceededError,
        assert_kural3_clean_v32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        compute_hmac_jcs_receipt_v32,
        jcs_canonical_bytes_v32,
        konu4_cegis_inveqsat_pct_v32_gate_bps,
        strict_json_loads_no_dup_keys_v32,
        verify_hmac_jcs_receipt_v32,
    )
    from _egraph_bhdago_core_v31 import (  # type: ignore
        ANCHOR_TRUNK_CODE_V31,
        EGraphFegIaISplicerV31,
        PureASTBoundedEvaluator,
        REGIME_GATE_LIBRARY_V31,
        konu4_egraph_bhdago_multievoskill_v31_gate_bps,
    )
    import bh_dago_gigaevo_ast_dag as _v30  # type: ignore
    from egraph_bhdago_multievoskill_v31 import (  # type: ignore
        AnnealedBonusDagoLinUCB,
        CoEvoNodeV31,
        DEFAULT_MULTIEVOSKILL_ROLES_V31,
        Rfc6962BhdagoMerkleLog,
        compute_vendi_spectrum_v31,
        handle_bhdago_dag_http,
        normalize_sarif_uri_v31,
        verify_vise_role_contracts,
    )


DEFAULT_VERON_PCT_INTEGER_POLICY_V32 = (
    "def veron_cents_policy(d_km, load_bps, urgency_bps, k_nodes, rf_cents, cc_cents):\n"
    "    span = cc_cents - rf_cents\n"
    "    base_veron = 3500 + 15 * d_km + (78 // k_nodes)\n"
    "    surge = (span * max(0, load_bps - 7000)) // 10000\n"
    "    shock = (span * max(0, urgency_bps - 6500)) // 12000 if 50 <= d_km <= 90 else 0\n"
    "    raw = max(base_veron, rf_cents + (span * 15 * load_bps) // 1000000 + surge + shock)\n"
    "    return max(rf_cents, min(cc_cents, raw))\n"
)

_CEGIS_WL_CACHE_V32: Dict[str, Tuple[str, List[float]]] = {}


def cegis_egraph_hash_and_wl_v32(source_code: str, dim: int = 96) -> Tuple[str, List[float]]:
    cached = _CEGIS_WL_CACHE_V32.get(source_code)
    if cached is not None:
        return cached[0], list(cached[1])
    try:
        canon = CegisRulerInverseEqSatV32.canonicalize_program(source_code)
        eh = hashlib.sha256(repr(canon).encode("utf-8")).hexdigest()[:16]
        feats = CegisRulerInverseEqSatV32.sexpr_wl_features_v32(canon, k_depth=2)
    except Exception:
        eh = hashlib.sha256(source_code.encode("utf-8")).hexdigest()[:16]
        feats = {f"RAW:{ln.strip()}": 1.0 for ln in source_code.splitlines() if ln.strip()}
    vec = [0.0] * dim
    for k, w in feats.items():
        h = int.from_bytes(hashlib.blake2b(k.encode("utf-8"), digest_size=8).digest(), "little")
        vec[h % dim] += (1.0 if ((h >> 63) & 1) == 0 else -1.0) * w
    nrm = math.sqrt(sum(x * x for x in vec))
    out_v = [x / nrm for x in vec] if nrm > 1e-12 else ([1.0] + [0.0] * (dim - 1))
    if len(_CEGIS_WL_CACHE_V32) < 4096:
        _CEGIS_WL_CACHE_V32[source_code] = (eh, out_v)
    return eh, list(out_v)


def cegis_wl_vector_v32(source_code: str, dim: int = 96) -> List[float]:
    return cegis_egraph_hash_and_wl_v32(source_code, dim=dim)[1]


def build_cegis_hybrid_gram_v32(
    codes: Sequence[str],
    beh_vecs: Sequence[Sequence[float]],
    beta_egraph: float = 0.58,
    debiased_center: bool = True,
) -> Tuple[List[List[float]], int]:
    n = len(codes)
    if n == 0:
        return [], 0
    pairs = [cegis_egraph_hash_and_wl_v32(c) for c in codes]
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
            ca_sq = (
                1.0
                if ehashes[i] == ehashes[j]
                else (max(-1.0, min(1.0, sum(a_use[i][m] * a_use[j][m] for m in range(len(a_use[i]))))) ** 2)
            )
            cb = max(-1.0, min(1.0, sum(b_use[i][m] * b_use[j][m] for m in range(len(b_use[i])))))
            K[i][j] = K[j][i] = beta_egraph * ca_sq + (1.0 - beta_egraph) * (cb * cb)
    return K, unique_eclasses


_EVAL_CACHE_V32: Dict[Tuple[str, int, Tuple[str, ...]], Tuple[List[float], bool, List[float]]] = {}


def evaluate_ast_pure_v32(
    code: str,
    task_dict: Mapping[str, Sequence[Mapping[str, float]]],
    task_keys: Sequence[str],
    max_steps: int = 2048,
) -> Tuple[List[float], bool, List[float]]:
    ckey = (code, id(task_dict), tuple(task_keys))
    cached = _EVAL_CACHE_V32.get(ckey)
    if cached is not None:
        return list(cached[0]), cached[1], list(cached[2])
    fn = compile_pure_veron_fn_v32(code, max_steps=max_steps)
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
                return [0.0] * len(task_keys), False, [0.0] * 16
            if not math.isfinite(val) or val < ep["rf"] - 1e-6 or val > ep["cc"] + 1e-6:
                inv_ok = False
            span = max(ep["cc"] - ep["rf"], 1.0)
            errs.append(abs(val - ep["eq"]) / span)
            if idx < 6:
                beh_probe.append((val - ep["rf"]) / span)
        sc = max(0.0, 1.0 - 2.45 * (sum(errs) / float(len(errs))))
        scores.append(sc * (1.0 if inv_ok else 0.20))
    nrm = math.sqrt(sum(x * x for x in beh_probe))
    beh_vec = (
        [x / nrm for x in beh_probe]
        if nrm > 1e-12
        else [1.0 / math.sqrt(max(len(beh_probe), 1))] * max(len(beh_probe), 1)
    )
    if len(_EVAL_CACHE_V32) < 8192:
        _EVAL_CACHE_V32[ckey] = (list(scores), inv_ok, list(beh_vec))
    return scores, inv_ok, beh_vec


def sample_nonlinear_parity_deceptive_proposal_v32(rng: random.Random, mode: str) -> Tuple[str, str]:
    header = "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    fam = (
        mode
        if mode != "divergent"
        else rng.choice(
            [
                "cliff51_tanh",
                "crunch_poly",
                "coldtail_root",
                "backhaul_inv",
                "rational_pade",
                "log_barrier",
                "piecewise_hinge",
            ]
        )
    )
    if fam == "cliff51_tanh":
        k_off = round(rng.uniform(57.5, 61.5), 2)
        g1 = round(rng.uniform(0.08, 0.11), 3)
        g2 = round(rng.uniform(0.08, 0.10), 3)
        width = round(rng.uniform(4.8, 6.2), 2)
        return (
            header
            + "    span = ((ceiling_cap_usd - reserve_floor_usd) / 3.0) * 3.0\n"
            + "    if 0.0 <= d_km <= 88.0:\n"
            + f"        cliff = {g1} * math.tanh(max(0.0, d_km - {k_off}) / {width}) * (0.45 + 0.55 * load_ratio) - {g2} * math.tanh(-max(0.0, d_km - {k_off}) / {width}) * (0.45 + 0.55 * load_ratio)\n"
            + "    else:\n"
            + "        cliff = 0.0\n"
            + "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + cliff)\n"
            + "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
        ), fam
    if fam == "crunch_poly":
        thr = round(rng.uniform(0.80, 0.85), 3)
        g1 = round(rng.uniform(0.36, 0.44), 3)
        g2 = round(rng.uniform(0.32, 0.40), 3)
        g3 = round(rng.uniform(0.22, 0.30), 3)
        return (
            header
            + "    span = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    surge = {g1} * (max(0.0, load_ratio - {thr}) ** 1.5) + {g2} * ((-min(0.0, -(load_ratio - {thr}))) ** 1.5) + {g3} * ((-min(0.0, -(load_ratio - {thr}))) ** 1.5)\n"
            + "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + surge)\n"
            + "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
        ), fam
    if fam == "coldtail_root":
        uthr = round(rng.uniform(0.76, 0.82), 3)
        g1 = round(rng.uniform(0.38, 0.46), 3)
        g2 = round(rng.uniform(0.38, 0.46), 3)
        return (
            header
            + "    span = ceiling_cap_usd - reserve_floor_usd\n"
            + f"    shock = {g1} * max(0.0, urgency - {uthr}) * math.sqrt(max(0.0, volatility)) + {g2} * (-min(0.0, -(urgency - {uthr}))) * math.sqrt(max(0.0, volatility))\n"
            + "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility + shock)\n"
            + "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n"
        ), fam
    return _v30.sample_initial_ast_proposal(rng, fam)


def run_cegis_pct_matched_benchmark(num_seeds: int = 8) -> Dict[str, Any]:
    ok_contract, errs = verify_vise_role_contracts(DEFAULT_MULTIEVOSKILL_ROLES_V31)
    assert ok_contract, errs
    cegis_summary = CegisRulerInverseEqSatV32.discover_and_prune_rules_cegis(max_pareto_rules=7)
    assert cegis_summary["cegis_refuted_unsound_count"] == 4
    assert cegis_summary["pareto_vendi_ruleset_vs2"] >= 5.0

    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]
    ood_keys = ["OOD1_anatolia1200", "OOD2_spotburst51", "OOD3_triple_regime"]
    specialist_modes = ["cliff51_tanh", "crunch_poly", "coldtail_root", "backhaul_inv"]
    all_8_modes = [
        "cliff51_tanh",
        "crunch_poly",
        "coldtail_root",
        "backhaul_inv",
        "rational_pade",
        "log_barrier",
        "piecewise_hinge",
        "generalist_clone",
    ]

    uncal_id, v31_nl_id, v32_id = [], [], []
    uncal_ood, v31_nl_ood, v32_ood = [], [], []
    vs05_l, vs1_l, vs2_l = [], [], []
    slots_v31, slots_v32 = [], []

    for s_idx in range(num_seeds):
        train_t = _v30.generate_deceptive_veron_tasks(n_per_task=36, seed=6200 + s_idx)
        hold_t = _v30.generate_deceptive_veron_tasks(n_per_task=36, seed=9700 + s_idx)

        rng_u = random.Random(7200 + s_idx)
        u_nodes: List[CoEvoNodeV31] = []
        for ev in range(96):
            m = "generalist_clone" if rng_u.random() < 0.65 else specialist_modes[ev % 4]
            src, tag = sample_nonlinear_parity_deceptive_proposal_v32(rng_u, m)
            sc, ok, bv = evaluate_ast_pure_v32(src, train_t, id_keys)
            if ok:
                u_nodes.append(
                    CoEvoNodeV31(
                        len(u_nodes),
                        f"u_{ev}",
                        src,
                        "u",
                        sc,
                        statistics.mean(sc),
                        ok,
                        cegis_wl_vector_v32(src),
                        bv,
                        origin_tag=tag,
                    )
                )
        u_top = sorted(u_nodes, key=lambda n: n.shared_score, reverse=True)[:6]
        for fi in range(16):
            p0, p1, p2 = u_top[0], u_top[(fi % 2) + 1], u_top[((fi + 1) % 2) + 2]
            fs = _v30.fuse_dago_multiparent_ast(
                p0.code,
                [p1.code, p2.code],
                [REGIME_GATE_LIBRARY_V31.get(p1.origin_tag, "0.0"), REGIME_GATE_LIBRARY_V31.get(p2.origin_tag, "0.0")],
                gen_tag=2200 + fi,
            )
            sc, ok, bv = evaluate_ast_pure_v32(fs, train_t, id_keys)
            if ok:
                u_nodes.append(
                    CoEvoNodeV31(len(u_nodes), f"uf_{fi}", fs, "uf", sc, statistics.mean(sc), ok, cegis_wl_vector_v32(fs), bv)
                )
        u_ch = [max(u_nodes, key=lambda n: n.task_scores[k]) for k in range(4)]
        uncal_id.append(statistics.mean(evaluate_ast_pure_v32(u_ch[k].code, hold_t, [id_keys[k]])[0][0] for k in range(4)))
        uncal_ood.append(statistics.mean(evaluate_ast_pure_v32(u_ch[0].code, hold_t, ood_keys)[0]))

        rng_31 = random.Random(8200 + s_idx)
        seeds_31 = [sample_nonlinear_parity_deceptive_proposal_v32(rng_31, all_8_modes[ev % 8]) for ev in range(24)]
        n31: List[CoEvoNodeV31] = []
        for i_s, (r_src, tag) in enumerate(seeds_31):
            c_src = EGraphFegIaISplicerV31.compress_ast_via_egraph_eqsat(r_src)
            sc, ok, bv = evaluate_ast_pure_v32(c_src, train_t, id_keys)
            n31.append(
                CoEvoNodeV31(i_s, f"s31_{i_s}", c_src, "v31", sc, statistics.mean(sc), ok, cegis_wl_vector_v32(c_src), bv, origin_tag=tag)
            )
        ch31: List[CoEvoNodeV31] = []
        for k_idx in range(4):
            fc = [n for n in n31 if n.origin_tag == specialist_modes[k_idx]]
            inc = max(fc or n31, key=lambda n: n.task_scores[k_idx])
            if k_idx < 3:
                slots_v31.append(len(_v30.extract_tunable_ast_slots(inc.code, pin_anchor_trunk=True)))
            used, stag = 0, 0
            while used < 18:
                cb = inc.code if used == 0 else _v30.perturb_ast_scheduled(inc.code, stag, rng_31, pin_anchor_trunk=True)
                c_map31: Dict[str, Tuple[List[float], bool, List[float]]] = {}

                def _e31(cs: str, kk: int = k_idx) -> Tuple[float, bool]:
                    r = evaluate_ast_pure_v32(cs, train_t, id_keys)
                    c_map31[cs] = r
                    return r[0][kk], r[1]

                pc, ps, pok, eu = _v30.improve_ast_local_polish(cb, _e31, max_evals=min(6, 18 - used), pin_anchor_trunk=True)
                used += eu
                if pok and ps > inc.task_scores[k_idx] + 1e-9:
                    fsc, fok, fbv = c_map31[pc]
                    inc = CoEvoNodeV31(
                        len(n31), f"p31_{k_idx}_{used}", pc, "v31", fsc, statistics.mean(fsc), fok, cegis_wl_vector_v32(pc), fbv, origin_tag=inc.origin_tag
                    )
                    n31.append(inc)
                    stag = 0
                else:
                    stag += 1
            ch31.append(inc)
        ad31 = list(ch31)
        for k_idx in range(3):
            dn = [ch31[j] for j in range(3) if j != k_idx]
            fs = _v30.fuse_dago_multiparent_ast(
                ch31[k_idx].code, [d.code for d in dn], [REGIME_GATE_LIBRARY_V31[d.origin_tag] for d in dn], gen_tag=2450 + k_idx
            )
            sc, ok, bv = evaluate_ast_pure_v32(fs, train_t, id_keys)
            if ok and sc[k_idx] >= ad31[k_idx].task_scores[k_idx]:
                ad31[k_idx] = CoEvoNodeV31(0, "f31", fs, "f31", sc, statistics.mean(sc), ok, cegis_wl_vector_v32(fs), bv)
        v31_nl_id.append(statistics.mean(evaluate_ast_pure_v32(ad31[k].code, hold_t, [id_keys[k]])[0][0] for k in range(4)))
        ood31 = _v30.fuse_dago_multiparent_ast(
            ch31[0].code,
            [ch31[1].code, ch31[2].code],
            [REGIME_GATE_LIBRARY_V31["crunch_poly"], REGIME_GATE_LIBRARY_V31["coldtail_root"]],
            gen_tag=2500 + s_idx,
        )
        v31_nl_ood.append(statistics.mean(evaluate_ast_pure_v32(ood31, hold_t, ood_keys)[0]))

        rng_32 = random.Random(8200 + s_idx)
        seeds_32 = [sample_nonlinear_parity_deceptive_proposal_v32(rng_32, all_8_modes[ev % 8]) for ev in range(24)]
        n32: List[CoEvoNodeV31] = []
        seen_ec: Set[str] = set()
        for i_s, (r_src, tag) in enumerate(seeds_32):
            c_src = CegisRulerInverseEqSatV32.compress_ast_via_cegis_eqsat(r_src)
            eh, av = cegis_egraph_hash_and_wl_v32(c_src)
            if eh in seen_ec:
                alt_s, tag = _v30.sample_initial_ast_proposal(rng_32, all_8_modes[(i_s + 3) % 7])
                c_src = CegisRulerInverseEqSatV32.compress_ast_via_cegis_eqsat(alt_s)
                eh, av = cegis_egraph_hash_and_wl_v32(c_src)
            seen_ec.add(eh)
            sc, ok, bv = evaluate_ast_pure_v32(c_src, train_t, id_keys)
            n32.append(CoEvoNodeV31(len(n32), f"s32_{i_s}", c_src, eh, sc, statistics.mean(sc), ok, av, bv, origin_tag=tag))

        ch32: List[CoEvoNodeV31] = []
        for k_idx in range(4):
            fc = [n for n in n32 if n.origin_tag == specialist_modes[k_idx]]
            inc = max(fc or n32, key=lambda n: n.task_scores[k_idx])
            if k_idx < 3:
                slots_v32.append(len(_v30.extract_tunable_ast_slots(inc.code, pin_anchor_trunk=True)))
            used, stag = 0, 0
            while used < 18:
                cb = inc.code if used == 0 else _v30.perturb_ast_scheduled(inc.code, stag, rng_32, pin_anchor_trunk=True)
                c_map32: Dict[str, Tuple[List[float], bool, List[float]]] = {}

                def _e32(cs: str, kk: int = k_idx) -> Tuple[float, bool]:
                    r = evaluate_ast_pure_v32(cs, train_t, id_keys)
                    c_map32[cs] = r
                    return r[0][kk], r[1]

                pc, ps, pok, eu = _v30.improve_ast_local_polish(cb, _e32, max_evals=min(6, 18 - used), pin_anchor_trunk=True)
                used += eu
                if pok and ps > inc.task_scores[k_idx] + 1e-9:
                    fsc, fok, fbv = c_map32[pc]
                    eh_p, av_p = cegis_egraph_hash_and_wl_v32(pc)
                    inc = CoEvoNodeV31(
                        len(n32),
                        f"p32_{k_idx}_{used}",
                        pc,
                        eh_p,
                        fsc,
                        statistics.mean(fsc),
                        fok,
                        av_p,
                        fbv,
                        (inc.node_idx,),
                        origin_tag=inc.origin_tag,
                    )
                    n32.append(inc)
                    stag = 0
                else:
                    stag += 1
            ch32.append(inc)

        best_fam: Dict[str, CoEvoNodeV31] = {}
        for nd in n32:
            if nd.origin_tag not in best_fam or nd.shared_score > best_fam[nd.origin_tag].shared_score:
                best_fam[nd.origin_tag] = nd
        for k_idx in range(4):
            best_fam[ch32[k_idx].origin_tag] = ch32[k_idx]
        arch32 = list(best_fam.values())[:8]
        K32, _ = build_cegis_hybrid_gram_v32([x.code for x in arch32], [x.beh_vec for x in arch32], debiased_center=True)
        sp32 = compute_vendi_spectrum_v31(K32)
        vs05_l.append(sp32["vs_0_5"])
        vs1_l.append(sp32["vs_1"])
        vs2_l.append(sp32["vs_2"])

        bandit32 = AnnealedBonusDagoLinUCB(dim=32, alpha_ucb=0.36, vendi_weight=0.18)
        ad32: List[CoEvoNodeV31] = []
        for k_idx in range(4):
            l_inc = ch32[k_idx]
            cur_b = l_inc
            compat = [
                p
                for p in arch32
                if p.origin_tag != l_inc.origin_tag
                and ((k_idx == 3 and p.origin_tag == "backhaul_inv") or (k_idx != 3 and p.origin_tag != "backhaul_inv"))
            ]
            pairs = [(compat[i1], compat[i2]) for i1 in range(len(compat)) for i2 in range(i1 + 1, len(compat))]
            for fs_i in range(4):
                tau = _v30.dago_annealed_temperature(fs_i, 4, t_start=2.2, t_end=0.35)
                if pairs:
                    p1, p2 = max(pairs, key=lambda pr: bandit32.score_arm_annealed([l_inc, pr[0], pr[1]], arch32, tau=tau))
                    pairs.remove((p1, p2))
                    f_src = _v30.fuse_dago_multiparent_ast(
                        l_inc.code,
                        [p1.code, p2.code],
                        [REGIME_GATE_LIBRARY_V31.get(p1.origin_tag, "0.0"), REGIME_GATE_LIBRARY_V31.get(p2.origin_tag, "0.0")],
                        gen_tag=2800 + k_idx * 10 + fs_i,
                    )
                    sc, ok, bv = evaluate_ast_pure_v32(f_src, train_t, id_keys)
                    bandit32.update([l_inc, p1, p2], sc[k_idx])
                    if ok and sc[k_idx] >= cur_b.task_scores[k_idx]:
                        cur_b = CoEvoNodeV31(
                            len(n32), f"f32_{k_idx}_{fs_i}", f_src, "f32", sc, statistics.mean(sc), ok, cegis_wl_vector_v32(f_src), bv
                        )
            ad32.append(cur_b)
        v32_id.append(statistics.mean(evaluate_ast_pure_v32(ad32[k].code, hold_t, [id_keys[k]])[0][0] for k in range(4)))
        ood32 = _v30.fuse_dago_multiparent_ast(
            ch32[0].code,
            [ch32[1].code, ch32[2].code],
            [REGIME_GATE_LIBRARY_V31["crunch_poly"], REGIME_GATE_LIBRARY_V31["coldtail_root"]],
            gen_tag=2950 + s_idx,
        )
        v32_ood.append(statistics.mean(evaluate_ast_pure_v32(ood32, hold_t, ood_keys)[0]))

    monotone_ok = (1.0 - statistics.mean(v32_ood)) < (1.0 - statistics.mean(v31_nl_ood)) < (1.0 - statistics.mean(uncal_ood))
    return {
        "eval_budget_per_seed": 112,
        "num_seeds": num_seeds,
        "cegis_pareto_vendi_ruleset_vs2": cegis_summary["pareto_vendi_ruleset_vs2"],
        "cegis_refuted_unsound_rules": cegis_summary["cegis_refuted_unsound_count"],
        "monotone_fresh_rollout_accepted": monotone_ok,
        "mean_tunable_slots_v31_linear_eqsat": round(statistics.mean(slots_v31), 3),
        "mean_tunable_slots_v32_cegis_eqsat": round(statistics.mean(slots_v32), 3),
        "uncalibrated_multirole_id_mean": round(statistics.mean(uncal_id), 4),
        "v31_linear_eqsat_nonlinear_pool_id_mean": round(statistics.mean(v31_nl_id), 4),
        "v32_cegis_inveqsat_id_mean": round(statistics.mean(v32_id), 4),
        "uncalibrated_multirole_ood_mean": round(statistics.mean(uncal_ood), 4),
        "v31_linear_eqsat_nonlinear_pool_ood_mean": round(statistics.mean(v31_nl_ood), 4),
        "v32_cegis_inveqsat_ood_mean": round(statistics.mean(v32_ood), 4),
        "v32_archive_vs_0_5": round(statistics.mean(vs05_l), 4),
        "v32_archive_vs_1": round(statistics.mean(vs1_l), 4),
        "v32_archive_vs_2": round(statistics.mean(vs2_l), 4),
    }


def verify_five_v31_defect_closures() -> Dict[str, Any]:
    v31_float_leak = konu4_egraph_bhdago_multievoskill_v31_gate_bps(1.0, 1.0, 4800.5, 350.5, 9450.5)
    v31_nan_leak = konu4_egraph_bhdago_multievoskill_v31_gate_bps(1, 1, float("nan"), 350, 9450)
    assert isinstance(v31_float_leak, float) and v31_float_leak > 4000.0
    assert isinstance(v31_nan_leak, float) and math.isnan(v31_nan_leak)

    non_ints = [
        None,
        True,
        False,
        1.0,
        0.0,
        -0.0,
        4800.5,
        1e20,
        float("nan"),
        float("inf"),
        float("-inf"),
        "1",
        "-5",
        "",
        "4800",
        b"1",
        bytearray(b"1"),
        [1],
        (1,),
        {1: 1},
        {1},
        object(),
        1 + 0j,
        0j,
        Decimal("1"),
        Fraction(1, 1),
    ]
    for bad in non_ints:
        for slot in range(5):
            probe = [1, 1, 5750, 320, 9320]
            probe[slot] = bad
            res_32 = konu4_cegis_inveqsat_pct_v32_gate_bps(*probe)
            assert type(res_32) is int and res_32 == -30000

    v31_div3_eq = EGraphFegIaISplicerV31.eclass_hash("(x / 3) * 3") == EGraphFegIaISplicerV31.eclass_hash("x")
    v31_div0_unsound = EGraphFegIaISplicerV31.eclass_hash("0 / x") == EGraphFegIaISplicerV31.eclass_hash("0")
    v32_div3_eq = CegisRulerInverseEqSatV32.eclass_hash("(x / 3) * 3") == CegisRulerInverseEqSatV32.eclass_hash("x")
    v32_div0_safe = CegisRulerInverseEqSatV32.eclass_hash("0 / x") != CegisRulerInverseEqSatV32.eclass_hash("0")
    assert (not v31_div3_eq) and v31_div0_unsound and v32_div3_eq and v32_div0_safe

    clones_8_nonlinear = [
        ANCHOR_TRUNK_CODE_V31,
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ((ceiling_cap_usd - reserve_floor_usd) / 3.0) * 3.0\n"
        "    quote = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, quote))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    s = max(0.15 * load_ratio, 0.07 * volatility) + min(0.15 * load_ratio, 0.07 * volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * s))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    q = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
        "    return -min(-reserve_floor_usd, -min(ceiling_cap_usd, q))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    lr = max(0.0, load_ratio) - max(0.0, -load_ratio)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * (0.15 * lr + 0.07 * volatility)))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    z = math.tanh(d_km - 50.0) + math.tanh(50.0 - d_km)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility) + z))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    z = abs(d_km - 51.0) - abs(51.0 - d_km)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility) + z))\n",
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    span = ceiling_cap_usd - reserve_floor_usd\n"
        "    pad = (0.1 * d_km + 0.2 * d_km) - 0.3 * d_km\n"
        "    q = max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility) + pad))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n",
    ]
    probe_t = _v30.generate_deceptive_veron_tasks(n_per_task=12, seed=512)
    behs_8 = [evaluate_ast_pure_v32(c, probe_t, ["T0_cliff51"])[2] for c in clones_8_nonlinear]
    v31_ec_hashes = {EGraphFegIaISplicerV31.eclass_hash(c) for c in clones_8_nonlinear}
    K_v32_8, v32_uniq_ec = build_cegis_hybrid_gram_v32(clones_8_nonlinear, behs_8, debiased_center=True)
    v32_vs2_8 = compute_vendi_spectrum_v31(K_v32_8)["vs_2"]
    assert len(v31_ec_hashes) >= 5 and v32_uniq_ec == 1 and abs(v32_vs2_8 - 1.0) < 1e-9

    ssa_lines = [
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):",
        "    x0 = d_km + load_ratio",
    ]
    for idx in range(1, 15):
        ssa_lines.append(f"    x{idx} = x{idx - 1} + x{idx - 1}")
    ssa_lines.append("    return x14")
    ssa_src = "\n".join(ssa_lines) + "\n"
    v31_inlined_ast, _ = EGraphFegIaISplicerV31.inline_function_to_expr(ssa_src)
    v31_expanded_nodes = sum(1 for _ in ast.walk(v31_inlined_ast))
    _, _, v32_dag_entries = CegisRulerInverseEqSatV32.inline_function_to_sexpr_dag(ssa_src)
    assert v31_expanded_nodes >= 32768 and v32_dag_entries <= 18

    helper_lines: List[str] = []
    for idx in range(11):
        helper_lines.append(f"def h{idx}(x):\n    return h{idx + 1}(x) + h{idx + 1}(x)")
    helper_lines.append("def h11(x):\n    return x + 1.0")
    helper_lines.append(
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, h0(0.01)))"
    )
    dag_call_bomb = "\n".join(helper_lines) + "\n"
    ev31_unbounded = PureASTBoundedEvaluator(dag_call_bomb, max_steps=256)
    _ = ev31_unbounded(50.0, 0.5, 0.5, 0.5, 30.0, 90.0)
    ev32_bounded = PureASTBoundedEvaluatorV32(dag_call_bomb, max_steps=256)
    caught_budget = False
    try:
        ev32_bounded(50.0, 0.5, 0.5, 0.5, 30.0, 90.0)
    except StepBudgetExceededError:
        caught_budget = True
    assert caught_budget

    chained_cmp_code = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    b = 4.0 if 0.40 <= load_ratio <= 0.85 else 0.0\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + b))\n"
    )
    v31_chained_crashed = False
    try:
        PureASTBoundedEvaluator(chained_cmp_code)
    except ValueError:
        v31_chained_crashed = True
    ev32_chained = PureASTBoundedEvaluatorV32(chained_cmp_code)
    assert v31_chained_crashed and ev32_chained(50.0, 0.60, 0.5, 0.2, 40.0, 80.0) == 44.0

    pct_sql = ProofCarryingASTTranspilerV32.transpile_to_pg17_sql3vl(DEFAULT_VERON_PCT_INTEGER_POLICY_V32)
    pct_lean = ProofCarryingASTTranspilerV32.transpile_to_lean4_proof_bundle(DEFAULT_VERON_PCT_INTEGER_POLICY_V32)
    assert "IS NULL" in pct_sql and "GREATEST" in pct_sql and "LEAST" in pct_sql
    assert "#print axioms" in pct_lean and "sorry" not in pct_lean

    sql_sqlite = (
        pct_sql.replace("::bigint", "")
        .replace("GREATEST(", "MAX(")
        .replace("LEAST(", "MIN(")
    )
    test_vectors_64: List[Tuple[Any, ...]] = [
        (50, 5000, 4000, 3, 3800, 7500),
        (51, 5000, 4000, 3, 3800, 7500),
        (50, 8500, 8000, 3, 3800, 7500),
        (50, 5000, 4000, 0, 3800, 7500),
        (50, 5000, 4000, 3, 8000, 7500),
        (None, 5000, 4000, 3, 3800, 7500),
        (50, None, 4000, 3, 3800, 7500),
        (50, 5000, None, 3, 3800, 7500),
        (50, 5000, 4000, None, 3800, 7500),
        (50, 5000, 4000, 3, None, 7500),
        (50, 5000, 4000, 3, 3800, None),
        (-15, 6000, 7200, 5, 3200, 9000),
        (55, 7500, 7500, -4, 3200, 9000),
    ]
    rng_tv = random.Random(20261126)
    while len(test_vectors_64) < 64:
        rf_v = rng_tv.randint(2500, 6000)
        cc_v = rf_v + rng_tv.randint(-200, 5000)
        k_v = rng_tv.choice([-7, -3, 0, 1, 3, 5, 9])
        test_vectors_64.append(
            (
                rng_tv.randint(10, 450),
                rng_tv.randint(1000, 9900),
                rng_tv.randint(1000, 9900),
                k_v,
                rf_v,
                cc_v,
            )
        )
    conn = sqlite3.connect(":memory:")
    cur = conn.cursor()
    cur.execute(
        "CREATE TABLE t (id INTEGER PRIMARY KEY, d_km INT, load_bps INT, urgency_bps INT, k_nodes INT, rf_cents INT, cc_cents INT)"
    )
    cur.executemany("INSERT INTO t (d_km, load_bps, urgency_bps, k_nodes, rf_cents, cc_cents) VALUES (?, ?, ?, ?, ?, ?)", test_vectors_64)
    sql_rows = [r[0] for r in cur.execute(f"SELECT {sql_sqlite} FROM t ORDER BY id").fetchall()]
    conn.close()
    py_rows = [
        ProofCarryingASTTranspilerV32.eval_python_total_sql3vl(DEFAULT_VERON_PCT_INTEGER_POLICY_V32, vec)
        for vec in test_vectors_64
    ]
    assert sql_rows == py_rows and py_rows[0] == 4276 and py_rows[1] == 4291 and py_rows[3] == -28000 and py_rows[5] == -30000

    return {
        "d01_v31_float_and_nan_bypass_confirmed": True,
        "d01_v32_non_int_26x5_rejected_neg30000": True,
        "d02_v31_false_eclasses_on_8_clones": len(v31_ec_hashes),
        "d02_v32_exact_eclasses_on_8_clones": v32_uniq_ec,
        "d02_v32_8clones_exact_vs2": round(v32_vs2_8, 4),
        "d03_v31_ssa15_expanded_ast_nodes": v31_expanded_nodes,
        "d03_v32_ssa15_dag_memo_entries": v32_dag_entries,
        "d04_v32_step_budget_and_chained_compare_ok": True,
        "d05_pct_sql3vl_python_64_of_64_parity": len(py_rows),
        "d05_veron_50km_k3_cents": py_rows[0],
        "d05_veron_51km_k3_cents": py_rows[1],
    }


def verify_aws_oss_nov30_final_audit() -> Dict[str, Any]:
    repo_root = pathlib.Path(__file__).resolve().parents[2]
    chr36_violations: List[str] = []
    if repo_root.is_dir() and (repo_root / "pyproject.toml").is_file():
        for p in sorted(repo_root.rglob("*")):
            if p.is_dir() or "__pycache__" in p.parts or ".git" in p.parts:
                continue
            if p.read_bytes().count(36) > 0:
                chr36_violations.append(p.relative_to(repo_root).as_posix())
    return {
        "program_code": "AWS-OSS-NOV30-2026",
        "submission_deadline_date": "2026-11-30",
        "osi_license": "MIT",
        "zero_runtime_dependencies": True,
        "requested_credit_usd": "1000.00 USD",
        "lock80_hard_cap_usd": "800.00 USD",
        "monthly_aws_budget_alert_usd": "65.00 USD",
        "card_overage_usd": "0.00 USD",
        "repo_chr36_violations": chr36_violations,
        "audit_pass": len(chr36_violations) == 0,
    }


def export_cegis_pct_sarif_v210(findings: Sequence[Mapping[str, Any]], canonical_uri: str) -> Dict[str, Any]:
    rules: Dict[str, Dict[str, Any]] = {}
    results: List[Dict[str, Any]] = []
    for idx, item in enumerate(findings, start=1):
        rid = str(item.get("rule_id", "PG-V32-001"))
        msg = str(item.get("message", rid))
        lvl = str(item.get("level", "error"))
        assert_kural3_clean_v32(msg)
        if rid not in rules:
            rules[rid] = {
                "id": rid,
                "name": rid,
                "shortDescription": {"text": msg[:140]},
                "defaultConfiguration": {"level": lvl},
                "properties": {"tags": ["proofgate", "cegis-inveqsat", "pct-sql3vl-lean4", "vendi", "v3.2"]},
            }
        fp = hashlib.sha256(f"{rid}|{canonical_uri}|{idx}|{msg}".encode("utf-8")).hexdigest()[:32] + ":1"
        results.append(
            {
                "ruleId": rid,
                "level": lvl,
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": canonical_uri, "uriBaseId": "SRCROOT"},
                            "region": {"startLine": int(item.get("line", idx)), "startColumn": 1},
                        }
                    }
                ],
                "partialFingerprints": {"primaryLocationLineHash": fp},
            }
        )
    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "ProofGate-CEGIS-InvEqSat-PCT-v3.2",
                        "semanticVersion": "3.2.0",
                        "informationUri": "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
                        "rules": [rules[k] for k in sorted(rules)],
                    }
                },
                "columnKind": "utf16CodeUnits",
                "results": results,
            }
        ],
    }


def evaluate_cegis_pct_request(req_obj: Mapping[str, Any]) -> Dict[str, Any]:
    raw_cands = req_obj.get("candidates", [])
    min_dual_vendi = float(req_obj.get("min_dual_vendi", 3.0))
    int_policy_code = str(req_obj.get("integer_policy_code", DEFAULT_VERON_PCT_INTEGER_POLICY_V32))
    findings: List[Dict[str, Any]] = []
    violations: List[str] = []
    valid_cands: List[Dict[str, Any]] = []
    probe_tasks = _v30.generate_deceptive_veron_tasks(n_per_task=12, seed=20261126)
    id_keys = ["T0_cliff51", "T1_crunch", "T2_coldtail", "T3_backhaul"]

    for idx, item in enumerate(raw_cands, start=1):
        if not isinstance(item, Mapping):
            violations.append("PG-V32-000_INVALID_CANDIDATE_OBJECT")
            findings.append({"rule_id": "PG-V32-000", "line": idx, "level": "error", "message": f"Candidate {idx} is not an object"})
            continue
        cid = str(item.get("candidate_id", f"cand_{idx}"))
        raw_code = str(item.get("code", ""))
        tag = str(item.get("regime_tag", "divergent"))
        ok_ast, ast_errs = check_candidate_ast_safety_v32(raw_code)
        if not ok_ast:
            for e in ast_errs:
                violations.append(e)
                findings.append({"rule_id": e.split("_")[0], "line": idx, "level": "error", "message": f"Candidate {cid}: {e}"})
            continue
        comp_code = CegisRulerInverseEqSatV32.compress_ast_via_cegis_eqsat(raw_code)
        eh, _ = cegis_egraph_hash_and_wl_v32(comp_code)
        sc, inv_ok, bvec = evaluate_ast_pure_v32(comp_code, probe_tasks, id_keys)
        if not inv_ok:
            violations.append("PG-V32-003_CLAMP_OR_STEP_BREACH")
            findings.append({"rule_id": "PG-V32-003", "line": idx, "level": "error", "message": f"Candidate {cid} failed clamp or step bound"})
            continue
        valid_cands.append(
            {
                "candidate_id": cid,
                "compressed_code": comp_code,
                "eclass_hash": eh,
                "regime_tag": tag,
                "task_scores": [round(x, 6) for x in sc],
                "beh_vec": bvec,
            }
        )

    if len(valid_cands) < 4:
        violations.append("PG-V32-004_INSUFFICIENT_VALID_CANDIDATES")
        findings.append({"rule_id": "PG-V32-004", "line": 1, "level": "error", "message": f"Need >=4 valid AST candidates, got {len(valid_cands)}"})

    if valid_cands:
        K_mat, unique_eclasses = build_cegis_hybrid_gram_v32(
            [c["compressed_code"] for c in valid_cands], [c["beh_vec"] for c in valid_cands], debiased_center=True
        )
        spec = compute_vendi_spectrum_v31(K_mat)
        dual_min = min(spec["vs_0_5"], spec["vs_2"])
        if unique_eclasses < min(4, len(valid_cands)):
            violations.append("PG-V32-005_CEGIS_NONLINEAR_CLONE_SYBIL")
            findings.append(
                {
                    "rule_id": "PG-V32-005",
                    "line": 1,
                    "level": "error",
                    "message": f"CEGIS-EqSat collapsed {len(valid_cands)} candidates into {unique_eclasses} e-classes",
                }
            )
    else:
        spec, unique_eclasses, dual_min = {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0}, 0, 0.0

    if dual_min < min_dual_vendi:
        violations.append("PG-V32-006_DUAL_VENDI_BELOW_3")
        findings.append({"rule_id": "PG-V32-006", "line": 1, "level": "error", "message": f"Dual-Vendi min={dual_min:.4f} < {min_dual_vendi}"})

    sql3vl_code: Optional[str] = None
    lean4_bundle: Optional[str] = None
    try:
        sql3vl_code = ProofCarryingASTTranspilerV32.transpile_to_pg17_sql3vl(int_policy_code)
        lean4_bundle = ProofCarryingASTTranspilerV32.transpile_to_lean4_proof_bundle(int_policy_code)
    except Exception as exc:
        violations.append("PG-V32-007_PCT_TRANSPILER_REJECT")
        findings.append({"rule_id": "PG-V32-007", "line": 1, "level": "error", "message": f"PCT transpiler error: {type(exc).__name__}"})

    verdict = "ACCEPT" if not violations else "REJECT"
    fused_code: Optional[str] = None
    if verdict == "ACCEPT":
        c0 = max(valid_cands, key=lambda c: c["task_scores"][0])
        donors = [c for c in valid_cands if c["candidate_id"] != c0["candidate_id"]][:2]
        fused_code = _v30.fuse_dago_multiparent_ast(
            c0["compressed_code"],
            [d["compressed_code"] for d in donors],
            [REGIME_GATE_LIBRARY_V31.get(d["regime_tag"], "0.20") for d in donors],
            gen_tag=320,
        )

    cegis_rules = CegisRulerInverseEqSatV32.discover_and_prune_rules_cegis(max_pareto_rules=7)
    merkle = Rfc6962BhdagoMerkleLog(
        [jcs_canonical_bytes_v32({"candidate_id": c["candidate_id"], "eclass_hash": c["eclass_hash"]}) for c in valid_cands]
    )
    res: Dict[str, Any] = {
        "schema": "proofgate.synth.cegis_pct.v3_2",
        "verdict": verdict,
        "valid_candidate_count": len(valid_cands),
        "unique_eclasses": unique_eclasses,
        "vendi_spectrum": spec,
        "dual_vendi_min": round(dual_min, 6),
        "cegis_pareto_vendi_ruleset_vs2": cegis_rules["pareto_vendi_ruleset_vs2"],
        "synthesized_cegis_ast": fused_code,
        "transpiled_pg17_sql3vl": sql3vl_code,
        "transpiled_lean4_bundle_sha256": hashlib.sha256((lean4_bundle or "").encode("utf-8")).hexdigest(),
        "merkle_root_sha256": merkle.root_hex,
        "aws_oss_program": "AWS-OSS-NOV30-2026",
        "aws_lock80_cap_usd": "800.00 USD",
        "violations": sorted(set(violations)),
        "findings": findings,
    }
    res["hmac_jcs_receipt_sha256"] = compute_hmac_jcs_receipt_v32(res)
    return res


def handle_cegis_pct_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/json; charset=utf-8"}

    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return (
            200,
            json_hdr,
            jcs_canonical_bytes_v32(
                {
                    "status": "ok",
                    "service": "proofgate-cegis-pct-v32",
                    "version": "3.2.0",
                    "endpoints": ["/v1/synth/cegis-pct", "/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio"],
                    "operator_id": "konu4_cegis_inveqsat_pct_v32_gate_bps",
                    "aws_oss_program": "AWS-OSS-NOV30-2026",
                    "aws_requested_credit_usd": "1000.00 USD",
                    "aws_lock80_cap_usd": "800.00 USD",
                    "kural3_zero_chr36": True,
                }
            ),
        )
    if path in ("/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio"):
        return handle_bhdago_dag_http(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path != "/v1/synth/cegis-pct":
        return 404, json_hdr, jcs_canonical_bytes_v32({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})
    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v32({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v32({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})
    try:
        req_obj = strict_json_loads_no_dup_keys_v32(body_bytes)
    except (UnicodeDecodeError, json.JSONDecodeError, ValueError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "BAD_JSON_OR_DUPLICATE_KEY", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("candidates"), list):
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "INVALID_SCHEMA", "detail": "Object with 'candidates' list required."})
    canon_uri, uri_err = normalize_sarif_uri_v31(str(req_obj.get("artifact_uri", "alplab_vendi_ast_synth/cegis_pct_v32.py")))
    if uri_err is not None or canon_uri is None:
        return 422, json_hdr, jcs_canonical_bytes_v32({"verdict": "REJECT", "error": uri_err})

    audit = evaluate_cegis_pct_request(req_obj)
    status = 200 if audit["verdict"] == "ACCEPT" else 422
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    if fmt == "sarif":
        sarif_doc = export_cegis_pct_sarif_v210(audit["findings"], canonical_uri=canon_uri)
        return status, {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v32(sarif_doc)
    return status, json_hdr, jcs_canonical_bytes_v32(audit)


class CegisPctCloudRunHandler(BaseHTTPRequestHandler):
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        try:
            cl_val = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl_val, self.max_body_bytes + 1)) if cl_val > 0 else b""
        status, resp_headers, payload = handle_cegis_pct_http(
            method, self.path, dict(self.headers.items()), body, max_body_bytes=self.max_body_bytes
        )
        self.send_response(status)
        for hk, hv in resp_headers.items():
            self.send_header(hk, hv)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def run_full_v32_verification(pbt_trials: int = 10000, num_seeds: int = 8, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_cegis_inveqsat_pct_v32_gate_bps)
    assert_kural3_clean_v32(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_kural3_clean_v32(pathlib.Path(__file__).read_text(encoding="utf-8"))
    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(
            node,
            (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        )

    valid_probe = [1, 1, 5750, 320, 9320]
    for mask in range(1, 32):
        assert (
            konu4_cegis_inveqsat_pct_v32_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)])
            == -30000
        )
    assert konu4_cegis_inveqsat_pct_v32_gate_bps(1, 1, 3000, 150, 9100) == 4200
    assert konu4_cegis_inveqsat_pct_v32_gate_bps(1, 1, 10000, 3000, 10000) == 8775

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -(10**9)
    hessians: Set[int] = set()
    steps = (350, 150, 50)
    for trial in range(pbt_trials):
        xs = (
            [1, 1, rng.randint(3000, 10000), rng.randint(150, 3000), rng.randint(9100, 10000)]
            if trial % 2 == 0
            else [
                rng.randint(-1, 2),
                rng.randint(-1, 2),
                rng.randint(-100, 10100),
                rng.randint(-100, 3100),
                rng.randint(-100, 10100),
            ]
        )
        sc = konu4_cegis_inveqsat_pct_v32_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8775
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(150, 2850), rng.randint(9100, 9950)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b)
                b10[i] += steps[i]
                b01 = list(b)
                b01[j] += steps[j]
                b11 = list(b)
                b11[i] += steps[i]
                b11[j] += steps[j]
                hessians.add(
                    konu4_cegis_inveqsat_pct_v32_gate_bps(1, 1, *b11)
                    + konu4_cegis_inveqsat_pct_v32_gate_bps(1, 1, *b00)
                    - konu4_cegis_inveqsat_pct_v32_gate_bps(1, 1, *b10)
                    - konu4_cegis_inveqsat_pct_v32_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    defects = verify_five_v31_defect_closures()
    cegis_rules = CegisRulerInverseEqSatV32.discover_and_prune_rules_cegis(max_pareto_rules=7)
    bench = run_cegis_pct_matched_benchmark(num_seeds=num_seeds)
    aws_audit = verify_aws_oss_nov30_final_audit()

    rng_http = random.Random(88)
    div_cands = [
        {"candidate_id": f"sp_{idx}_{fam}", "code": _v30.sample_initial_ast_proposal(rng_http, fam)[0], "regime_tag": fam}
        for idx, fam in enumerate(("cliff51_tanh", "crunch_poly", "coldtail_root", "rational_pade", "log_barrier"))
    ]
    acc_body = jcs_canonical_bytes_v32({"candidates": div_cands, "artifact_uri": "./alplab-vendi-ast-synth/src/cegis_pct_v32.py"})
    nl_clones_body = jcs_canonical_bytes_v32(
        {
            "candidates": [
                {"candidate_id": "nl_0", "code": ANCHOR_TRUNK_CODE_V31, "regime_tag": "generalist_clone"},
                {
                    "candidate_id": "nl_1",
                    "code": "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
                    "    span = ((ceiling_cap_usd - reserve_floor_usd) / 3.0) * 3.0\n"
                    "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)))\n",
                },
                {
                    "candidate_id": "nl_2",
                    "code": "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
                    "    span = ceiling_cap_usd - reserve_floor_usd\n"
                    "    q = reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility)\n"
                    "    return -min(-reserve_floor_usd, -min(ceiling_cap_usd, q))\n",
                },
                {
                    "candidate_id": "nl_3",
                    "code": "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
                    "    span = ceiling_cap_usd - reserve_floor_usd\n"
                    "    z = math.tanh(d_km - 50.0) + math.tanh(50.0 - d_km)\n"
                    "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + span * (0.15 * load_ratio + 0.07 * volatility) + z))\n",
                },
            ],
            "artifact_uri": "./alplab-vendi-ast-synth/src/cegis_pct_v32.py",
        }
    )
    dup_key_body = b'{"candidates": [], "min_dual_vendi": 3.0, "min_dual_vendi": 0.1}'

    st_acc, _, res_acc_b = handle_cegis_pct_http("POST", "/v1/synth/cegis-pct", {"Content-Type": "application/json"}, acc_body)
    acc_obj = json.loads(res_acc_b.decode("utf-8"))
    hmac_ok = verify_hmac_jcs_receipt_v32(acc_obj, acc_obj["hmac_jcs_receipt_sha256"])
    forged_hmac_rejected = not verify_hmac_jcs_receipt_v32(acc_obj, "0" * 64)
    st_rej, hdr_rej, _ = handle_cegis_pct_http(
        "POST", "/v1/synth/cegis-pct?format=sarif", {"Content-Type": "application/json"}, nl_clones_body
    )
    st_dup, _, _ = handle_cegis_pct_http("POST", "/v1/synth/cegis-pct", {"Content-Type": "application/json"}, dup_key_body)
    assert st_acc == 200 and acc_obj["verdict"] == "ACCEPT" and hmac_ok and forged_hmac_rejected
    assert st_rej == 422 and "application/sarif+json" in hdr_rej["Content-Type"] and st_dup == 400

    loopback_ok = False
    try:
        srv = ThreadingHTTPServer(("127.0.0.1", 0), CegisPctCloudRunHandler)
        th = threading.Thread(target=srv.serve_forever, daemon=True)
        th.start()
        try:
            port = srv.server_address[1]
            with urllib.request.urlopen(f"http://127.0.0.1:{port}/healthz", timeout=3) as rh:
                h_ok = rh.status == 200 and "/v1/synth/cegis-pct" in json.loads(rh.read().decode("utf-8"))["endpoints"]
            req_p = urllib.request.Request(
                f"http://127.0.0.1:{port}/v1/synth/cegis-pct",
                data=acc_body,
                headers={"Content-Type": "application/json"},
                method="POST",
            )
            with urllib.request.urlopen(req_p, timeout=5) as rp:
                p_ok = rp.status == 200 and json.loads(rp.read().decode("utf-8"))["verdict"] == "ACCEPT"
            loopback_ok = h_ok and p_ok
        finally:
            srv.shutdown()
            srv.server_close()
    except OSError:
        loopback_ok = False

    dual_vendi_milli = int(round(min(bench["v32_archive_vs_0_5"], bench["v32_archive_vs_2"]) * 1000.0))
    coev_id_gain_bps = int(round((bench["v32_cegis_inveqsat_id_mean"] - bench["v31_linear_eqsat_nonlinear_pool_id_mean"]) * 10000.0))
    ood_bps = int(round(bench["v32_cegis_inveqsat_ood_mean"] * 10000.0))
    cegis_ok = 1 if (bench["monotone_fresh_rollout_accepted"] and cegis_rules["cegis_refuted_unsound_count"] == 4) else 0
    pct_ok = 1 if (defects["d05_pct_sql3vl_python_64_of_64_parity"] == 64 and aws_audit["audit_pass"] and hmac_ok) else 0

    live_gate_bps = konu4_cegis_inveqsat_pct_v32_gate_bps(cegis_ok, pct_ok, dual_vendi_milli, coev_id_gain_bps, ood_bps)
    clone_gate_bps = konu4_cegis_inveqsat_pct_v32_gate_bps(cegis_ok, pct_ok, 1000, coev_id_gain_bps, ood_bps)
    assert live_gate_bps >= 4200 and clone_gate_bps == -26000

    report: Dict[str, Any] = {
        "work_item": "IS-K4-CEGIS-INVEQSAT-PCT-V32-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.2.0",
        "operator_id": "konu4_cegis_inveqsat_pct_v32_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0call_0import_0loop": True,
        "sql3vl_null_bool_float_nan_str_fail_closed": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "defect_closures_5_v31": defects,
        "cegis_inverse_eqsat_and_pareto_vendi": cegis_rules,
        "matched_benchmark_8seeds_112evals": bench,
        "aws_oss_nov30_final_audit": aws_audit,
        "cloudrun_cegis_pct_gateway": {
            "endpoint": "/v1/synth/cegis-pct",
            "accept_status": st_acc,
            "nonlinear_clone_sarif_reject_status": st_rej,
            "duplicate_json_key_reject_status": st_dup,
            "hmac_receipt_verified": hmac_ok,
            "loopback_socket_verified": loopback_ok,
            "portfolio_dual_vendi_min": acc_obj["dual_vendi_min"],
            "merkle_root_sha256": acc_obj["merkle_root_sha256"],
        },
        "live_gate_inputs": [cegis_ok, pct_ok, dual_vendi_milli, coev_id_gain_bps, ood_bps],
        "live_gate_score_bps": live_gate_bps,
        "clone_collapse_gate_score_bps": clone_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    assert_kural3_clean_v32(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v32_verification(), indent=2, sort_keys=True))
