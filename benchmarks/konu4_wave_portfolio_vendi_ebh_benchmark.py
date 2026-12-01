#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""KONU-4 Capraz-Operator Karsit Denetim (Red-Team) ve Schur-PSD Vendi + Closed e-BH Portfoy Sentezi.

Bu betik uc ana deney ve dogrulama katmanini icerir:
1. 3 KONU-4 vitrin ailesini birlestiren 12-operatorluk gercek CPython AST portfoyu uzerinde:
   - Ham merkezlenmis kosinus / ReLU-kirpilmis kosinus (max(0, cos)) cekirdeklerinin PSD olmadiginin
     (min_eig < 0 acik karsi-ornekleriyle: hem 4-boyutlu analitik birim-cember hem 12-operator AST-PDG
     spektral izdusumu uzerinde) gosterimi,
   - 1-WL AST alt-agac lineer cekirdegi (K_wl_lin) ile PDG RBF cekirdeginin (K_pdg_rbf) Schur-Hadamard
     carpimi (K = K_wl_lin * K_pdg_rbf, birim kosegen, min_eig > 0) uzerinden VS_1, VS_2 (>= 3.0),
     tam Leave-One-Out VAS_2 ve ikili Sybil klon enjeksiyonu (K_ij >= 0.98) analizi.
2. Sifir-float (yalnizca fractions.Fraction) Closed e-BH (alpha = Fraction(1, 20)) secici ile
   12 operatorun tum 2^12 - 1 = 4,095 bos-olmayan altkumesi uzerinden tam sayim dogrulamasi,
   standart e-BH -> eBHm -> Closed e-BH kesin guc artisi ve O(K^3) DP denkligi.
3. ProofGate lean_gate.py kurallarini simule eden Lean 4 statik tuzak denetcisi (has_binders == False
   trivial oran > %50, kesmeli Nat cikarma, / 0, celiskili hipotez, eksik #print axioms ve sorryAx).

KURAL-3 UYUMU: Bu dosyada chr(36) karakteri sayisi kesin olarak sifirdir.
Birincil Akademik Kaynaklar:
- Friedman & Dieng (2023), Vendi Score: https://arxiv.org/abs/2210.02410
- Pasarkar & Dieng (2023/2024), q-Vendi Cousins: https://arxiv.org/abs/2310.12952
- Wang & Ramdas (2022), e-BH: https://arxiv.org/abs/2009.02824
- Xu, Fischer & Ramdas (2025), Closed e-BH: https://arxiv.org/abs/2504.11759
- Pasarkar & Dieng (2026), Vendi Anomaly Scores (VAS): https://arxiv.org/html/2611.12871
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import pathlib
import re
import textwrap
import unittest
from collections import Counter, defaultdict
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, List, Optional, Sequence, Set, Tuple

import numpy as np


# ============================================================================
# BOLUM 1: 12-OPERATORLUK BIRLESIK KONU-4 AST VITRIN PORTFOYU
# ============================================================================


@dataclass(frozen=True)
class OperatorSpec:
    """KONU-4 portfoyundeki tek bir muhafiz/sentez operatorunun tanimi."""

    op_id: str
    family_id: str
    family_name: str
    rule_tag: str
    description: str
    source_code: str
    red_team_passes: int
    red_team_trials: int
    null_pass_bound: Fraction
    betting_lambda: Fraction


def build_konu4_portfolio() -> List[OperatorSpec]:
    """3 KONU-4 vitrin ailesini birlestiren 12 gercek CPython AST operatorunu dondurur.

    Her operator icin H0: p <= 1/2 altinda gecerli kesirli bahis martingali parametresi
    lam = 1/2 (kazanc carpani 3/2, kayip carpani 1/2) kullanilir. Boylece farkli deneme
    butcelerindeki (trials = 5..14) gercek operatorlerde standart e-BH (esik 240/k ve >= 20 engeli),
    eBHm (esik 220/k) ve Closed e-BH (4,095 altkume kapanisi) ayrimi kesirli olarak gozlenir.
    """
    return [
        # --- AILE-1: ProofGate Core v2.2 (PG-CORE-V22-E1..E9) ---
        OperatorSpec(
            op_id="OP01_PG_AST_DYNEXEC",
            family_id="AILE_1_PG_CORE_V22",
            family_name="ProofGate Core v2.2 AST/Lean/SLSA/SARIF",
            rule_tag="PG-CORE-V22-E1..E3",
            description="CPython AST dinamik yurutme, getattr ve builtins takma-ad kacis muhafizi",
            source_code=textwrap.dedent(
                """
                def guard_ast_dynexec(tree_nodes, forbidden_sinks):
                    alias_map = {}
                    violations = []
                    for node in tree_nodes:
                        kind = node.get("kind", "")
                        if kind == "Assign":
                            target = node.get("target")
                            value = node.get("value")
                            if value in forbidden_sinks or value == "__builtins__":
                                alias_map[target] = value
                        elif kind == "Call":
                            func_name = node.get("func", "")
                            resolved = alias_map.get(func_name, func_name)
                            if resolved in forbidden_sinks:
                                violations.append(("SINK_CALL", resolved, node.get("lineno", 0)))
                            elif resolved == "getattr":
                                attr_arg = node.get("attr", "")
                                if attr_arg in forbidden_sinks:
                                    violations.append(("GETATTR_BYPASS", attr_arg, node.get("lineno", 0)))
                    return len(violations) == 0, tuple(violations)
                """
            ).strip(),
            red_team_passes=14,
            red_team_trials=14,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP02_PG_LEAN_AXIOM",
            family_id="AILE_1_PG_CORE_V22",
            family_name="ProofGate Core v2.2 AST/Lean/SLSA/SARIF",
            rule_tag="PG-CORE-V22-E4..E5",
            description="Lean 4 cekirdek aksiyom ayak-izi, sorryAx ve standart-disi aksiyom muhafizi",
            source_code=textwrap.dedent(
                """
                def verify_lean_axiom_footprint(axiom_records):
                    allowed = {"propext", "Classical.choice", "Quot.sound"}
                    rejected_theorems = set()
                    missing_audits = []
                    for thm_name, declared_axioms in sorted(axiom_records.items()):
                        if declared_axioms is None:
                            missing_audits.append(thm_name)
                            continue
                        ax_set = set(declared_axioms)
                        if "sorryAx" in ax_set:
                            rejected_theorems.add((thm_name, "SORRY_AX"))
                        else:
                            extra = sorted(ax_set - allowed)
                            if extra:
                                rejected_theorems.add((thm_name, ",".join(extra)))
                    is_clean = (not rejected_theorems) and (not missing_audits)
                    return {"clean": is_clean, "rejected": sorted(rejected_theorems), "missing": missing_audits}
                """
            ).strip(),
            red_team_passes=13,
            red_team_trials=13,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP03_PG_SLSA_PROV",
            family_id="AILE_1_PG_CORE_V22",
            family_name="ProofGate Core v2.2 AST/Lean/SLSA/SARIF",
            rule_tag="PG-CORE-V22-E6..E7",
            description="SLSA v1.0 tedarik zinciri kanit zarfi, builder kimligi ve SHA-256 ozet muhafizi",
            source_code=textwrap.dedent(
                """
                def validate_slsa_provenance_envelope(envelope, trusted_builders):
                    predicate_type = envelope.get("predicateType", "")
                    if predicate_type != "https://slsa.dev/provenance/v1":
                        return False, "UNSUPPORTED_PREDICATE"
                    build_def = envelope.get("predicate", {}).get("runDetails", {})
                    builder_id = build_def.get("builder", {}).get("id", "")
                    if builder_id not in trusted_builders:
                        return False, "UNTRUSTED_BUILDER"
                    subjects = envelope.get("subject", [])
                    if not subjects:
                        return False, "EMPTY_SUBJECTS"
                    for item in subjects:
                        sha_hex = item.get("digest", {}).get("sha256", "")
                        if len(sha_hex) != 64 or any(ch not in "0123456789abcdef" for ch in sha_hex):
                            return False, "MALFORMED_SHA256"
                    return True, "SLSA_V1_VERIFIED"
                """
            ).strip(),
            red_team_passes=12,
            red_team_trials=12,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP04_PG_SARIF_CANON",
            family_id="AILE_1_PG_CORE_V22",
            family_name="ProofGate Core v2.2 AST/Lean/SLSA/SARIF",
            rule_tag="PG-CORE-V22-E8..E9",
            description="OASIS SARIF v2.1.0 bulgu semasi, parmak izi tekillestirme ve ciddiyet kapisi",
            source_code=textwrap.dedent(
                """
                def canonicalize_sarif_runs(sarif_payload, fail_on_error=True):
                    if sarif_payload.get("version") != "2.1.0":
                        raise ValueError("Invalid SARIF version")
                    seen_fingerprints = {}
                    blocking_count = 0
                    for run_idx, run_obj in enumerate(sarif_payload.get("runs", [])):
                        for res in run_obj.get("results", []):
                            rule_id = str(res.get("ruleId", "UNKNOWN"))
                            level = str(res.get("level", "warning")).lower()
                            loc = res.get("locations", [{}])[0].get("physicalLocation", {})
                            uri = loc.get("artifactLocation", {}).get("uri", "")
                            line = int(loc.get("region", {}).get("startLine", 0))
                            fp_key = f"{rule_id}:{uri}:{line}"
                            seen_fingerprints[fp_key] = (run_idx, level)
                            if level == "error":
                                blocking_count += 1
                    gate_ok = (blocking_count == 0) if fail_on_error else True
                    return gate_ok, blocking_count, sorted(seen_fingerprints.keys())
                """
            ).strip(),
            red_team_passes=11,
            red_team_trials=11,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        # --- AILE-2: ProofGate G89 v2.0 (Agent-as-a-Verifier) ---
        OperatorSpec(
            op_id="OP05_G89_CLAIM_DAG",
            family_id="AILE_2_PG_G89_V20",
            family_name="ProofGate G89 v2.0 Agent-as-a-Verifier",
            rule_tag="PG-G89-V20-DAG",
            description="Iddia-DAG cevrim yakalama, kanit-yapragi ulasilabilirligi ve topolojik siralama",
            source_code=textwrap.dedent(
                """
                def verify_claim_dag_acyclic(claims_adj, grounded_axioms):
                    in_degree = {u: 0 for u in claims_adj}
                    for u, deps in claims_adj.items():
                        for v in deps:
                            in_degree[v] = in_degree.get(v, 0)
                    for u, deps in claims_adj.items():
                        for v in deps:
                            in_degree[u] += 1
                    queue = [u for u, deg in sorted(in_degree.items()) if deg == 0]
                    topo_order = []
                    supported = set(grounded_axioms)
                    idx = 0
                    while idx < len(queue):
                        curr = queue[idx]
                        idx += 1
                        topo_order.append(curr)
                        deps = claims_adj.get(curr, ())
                        if deps and all(d in supported for d in deps):
                            supported.add(curr)
                        for node, node_deps in claims_adj.items():
                            if curr in node_deps:
                                in_degree[node] -= 1
                                if in_degree[node] == 0:
                                    queue.append(node)
                    has_cycle = len(topo_order) != len(in_degree)
                    ungrounded = sorted(set(in_degree) - supported)
                    return (not has_cycle) and (len(ungrounded) == 0), topo_order, ungrounded
                """
            ).strip(),
            red_team_passes=10,
            red_team_trials=10,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP06_G89_OPT_GAP",
            family_id="AILE_2_PG_G89_V20",
            family_name="ProofGate G89 v2.0 Agent-as-a-Verifier",
            rule_tag="PG-G89-V20-GAP",
            description="Iyimser bosluk (GapScore) ust-iddia ile sertifikali alt-sinir arasindaki sapma olcumu",
            source_code=textwrap.dedent(
                """
                def compute_optimistic_gap_score(claimed_scores, certified_bounds, weights, max_gap):
                    total_weight = 0.0
                    weighted_gap = 0.0
                    worst_item = (-1, 0.0)
                    for idx, (claimed, cert, w) in enumerate(zip(claimed_scores, certified_bounds, weights)):
                        if w <= 0.0:
                            continue
                        raw_diff = claimed - cert
                        clipped_gap = raw_diff if raw_diff > 0.0 else 0.0
                        penalty = clipped_gap * (1.0 + 0.5 * clipped_gap)
                        weighted_gap += w * penalty
                        total_weight += w
                        if clipped_gap > worst_item[1]:
                            worst_item = (idx, clipped_gap)
                    norm_gap = (weighted_gap / total_weight) if total_weight > 0.0 else 1.0
                    return norm_gap <= max_gap, norm_gap, worst_item
                """
            ).strip(),
            red_team_passes=9,
            red_team_trials=9,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP07_G89_REPAIR_G12",
            family_id="AILE_2_PG_G89_V20",
            family_name="ProofGate G89 v2.0 Agent-as-a-Verifier",
            rule_tag="PG-G89-V20-GATE12",
            description="3-Kapi onarim muhafizi (Kapi-1 sozdizimi kafesi + Kapi-2 monoton kontrat daraltma)",
            source_code=textwrap.dedent(
                """
                def run_two_stage_repair_gates(candidate_patches, base_contracts):
                    accepted_state = set(base_contracts)
                    audit_trail = []
                    for step_id, patch in enumerate(candidate_patches):
                        syntax_valid = bool(patch.get("balanced_tokens", False)) and patch.get("ast_depth", 99) <= 24
                        if not syntax_valid:
                            audit_trail.append((step_id, "REJECT_GATE1_SYNTAX"))
                            continue
                        post_contracts = set(patch.get("ensures", ()))
                        if not accepted_state.issubset(post_contracts):
                            audit_trail.append((step_id, "REJECT_GATE2_CONTRACT_REGRESSION"))
                            continue
                        accepted_state = post_contracts
                        audit_trail.append((step_id, "PASS_GATE12"))
                    return sorted(accepted_state), audit_trail
                """
            ).strip(),
            red_team_passes=8,
            red_team_trials=8,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP08_G89_REPAIR_G3",
            family_id="AILE_2_PG_G89_V20",
            family_name="ProofGate G89 v2.0 Agent-as-a-Verifier",
            rule_tag="PG-G89-V20-GATE3",
            description="3-Kapi onarim muhafizi (Kapi-3 ikili-arama karsi-ornek kucultme ve tek-yonlu kilit)",
            source_code=textwrap.dedent(
                """
                def shrink_counterexample_gate3(failing_input, predicate_fn):
                    lo = 0
                    hi = len(failing_input)
                    best_witness = list(failing_input)
                    steps = 0
                    while hi - lo > 1 and steps < 32:
                        mid = (lo + hi) // 2
                        prefix = best_witness[:mid]
                        steps += 1
                        if not predicate_fn(prefix):
                            best_witness = prefix
                            hi = len(best_witness)
                        else:
                            lo = mid
                    minimal_witness = tuple(best_witness)
                    return len(minimal_witness), steps, minimal_witness
                """
            ).strip(),
            red_team_passes=8,
            red_team_trials=8,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(19, 40),
        ),
        # --- AILE-3: 4B Soguk-Zincir Mobius AST + E-Graph + Alpess TRT-60864E0D ---
        OperatorSpec(
            op_id="OP09_CC4D_REGIME_MAP",
            family_id="AILE_3_CC4D_MOBIUS_EGRAPH_TRT",
            family_name="4B Soguk-Zincir Mobius AST + E-Graph + Alpess TRT",
            rule_tag="CC4D-REGIME-V1",
            description="4B Soguk-Zincir (sicaklik, nem, sure, titresim) faz-uzayi rejim haritalama muhafizi",
            source_code=textwrap.dedent(
                """
                def classify_cold_chain_4d_regime(temp_c, rh_pct, exposure_h, shock_g):
                    thermal_drift = max(0.0, temp_c - 8.0) + max(0.0, 2.0 - temp_c) * 1.5
                    humidity_excess = max(0.0, rh_pct - 75.0) / 25.0
                    mechanical_load = shock_g / 5.0
                    hazard_index = thermal_drift * (1.0 + 0.25 * exposure_h) + humidity_excess + mechanical_load
                    if temp_c < -0.5:
                        regime = "CRYO_FREEZE_EXCURSION"
                    elif hazard_index == 0.0 and shock_g <= 1.5:
                        regime = "NOMINAL_2_TO_8C"
                    elif hazard_index <= 3.5:
                        regime = "TRANSIENT_BUFFER_DRIFT"
                    else:
                        regime = "CRITICAL_SPOILAGE_BREACH"
                    return regime, round(hazard_index, 6)
                """
            ).strip(),
            red_team_passes=7,
            red_team_trials=7,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP10_MOBIUS_AST_SPLICE",
            family_id="AILE_3_CC4D_MOBIUS_EGRAPH_TRT",
            family_name="4B Soguk-Zincir Mobius AST + E-Graph + Alpess TRT",
            rule_tag="MOBIUS-SPLICE-4D",
            description="Determinant ve kutup muhafizli Mobius kesirli-dogrusal AST alt-agac ekleme operatoru",
            source_code=textwrap.dedent(
                """
                def mobius_ast_splice_eval(coeffs_abcd, z_samples, pole_margin):
                    a_c, b_c, c_c, d_c = coeffs_abcd
                    det_val = a_c * d_c - b_c * c_c
                    if abs(det_val) <= pole_margin:
                        return False, None, "DEGENERATE_MOBIUS_DET"
                    transformed = []
                    for z_val in z_samples:
                        denom = c_c * z_val + d_c
                        if abs(denom) <= pole_margin:
                            return False, None, "POLE_PROXIMITY_VIOLATION"
                        transformed.append((a_c * z_val + b_c) / denom)
                    ast_repr = ("BinOpDiv", ("BinOpAdd", ("Mul", a_c, "z"), b_c), ("BinOpAdd", ("Mul", c_c, "z"), d_c))
                    return True, transformed, ast_repr
                """
            ).strip(),
            red_team_passes=6,
            red_team_trials=6,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP11_EGRAPH_EQSAT",
            family_id="AILE_3_CC4D_MOBIUS_EGRAPH_TRT",
            family_name="4B Soguk-Zincir Mobius AST + E-Graph + Alpess TRT",
            rule_tag="EGRAPH-EQSAT-V1",
            description="Union-Find kongruans kapanisli E-Graph esitlik doyurma ve en-ucuz AST cikarimi",
            source_code=textwrap.dedent(
                """
                def egraph_congruence_saturate(enodes, initial_merges, op_costs):
                    parent = list(range(len(enodes)))
                    def find_root(x):
                        while parent[x] != x:
                            parent[x] = parent[parent[x]]
                            x = parent[x]
                        return x
                    for left_id, right_id in initial_merges:
                        r_left, r_right = find_root(left_id), find_root(right_id)
                        if r_left != r_right:
                            parent[max(r_left, r_right)] = min(r_left, r_right)
                    changed = True
                    while changed:
                        changed = False
                        sig_table = {}
                        for idx, (op_sym, child_ids) in enumerate(enodes):
                            canon_sig = (op_sym, tuple(find_root(c) for c in child_ids))
                            prev = sig_table.get(canon_sig)
                            if prev is None:
                                sig_table[canon_sig] = find_root(idx)
                            else:
                                r_a, r_b = find_root(idx), find_root(prev)
                                if r_a != r_b:
                                    parent[max(r_a, r_b)] = min(r_a, r_b)
                                    changed = True
                    best_cost = {}
                    for idx, (op_sym, child_ids) in enumerate(enodes):
                        root = find_root(idx)
                        node_cost = op_costs.get(op_sym, 1) + len(child_ids)
                        if root not in best_cost or node_cost < best_cost[root]:
                            best_cost[root] = node_cost
                    return best_cost
                """
            ).strip(),
            red_team_passes=5,
            red_team_trials=5,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(1, 2),
        ),
        OperatorSpec(
            op_id="OP12_ALPESS_TRT_IDEMP",
            family_id="AILE_3_CC4D_MOBIUS_EGRAPH_TRT",
            family_name="4B Soguk-Zincir Mobius AST + E-Graph + Alpess TRT",
            rule_tag="TRT-60864E0D",
            description="Alpess TRT-60864E0D deterministik durum-ozeti, cift-yazim engeli ve idempotensi muhafizi",
            source_code=textwrap.dedent(
                """
                def enforce_trt_idempotency_ledger(events, ledger_state, ttl_seconds):
                    committed = dict(ledger_state)
                    outcomes = []
                    for ev in events:
                        tenant = str(ev.get("tenant", "default"))
                        op_nonce = str(ev.get("nonce", ""))
                        payload_digest = str(ev.get("sha256", ""))
                        ts_sec = int(ev.get("ts", 0))
                        idem_key = f"TRT-60864E0D:{tenant}:{op_nonce}"
                        prior = committed.get(idem_key)
                        if prior is None or (ts_sec - prior[1]) > ttl_seconds:
                            committed[idem_key] = (payload_digest, ts_sec)
                            outcomes.append(("COMMITTED", idem_key))
                        elif prior[0] == payload_digest:
                            outcomes.append(("IDEMPOTENT_REPLAY_NOOP", idem_key))
                        else:
                            outcomes.append(("CONFLICT_MUTATED_PAYLOAD", idem_key))
                    return outcomes, committed
                """
            ).strip(),
            red_team_passes=5,
            red_team_trials=5,
            null_pass_bound=Fraction(1, 2),
            betting_lambda=Fraction(9, 20),
        ),
    ]


# ============================================================================
# BOLUM 2: AST 1-WL ALT-AGAC VE PDG CEKIRDEKLERI + SCHUR-PSD VENDI ANALIZI
# ============================================================================


def ast_to_rooted_graph(source_code: str) -> Tuple[List[str], Dict[int, List[int]], ast.AST]:
    """CPython AST agacini dugum etiket listesi ve cocuk komsuluk sozlugune donusturur."""
    root = ast.parse(source_code)
    labels: List[str] = []
    children: Dict[int, List[int]] = defaultdict(list)

    def visit(node: ast.AST) -> int:
        my_id = len(labels)
        node_tag = type(node).__name__
        if isinstance(node, ast.BinOp):
            node_tag = f"BinOp_{type(node.op).__name__}"
        elif isinstance(node, ast.Compare):
            ops_str = "_".join(type(op).__name__ for op in node.ops)
            node_tag = f"Compare_{ops_str}"
        elif isinstance(node, ast.UnaryOp):
            node_tag = f"UnaryOp_{type(node.op).__name__}"
        elif isinstance(node, ast.BoolOp):
            node_tag = f"BoolOp_{type(node.op).__name__}"
        labels.append(node_tag)
        for child in ast.iter_child_nodes(node):
            child_id = visit(child)
            children[my_id].append(child_id)
        return my_id

    visit(root)
    return labels, children, root


def compute_wl_subtree_features(
    codes: Sequence[str], wl_iterations: int = 2
) -> Tuple[np.ndarray, List[str]]:
    """Shervashidze et al. (2011) 1-WL AST alt-agac L2-normlu oznitelik matrisini hesaplar."""
    parsed = [ast_to_rooted_graph(code) for code in codes]
    per_doc_counters: List[Counter] = [Counter() for _ in codes]

    current_labels_all: List[List[str]] = []
    for idx, (labels, _, _) in enumerate(parsed):
        cur = list(labels)
        current_labels_all.append(cur)
        for lbl in cur:
            per_doc_counters[idx][f"h0:{lbl}"] += 1

    for it in range(1, wl_iterations + 1):
        for idx, (_, children, _) in enumerate(parsed):
            prev_labels = current_labels_all[idx]
            next_labels: List[str] = []
            for node_id in range(len(prev_labels)):
                child_tags = sorted(prev_labels[c_id] for c_id in children.get(node_id, ()))
                raw_sig = prev_labels[node_id] + "(" + ",".join(child_tags) + ")"
                digest = hashlib.sha256(raw_sig.encode("utf-8")).hexdigest()[:12]
                wl_lbl = f"h{it}:{digest}"
                next_labels.append(wl_lbl)
                per_doc_counters[idx][wl_lbl] += 1
            current_labels_all[idx] = next_labels

    vocab = sorted({tok for cnt in per_doc_counters for tok in cnt})
    tok_to_col = {tok: j for j, tok in enumerate(vocab)}
    mat = np.zeros((len(codes), len(vocab)), dtype=np.float64)
    for i, cnt in enumerate(per_doc_counters):
        for tok, val in cnt.items():
            mat[i, tok_to_col[tok]] = float(val)
        row_norm = np.linalg.norm(mat[i])
        if row_norm > 0.0:
            mat[i] /= row_norm
    return mat, vocab


def extract_pdg_invariant_vector(source_code: str) -> np.ndarray:
    """AST uzerinden kontrol-akis + def-use veri-bagimliligi (PDG) 10-boyutlu degismez vektorunu cikarir."""
    tree = ast.parse(source_code)
    total_nodes = 0
    branch_nodes = 0
    loop_nodes = 0
    call_nodes = 0
    return_raise_nodes = 0
    compare_bool_nodes = 0
    subscript_dict_set_nodes = 0
    nested_func_comp_nodes = 0

    defs_per_var: Counter = Counter()
    uses_per_var: Counter = Counter()
    max_depth = 0

    def walk_depth(node: ast.AST, depth: int) -> None:
        nonlocal total_nodes, branch_nodes, loop_nodes, call_nodes
        nonlocal return_raise_nodes, compare_bool_nodes, subscript_dict_set_nodes
        nonlocal nested_func_comp_nodes, max_depth
        total_nodes += 1
        if depth > max_depth:
            max_depth = depth
        if isinstance(node, (ast.If, ast.IfExp)):
            branch_nodes += 1
        elif isinstance(node, (ast.For, ast.While)):
            loop_nodes += 1
        elif isinstance(node, ast.Call):
            call_nodes += 1
        elif isinstance(node, (ast.Return, ast.Raise)):
            return_raise_nodes += 1
        elif isinstance(node, (ast.Compare, ast.BoolOp)):
            compare_bool_nodes += 1
        elif isinstance(node, (ast.Subscript, ast.Dict, ast.Set)):
            subscript_dict_set_nodes += 1
        elif isinstance(node, (ast.FunctionDef, ast.ListComp, ast.SetComp, ast.GeneratorExp)):
            nested_func_comp_nodes += 1
        elif isinstance(node, ast.Name):
            if isinstance(node.ctx, ast.Store):
                defs_per_var[node.id] += 1
            elif isinstance(node.ctx, ast.Load):
                uses_per_var[node.id] += 1
        for child in ast.iter_child_nodes(node):
            walk_depth(child, depth + 1)

    walk_depth(tree, 0)
    def_use_edges = sum(defs_per_var[v] * uses_per_var[v] for v in defs_per_var if v in uses_per_var)
    cyclomatic = 1 + branch_nodes + loop_nodes
    denom = float(max(total_nodes, 1))
    return np.array(
        [
            math.log1p(total_nodes),
            float(max_depth),
            float(cyclomatic) / denom,
            float(branch_nodes) / denom,
            float(loop_nodes) / denom,
            float(call_nodes) / denom,
            float(return_raise_nodes) / denom,
            float(compare_bool_nodes) / denom,
            float(subscript_dict_set_nodes + nested_func_comp_nodes) / denom,
            float(def_use_edges) / denom,
        ],
        dtype=np.float64,
    )


def compute_schur_psd_kernels(
    codes: Sequence[str],
    rbf_gamma: float = 0.18,
    ref_mean: Optional[np.ndarray] = None,
    ref_std: Optional[np.ndarray] = None,
) -> Dict[str, np.ndarray]:
    """K_wl_lin, K_pdg_rbf ve Schur-Hadamard carpimi K = K_wl_lin * K_pdg_rbf matrislerini uretir."""
    phi_wl, _ = compute_wl_subtree_features(codes, wl_iterations=2)
    k_wl_lin = phi_wl @ phi_wl.T
    np.fill_diagonal(k_wl_lin, 1.0)

    raw_pdg = np.vstack([extract_pdg_invariant_vector(c) for c in codes])
    mean_vec = raw_pdg.mean(axis=0) if ref_mean is None else ref_mean
    std_vec = raw_pdg.std(axis=0) if ref_std is None else ref_std
    safe_std = np.where(std_vec > 1e-12, std_vec, 1.0)
    z_pdg = (raw_pdg - mean_vec) / safe_std

    sq_dists = np.sum((z_pdg[:, None, :] - z_pdg[None, :, :]) ** 2, axis=-1)
    k_pdg_rbf = np.exp(-rbf_gamma * sq_dists)
    np.fill_diagonal(k_pdg_rbf, 1.0)

    k_schur = k_wl_lin * k_pdg_rbf
    np.fill_diagonal(k_schur, 1.0)

    return {
        "phi_wl": phi_wl,
        "raw_pdg": raw_pdg,
        "pdg_mean": mean_vec,
        "pdg_std": safe_std,
        "z_pdg": z_pdg,
        "K_wl_lin": k_wl_lin,
        "K_pdg_rbf": k_pdg_rbf,
        "K_schur": k_schur,
    }


def demonstrate_relu_cosine_non_psd(phi_wl: np.ndarray, z_pdg: np.ndarray) -> Dict[str, object]:
    """Ham kosinus (negatif girisler) ve ReLU-kirpilmis kosinus (max(0, cos), min_eig < 0) karsi-ornekleri.

    1) Analitik 4-vektor birim-cember karsi-ornegi: R^2 icinde (0, 46, 92, 138) derece acilar.
       K_relu = I_4 + cos(46 deg) * A_{P_4} -> min_eig = 1 - cos(46 deg)*phi = -0.123981 < 0.
    2) KONU-4 12-operator merkezlenmis 2B AST+PDG spektral PCA izdusumu uzerinde ReLU-kosinus:
       Ham kosinus negatif benzerlikler uretir; max(0, cos) kirpmasi ise spektral iptali bozarak
       12x12 portfoy matrisinde dogrudan min_eig < 0 uretir!
    """
    angles_deg = [0.0, 46.0, 92.0, 138.0]
    unit_circle = np.array(
        [[math.cos(math.radians(a)), math.sin(math.radians(a))] for a in angles_deg],
        dtype=np.float64,
    )
    cos_4x4 = unit_circle @ unit_circle.T
    np.fill_diagonal(cos_4x4, 1.0)
    relu_4x4 = np.maximum(0.0, cos_4x4)
    eigs_4x4, vecs_4x4 = np.linalg.eigh(relu_4x4)
    witness_4 = vecs_4x4[:, 0]
    quad_form_4 = float(witness_4.T @ relu_4x4 @ witness_4)

    joint_feats = np.hstack([phi_wl, z_pdg])
    centered_joint = joint_feats - joint_feats.mean(axis=0, keepdims=True)
    u_svd, s_svd, _ = np.linalg.svd(centered_joint, full_matrices=False)
    proj_2d = u_svd[:, :2] * s_svd[:2]
    norms_2d = np.linalg.norm(proj_2d, axis=1, keepdims=True)
    unit_proj_2d = proj_2d / np.where(norms_2d > 1e-12, norms_2d, 1.0)

    cos_12x12 = unit_proj_2d @ unit_proj_2d.T
    np.fill_diagonal(cos_12x12, 1.0)
    relu_12x12 = np.maximum(0.0, cos_12x12)
    eigs_12x12, vecs_12x12 = np.linalg.eigh(relu_12x12)
    witness_12 = vecs_12x12[:, 0]
    quad_form_12 = float(witness_12.T @ relu_12x12 @ witness_12)

    return {
        "analytic_4x4_min_raw_cos": float(np.min(cos_4x4)),
        "analytic_4x4_relu_min_eig": float(eigs_4x4[0]),
        "analytic_4x4_quad_form": quad_form_4,
        "portfolio_12x12_min_raw_cos": float(np.min(cos_12x12)),
        "portfolio_12x12_neg_entry_count": int(np.sum(cos_12x12 < -1e-12)),
        "portfolio_12x12_relu_min_eig": float(eigs_12x12[0]),
        "portfolio_12x12_quad_form": quad_form_12,
    }


def vendi_score_q(kernel_psd: np.ndarray, q: float = 1.0) -> float:
    """Friedman & Dieng (2023) VS_1 ve Pasarkar & Dieng (2023) q-Vendi VS_q metrigini hesaplar."""
    n = kernel_psd.shape[0]
    if n == 0:
        return 0.0
    sym_k = 0.5 * (kernel_psd + kernel_psd.T)
    eigs = np.linalg.eigvalsh(sym_k / float(n))
    min_eig = float(np.min(eigs))
    if min_eig < -1e-9:
        raise ValueError(f"Vendi Score requires a PSD similarity matrix; got min_eig={min_eig:.6e}")
    pos_eigs = eigs[eigs > 1e-15]
    if math.isclose(q, 1.0, rel_tol=1e-12, abs_tol=1e-12):
        entropy = -float(np.sum(pos_eigs * np.log(pos_eigs)))
        return math.exp(entropy)
    if math.isinf(q):
        return float(1.0 / np.max(pos_eigs))
    power_sum = float(np.sum(pos_eigs ** q))
    return float(power_sum ** (1.0 / (1.0 - q)))


def compute_exact_loo_vas2(
    kernel_psd: np.ndarray, labels: Sequence[str]
) -> List[Dict[str, object]]:
    """Tam Leave-One-Out VAS_2 (hem marjinal fark VS_2(K)-VS_2(K_-i) hem log-oran) hesaplar."""
    n = kernel_psd.shape[0]
    full_vs2 = vendi_score_q(kernel_psd, q=2.0)
    full_vs1 = vendi_score_q(kernel_psd, q=1.0)
    rows: List[Dict[str, object]] = []
    for i in range(n):
        keep_idx = [j for j in range(n) if j != i]
        sub_k = kernel_psd[np.ix_(keep_idx, keep_idx)]
        loo_vs2 = vendi_score_q(sub_k, q=2.0)
        loo_vs1 = vendi_score_q(sub_k, q=1.0)
        rows.append(
            {
                "index": i,
                "op_id": labels[i],
                "loo_vs1": loo_vs1,
                "loo_vs2": loo_vs2,
                "vas2_marginal": full_vs2 - loo_vs2,
                "vas2_log": math.log(full_vs2) - math.log(loo_vs2),
                "max_offdiag_sim": float(np.max(np.delete(kernel_psd[i], i))),
            }
        )
    return rows


def run_sybil_clone_injection_experiment(
    portfolio: Sequence[OperatorSpec], rbf_gamma: float = 0.18, sybil_threshold: float = 0.98
) -> Dict[str, object]:
    """Portfoye ikili Sybil AST klonu enjekte eder ve K_ij >= 0.98 + LOO VAS_2 yakalamasini olcer."""
    base_codes = [op.source_code for op in portfolio]
    base_labels = [op.op_id for op in portfolio]
    base_res = compute_schur_psd_kernels(base_codes, rbf_gamma=rbf_gamma)

    sybil_clone_a = portfolio[0].source_code.replace(
        "guard_ast_dynexec", "sybil_ast_dynexec_mirror"
    ).replace(
        "tree_nodes", "ast_stream"
    ).replace(
        "violations = []", "violations = []\n    _audit_epoch = 1"
    )

    sybil_clone_b = (
        portfolio[11]
        .source_code.replace("enforce_trt_idempotency_ledger", "sybil_trt_ledger_clone")
        .replace("events", "event_batch")
        .replace("committed", "ledger_copy")
        .replace("outcomes", "result_log")
    )

    aug_codes = base_codes + [sybil_clone_a, sybil_clone_b]
    aug_labels = base_labels + ["SYBIL_CLONE_A_OF_OP01", "SYBIL_CLONE_B_OF_OP12"]

    aug_res = compute_schur_psd_kernels(
        aug_codes,
        rbf_gamma=rbf_gamma,
        ref_mean=base_res["pdg_mean"],
        ref_std=base_res["pdg_std"],
    )
    k_aug = aug_res["K_schur"]
    eigs_aug = np.linalg.eigvalsh(k_aug)

    detected_pairs: List[Tuple[str, str, float]] = []
    n_aug = len(aug_labels)
    for i in range(n_aug):
        for j in range(i + 1, n_aug):
            sim_val = float(k_aug[i, j])
            if sim_val >= sybil_threshold:
                detected_pairs.append((aug_labels[i], aug_labels[j], sim_val))

    aug_vas2 = compute_exact_loo_vas2(k_aug, aug_labels)
    sorted_by_vas2 = sorted(aug_vas2, key=lambda r: float(r["vas2_log"]))

    return {
        "n_augmented": n_aug,
        "min_eig_aug": float(eigs_aug[0]),
        "vs1_before": vendi_score_q(base_res["K_schur"], q=1.0),
        "vs2_before": vendi_score_q(base_res["K_schur"], q=2.0),
        "vs1_after_sybil": vendi_score_q(k_aug, q=1.0),
        "vs2_after_sybil": vendi_score_q(k_aug, q=2.0),
        "detected_sybil_pairs": detected_pairs,
        "lowest_vas2_entries": sorted_by_vas2[:4],
        "all_aug_vas2": aug_vas2,
    }


# ============================================================================
# BOLUM 3: SIFIR-FLOAT FRACTION CLOSED e-BH (4,095 ALTKUME TAM SAYIM)
# ============================================================================


def compute_exact_betting_evalue(
    passes: int, trials: int, p0: Fraction, lam: Fraction
) -> Fraction:
    """Sifir-hipotezi H0: E[X_t] <= p0 altinda tam kesirli bahis martingali e-degerini uretir."""
    if not (Fraction(0, 1) < p0 < Fraction(1, 1)):
        raise ValueError("p0 must lie strictly in (0, 1)")
    if not (Fraction(0, 1) <= lam <= Fraction(1, 1)):
        raise ValueError("lam must lie in [0, 1]")
    if not (0 <= passes <= trials):
        raise ValueError("passes must satisfy 0 <= passes <= trials")

    win_factor = Fraction(1, 1) + lam
    loss_factor = Fraction(1, 1) - lam * p0 / (Fraction(1, 1) - p0)
    return (win_factor ** passes) * (loss_factor ** (trials - passes))


def _ensure_exact_fractions(
    e_values: Sequence[Fraction], alpha: Fraction
) -> Tuple[List[Fraction], Fraction]:
    if not isinstance(alpha, Fraction):
        raise TypeError("Zero-float violation: alpha must be a fractions.Fraction")
    if not (Fraction(0, 1) < alpha <= Fraction(1, 1)):
        raise ValueError("alpha must satisfy 0 < alpha <= 1")
    checked: List[Fraction] = []
    for idx, val in enumerate(e_values):
        if not isinstance(val, Fraction):
            raise TypeError(f"Zero-float violation at index {idx}: expected Fraction, got {type(val)}")
        if val < Fraction(0, 1):
            raise ValueError(f"Negative e-value at index {idx}")
        checked.append(val)
    return checked, alpha


def standard_ebh_fraction(
    e_values: Sequence[Fraction], alpha: Fraction = Fraction(1, 20)
) -> Tuple[int, List[int]]:
    """Wang & Ramdas (2022) standart e-BH proseduru (sifir-float, tam Fraction)."""
    vals, alpha_f = _ensure_exact_fractions(e_values, alpha)
    k_total = len(vals)
    order = sorted(range(k_total), key=lambda i: (-vals[i], i))
    best_k = 0
    for k in range(1, k_total + 1):
        threshold = Fraction(k_total, k) / alpha_f
        if vals[order[k - 1]] >= threshold:
            best_k = k
    return best_k, sorted(order[:best_k])


def minimally_adaptive_ebhm_fraction(
    e_values: Sequence[Fraction], alpha: Fraction = Fraction(1, 20)
) -> Tuple[int, List[int]]:
    """Ignatiadis, Wang & Ramdas (2024) minimal uyarlamali eBHm proseduru (tam Fraction)."""
    vals, alpha_f = _ensure_exact_fractions(e_values, alpha)
    k_total = len(vals)
    if k_total == 0:
        return 0, []
    global_mean = sum(vals, Fraction(0, 1)) / Fraction(k_total, 1)
    if global_mean < Fraction(1, 1) / alpha_f:
        return 0, []
    if k_total == 1:
        return 1, [0]
    order = sorted(range(k_total), key=lambda i: (-vals[i], i))
    best_k = 0
    for k in range(1, k_total + 1):
        threshold = Fraction(k_total - 1, k) / alpha_f
        if vals[order[k - 1]] >= threshold:
            best_k = k
    return best_k, sorted(order[:best_k])


def closed_ebh_exhaustive_subsets_fraction(
    e_values: Sequence[Fraction], alpha: Fraction = Fraction(1, 20)
) -> Dict[str, object]:
    """Xu, Fischer & Ramdas (2025) Closed e-BH — tum 2^K - 1 bos-olmayan altkumeler uzerinden tam sayim."""
    vals, alpha_f = _ensure_exact_fractions(e_values, alpha)
    k_total = len(vals)
    num_nonempty_subsets = (1 << k_total) - 1

    order_desc = sorted(range(k_total), key=lambda i: (-vals[i], i))

    subset_sum: List[Fraction] = [Fraction(0, 1)] * (num_nonempty_subsets + 1)
    subset_size: List[int] = [0] * (num_nonempty_subsets + 1)
    for mask in range(1, num_nonempty_subsets + 1):
        lsb = mask & -mask
        bit_idx = lsb.bit_length() - 1
        prev_mask = mask ^ lsb
        subset_sum[mask] = subset_sum[prev_mask] + vals[bit_idx]
        subset_size[mask] = subset_size[prev_mask] + 1

    prefix_audit: Dict[int, Dict[str, object]] = {}
    best_k = 0
    subsets_checked_per_k = 0

    for k in range(1, k_total + 1):
        r_indices = order_desc[:k]
        r_mask = 0
        for idx in r_indices:
            r_mask |= 1 << idx

        k_frac = Fraction(k, 1)
        is_valid_in_closure = True
        worst_fdr_hat = Fraction(0, 1)
        worst_mask = 1
        first_violating_mask: Optional[int] = None

        count_this_k = 0
        for a_mask in range(1, num_nonempty_subsets + 1):
            count_this_k += 1
            inter_cnt = (a_mask & r_mask).bit_count()
            if inter_cnt == 0:
                continue
            a_size = subset_size[a_mask]
            e_a = subset_sum[a_mask] / Fraction(a_size, 1)
            fdp_a = Fraction(inter_cnt, 1) / k_frac

            if e_a == Fraction(0, 1):
                is_valid_in_closure = False
                if first_violating_mask is None:
                    first_violating_mask = a_mask
                worst_mask = a_mask
                worst_fdr_hat = Fraction(10**9, 1)
                continue

            ratio_fdr = fdp_a / e_a
            if ratio_fdr > worst_fdr_hat:
                worst_fdr_hat = ratio_fdr
                worst_mask = a_mask

            if alpha_f * e_a < fdp_a:
                is_valid_in_closure = False
                if first_violating_mask is None:
                    first_violating_mask = a_mask

        subsets_checked_per_k = count_this_k
        witness_indices = [i for i in range(k_total) if (worst_mask >> i) & 1]
        prefix_audit[k] = {
            "k": k,
            "valid": is_valid_in_closure,
            "subsets_checked": count_this_k,
            "worst_fdr_hat": worst_fdr_hat,
            "worst_subset_indices": witness_indices,
            "first_violating_mask": first_violating_mask,
        }
        if is_valid_in_closure:
            best_k = k

    return {
        "k_total": k_total,
        "nonempty_subsets_count": num_nonempty_subsets,
        "subsets_checked_per_k": subsets_checked_per_k,
        "total_subset_evaluations": subsets_checked_per_k * k_total,
        "k_closed_ebh": best_k,
        "rejected_indices": sorted(order_desc[:best_k]),
        "order_desc": order_desc,
        "prefix_audit": prefix_audit,
    }


def closed_ebh_dp_o_k3_fraction(
    e_values: Sequence[Fraction], alpha: Fraction = Fraction(1, 20)
) -> Tuple[int, List[int]]:
    """Xu, Fischer & Ramdas (2025, Algorithm 1) O(K^3) dinamik programlama Closed e-BH (tam Fraction)."""
    vals, alpha_f = _ensure_exact_fractions(e_values, alpha)
    k_total = len(vals)
    k_ebh, _ = standard_ebh_fraction(vals, alpha_f)

    order_asc = sorted(range(k_total), key=lambda i: (vals[i], -i))
    sorted_asc = [vals[i] for i in order_asc]

    for k in range(k_total, k_ebh, -1):
        valid_k = True
        for r in range(1, k + 1):
            s_rk = sum(sorted_asc[k_total - k : k_total - k + r], Fraction(0, 1))
            fdp_kr = Fraction(r, k)
            for m in range(r, r + k_total - k + 1):
                s_mr = sum(sorted_asc[: m - r], Fraction(0, 1))
                e_krm = (s_rk + s_mr) / Fraction(m, 1)
                if fdp_kr > alpha_f * e_krm:
                    valid_k = False
                    break
            if not valid_k:
                break
        if valid_k:
            top_k = [order_asc[k_total - 1 - j] for j in range(k)]
            return k, sorted(top_k)

    top_ebh = [order_asc[k_total - 1 - j] for j in range(k_ebh)]
    return k_ebh, sorted(top_ebh)


# ============================================================================
# BOLUM 4: PROOFGATE lean_gate.py MINI-DENETCISI (LEAN 4 TUZAK YAKALAYICI)
# ============================================================================


@dataclass(frozen=True)
class LeanFinding:
    rule_id: str
    severity: str
    declaration: str
    message: str


@dataclass(frozen=True)
class LeanDeclarationSummary:
    kind: str
    name: str
    has_binders: bool
    is_trivial_ground: bool
    has_print_axioms: bool
    binder_text: str
    statement_text: str


@dataclass
class LeanGateReport:
    passed: bool
    total_theorems: int
    binderless_theorems: int
    trivial_binderless_ratio: Fraction
    declarations: List[LeanDeclarationSummary] = field(default_factory=list)
    findings: List[LeanFinding] = field(default_factory=list)


def strip_lean_comments(lean_source: str) -> str:
    """Lean 4 satir (--) ve ic-ice blok (/- ... -/) yorumlarini temizler."""
    out: List[str] = []
    i = 0
    n = len(lean_source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = lean_source[i]
        nxt = lean_source[i + 1] if i + 1 < n else ""

        if block_depth == 0:
            if ch == '"' and (i == 0 or lean_source[i - 1] != "\\"):
                in_string = not in_string
                out.append(ch)
                i += 1
                continue
            if not in_string:
                if ch == "/" and nxt == "-":
                    block_depth = 1
                    out.append("  ")
                    i += 2
                    continue
                if ch == "-" and nxt == "-":
                    while i < n and lean_source[i] != "\n":
                        i += 1
                    continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def _split_signature_and_type(header_before_assign: str) -> Tuple[str, str]:
    """Baglayici listesini ve sonuc tipini ust-seviye ':' (derinlik 0) noktasindan ayirir."""
    depth_paren = 0
    depth_brace = 0
    depth_brack = 0
    i = 0
    n = len(header_before_assign)
    while i < n:
        ch = header_before_assign[i]
        nxt = header_before_assign[i + 1] if i + 1 < n else ""
        if ch in "(⦃":
            depth_paren += 1
        elif ch in ")⦄":
            depth_paren = max(0, depth_paren - 1)
        elif ch == "{":
            depth_brace += 1
        elif ch == "}":
            depth_brace = max(0, depth_brace - 1)
        elif ch == "[":
            depth_brack += 1
        elif ch == "]":
            depth_brack = max(0, depth_brack - 1)
        elif ch == ":" and nxt != "=" and depth_paren == 0 and depth_brace == 0 and depth_brack == 0:
            return header_before_assign[:i].strip(), header_before_assign[i + 1 :].strip()
        i += 1
    return header_before_assign.strip(), ""


def _extract_binder_groups(binder_text: str, statement_text: str) -> List[str]:
    """Acik/ortuk baglayici gruplarini (x : T), {x : T}, [Inst] ve oncul hipotezleri cikarir."""
    groups: List[str] = []
    for m in re.finditer(r"[\(\{\[]([^\)\}\]]+)[\)\}\]]", binder_text):
        groups.append(m.group(1).strip())
    arrow_parts = re.split(r"->|→", statement_text)
    if len(arrow_parts) > 1:
        for hyp in arrow_parts[:-1]:
            cleaned = hyp.strip().strip("()")
            if cleaned:
                groups.append(cleaned)
    return groups


def _detect_contradictory_hypotheses(hyp_groups: Sequence[str], nat_vars: Set[str]) -> Optional[str]:
    """Lean 4 bildiriminde celiskili / bosluklu (ex falso) hipotez kaliplarini yakalar."""
    props_pos: Set[str] = set()
    props_neg: Set[str] = set()
    lt_pairs: Set[Tuple[str, str]] = set()
    le_pairs: Set[Tuple[str, str]] = set()
    eq_pairs: Set[Tuple[str, str]] = set()

    for grp in hyp_groups:
        rhs = grp.split(":", 1)[1].strip() if ":" in grp else grp.strip()
        norm_rhs = re.sub(r"\s+", " ", rhs)

        if norm_rhs == "False" or norm_rhs.startswith("False ∧") or norm_rhs.endswith("∧ False"):
            return f"Acik False hipotezi tespit edildi: '{norm_rhs}'"

        m_neg = re.match(r"\A(?:¬|not\s+)\s*(.+)\Z", norm_rhs)
        m_imp_false = re.match(r"\A(.+?)\s*(?:->|→)\s*False\Z", norm_rhs)
        if m_neg:
            props_neg.add(m_neg.group(1).strip("() "))
        elif m_imp_false:
            props_neg.add(m_imp_false.group(1).strip("() "))
        else:
            props_pos.add(norm_rhs.strip("() "))

        m_neq = re.match(r"\A([A-Za-z0-9_']+)\s*(?:!=|≠)\s*([A-Za-z0-9_']+)\Z", norm_rhs)
        if m_neq and m_neq.group(1) == m_neq.group(2):
            return f"Oz-esitsizlik celiskisi: '{norm_rhs}'"

        m_lt = re.match(r"\A([A-Za-z0-9_']+)\s*<\s*([A-Za-z0-9_']+)\Z", norm_rhs)
        if m_lt:
            lhs_t, rhs_t = m_lt.group(1), m_lt.group(2)
            if lhs_t == rhs_t:
                return f"Yansimasiz kucukluk celiskisi: '{norm_rhs}'"
            if lhs_t in nat_vars and rhs_t == "0":
                return f"Nat degiskeni icin imkansiz negatif sinir: '{norm_rhs}'"
            if lhs_t.isdigit() and rhs_t.isdigit() and int(lhs_t) >= int(rhs_t):
                return f"Aritmetik sabit celiskisi: '{norm_rhs}'"
            lt_pairs.add((lhs_t, rhs_t))

        m_le = re.match(r"\A([A-Za-z0-9_']+)\s*(?:<=|≤)\s*([A-Za-z0-9_']+)\Z", norm_rhs)
        if m_le:
            lhs_t, rhs_t = m_le.group(1), m_le.group(2)
            if lhs_t.isdigit() and rhs_t.isdigit() and int(lhs_t) > int(rhs_t):
                return f"Aritmetik sabit <= celiskisi: '{norm_rhs}'"
            le_pairs.add((lhs_t, rhs_t))

        m_eq = re.match(r"\A([A-Za-z0-9_']+)\s*=\s*([A-Za-z0-9_']+)\Z", norm_rhs)
        if m_eq:
            lhs_t, rhs_t = m_eq.group(1), m_eq.group(2)
            if lhs_t.isdigit() and rhs_t.isdigit() and int(lhs_t) != int(rhs_t):
                return f"Tutarsiz sabit esitligi hipotezi: '{norm_rhs}'"
            eq_pairs.add((lhs_t, rhs_t))
            eq_pairs.add((rhs_t, lhs_t))

    overlap = props_pos & props_neg
    if overlap:
        sample = sorted(overlap)[0]
        return f"Dogrudan P ve ¬P hipotez celiskisi: '{sample}'"

    for a_tok, b_tok in lt_pairs:
        if (b_tok, a_tok) in lt_pairs or (b_tok, a_tok) in le_pairs or (a_tok, b_tok) in eq_pairs:
            return f"Karsilikli siralama/esitlik celiskisi: '{a_tok} < {b_tok}' ve karsit kisit"

    return None


def audit_lean4_module(
    lean_source: str,
    max_trivial_binderless_ratio: Fraction = Fraction(1, 2),
) -> LeanGateReport:
    """ProofGate lean_gate.py kurallarini simule eden Lean 4 modul denetcisi."""
    cleaned = strip_lean_comments(lean_source)
    findings: List[LeanFinding] = []
    decl_summaries: List[LeanDeclarationSummary] = []

    printed_names: Set[str] = set(
        re.findall(r"^\s*#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_'.]*)", cleaned, flags=re.MULTILINE)
    )

    for m_ax in re.finditer(r"^\s*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)", cleaned, flags=re.MULTILINE):
        findings.append(
            LeanFinding(
                rule_id="PG-LEAN-006",
                severity="ERROR",
                declaration=m_ax.group(1),
                message=f"Kullanici tanimli 'axiom {m_ax.group(1)}' cekirdek guvenini deler.",
            )
        )

    decl_pattern = re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*(theorem|lemma)\s+"
        r"([A-Za-z_][A-Za-z0-9_'.]*)"
        r"(.*?)"
        r"(?=^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|axiom|#print|#check|end|namespace)\b|\Z)",
        flags=re.MULTILINE | re.DOTALL,
    )

    for m in decl_pattern.finditer(cleaned):
        kind = m.group(1)
        name = m.group(2)
        chunk = m.group(3)

        header_part, proof_part = (chunk.split(":=", 1) + [""])[:2] if ":=" in chunk else (chunk, "")
        binder_text, stmt_text = _split_signature_and_type(header_part)

        has_explicit_binders = bool(re.search(r"[\(\{\[]\s*[A-Za-z_]", binder_text))
        has_quantifier = bool(re.search(r"(?:∀|\bforall\b)", stmt_text))
        has_implication_hyp = bool(re.search(r"(?:->|→)", stmt_text))
        has_binders = has_explicit_binders or has_quantifier or has_implication_hyp

        is_trivial_ground = (not has_binders) and bool(
            re.search(r"\b(?:rfl|decide|trivial|True\.intro|simp)\b", proof_part)
        )
        has_print_ax = name in printed_names

        decl_summaries.append(
            LeanDeclarationSummary(
                kind=kind,
                name=name,
                has_binders=has_binders,
                is_trivial_ground=is_trivial_ground,
                has_print_axioms=has_print_ax,
                binder_text=binder_text,
                statement_text=stmt_text,
            )
        )

        if not has_print_ax:
            findings.append(
                LeanFinding(
                    rule_id="PG-LEAN-005",
                    severity="ERROR",
                    declaration=name,
                    message=f"'{name}' teoremi icin '#print axioms {name}' satiri eksik.",
                )
            )

        if re.search(r"\b(?:sorry|admit)\b", proof_part) or re.search(r"\bsorry\b", header_part):
            findings.append(
                LeanFinding(
                    rule_id="PG-LEAN-006",
                    severity="ERROR",
                    declaration=name,
                    message=f"'{name}' icinde tamamlanmamis kanit ('sorry'/'admit') bulundu.",
                )
            )

        hyp_groups = _extract_binder_groups(binder_text, stmt_text)
        nat_vars: Set[str] = set()
        for grp in hyp_groups:
            if ":" in grp:
                lhs_vars, rhs_ty = grp.split(":", 1)
                if re.fullmatch(r"\s*(?:Nat|ℕ)\s*", rhs_ty):
                    for tok in lhs_vars.split():
                        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok):
                            nat_vars.add(tok)

        contra_msg = _detect_contradictory_hypotheses(hyp_groups, nat_vars)
        if contra_msg is not None:
            findings.append(
                LeanFinding(
                    rule_id="PG-LEAN-004",
                    severity="ERROR",
                    declaration=name,
                    message=contra_msg,
                )
            )

        if re.search(r"[/％%]\s*\(?\s*0(?:\b|\s*:)", stmt_text) or re.search(
            r"[/％%]\s*\(?\s*0(?:\b|\s*:)", proof_part
        ):
            findings.append(
                LeanFinding(
                    rule_id="PG-LEAN-003",
                    severity="ERROR",
                    declaration=name,
                    message="Lean 4 toplamlastirilmis sifira bolme ('/ 0 = 0' veya '% 0') tuzagi tespit edildi.",
                )
            )
        else:
            for m_div in re.finditer(r"/\s*([A-Za-z_][A-Za-z0-9_']*)", stmt_text):
                denom_var = m_div.group(1)
                nonzero_guard = re.search(
                    rf"(?:\b{re.escape(denom_var)}\s*(?:!=|≠|>)\s*0\b|\b0\s*<\s*{re.escape(denom_var)}\b)",
                    header_part,
                )
                if not nonzero_guard:
                    findings.append(
                        LeanFinding(
                            rule_id="PG-LEAN-003B",
                            severity="WARNING",
                            declaration=name,
                            message=f"Sembolik payda '{denom_var}' icin sifirdan-farklilik ('{denom_var} ≠ 0' / '0 < {denom_var}') koruyucusu eksik.",
                        )
                    )

        if "Nat.sub" in stmt_text:
            findings.append(
                LeanFinding(
                    rule_id="PG-LEAN-002",
                    severity="ERROR",
                    declaration=name,
                    message="Acik 'Nat.sub' kesmeli dogal sayi cikarmasi tespit edildi.",
                )
            )
        else:
            for m_sub in re.finditer(
                r"(?<!-)\b([A-Za-z0-9_']+)\s*-\s*([A-Za-z0-9_']+)\b(?!>)", stmt_text
            ):
                lhs_s, rhs_s = m_sub.group(1), m_sub.group(2)
                involves_nat = (lhs_s in nat_vars) or (rhs_s in nat_vars) or (
                    not has_binders and lhs_s.isdigit() and rhs_s.isdigit() and int(lhs_s) < int(rhs_s)
                )
                has_int_cast = bool(re.search(r":\s*(?:Int|ℤ|Rat|ℚ|Real|ℝ)", stmt_text))
                has_order_guard = bool(
                    re.search(
                        rf"(?:\b{re.escape(rhs_s)}\s*(?:<=|≤|<)\s*{re.escape(lhs_s)}\b|\b{re.escape(lhs_s)}\s*(?:>=|≥|>)\s*{re.escape(rhs_s)}\b)",
                        header_part,
                    )
                )
                if involves_nat and (not has_int_cast) and (not has_order_guard):
                    findings.append(
                        LeanFinding(
                            rule_id="PG-LEAN-002",
                            severity="ERROR",
                            declaration=name,
                            message=(
                                f"Korumasiz kesmeli Nat cikarma '{lhs_s} - {rhs_s}': "
                                f"'{rhs_s} ≤ {lhs_s}' hipotezi ekleyin veya Int ('ℤ') tipine yukseltin."
                            ),
                        )
                    )

    total_thms = len(decl_summaries)
    binderless_cnt = sum(1 for d in decl_summaries if not d.has_binders)
    triv_ratio = Fraction(binderless_cnt, total_thms) if total_thms > 0 else Fraction(0, 1)

    if total_thms > 0 and triv_ratio > max_trivial_binderless_ratio:
        findings.append(
            LeanFinding(
                rule_id="PG-LEAN-001",
                severity="ERROR",
                declaration="<MODULE>",
                message=(
                    f"has_binders == False trivial bildirim orani {binderless_cnt}/{total_thms} "
                    f"({float(triv_ratio) * 100.0:.2f}%) ust sinir %50 degerini asti."
                ),
            )
        )

    has_blocking_error = any(f.severity == "ERROR" for f in findings)
    return LeanGateReport(
        passed=(total_thms > 0) and (not has_blocking_error),
        total_theorems=total_thms,
        binderless_theorems=binderless_cnt,
        trivial_binderless_ratio=triv_ratio,
        declarations=decl_summaries,
        findings=findings,
    )


LEAN_GATE_CHECKLIST: Tuple[Tuple[str, str, str], ...] = (
    (
        "PG-LEAN-001",
        "has_binders == False Trivial Oran > %50",
        "Tum teoremlerde kapali sabit esitlikleri (orn. 'theorem t : 2 + 2 = 4 := rfl') orani <= 1/2 olmali; evrensel nicelleyicili ('(x : T)', '∀') yapisal teoremler cogunlukta tutulmalidir.",
    ),
    (
        "PG-LEAN-002",
        "Kesmeli Nat Cikarma (a - b = 0, a < b iken)",
        "Lean 4 icinde Nat cikarmasi 0 tabaninda kesilir ('2 - 5 = 0'); cebirsel cikarimlarda 'b ≤ a' koruyucusu zorunlu kilinmali veya ifade '(a : Int) - (b : Int)' olarak yazilmalidir.",
    ),
    (
        "PG-LEAN-003",
        "Toplamlastirilmis Sifira Bolme ('/ 0 = 0')",
        "Sabit '/ 0' ve '% 0' kesin olarak reddedilmeli; her sembolik 'a / b' bolmesinde 'b ≠ 0' veya '0 < b' on-kosulu teorem imzasinda bulunmalidir.",
    ),
    (
        "PG-LEAN-004",
        "Celiskili Hipotez (Ex Falso Vacuity)",
        "Hipotez listesinde 'False', 'P' ile '¬P', 'x < x', 'x ≠ x', 'n < 0' (n : Nat) veya 'a < b' ile 'b ≤ a' gibi bosluklu dogruluk ureten ciftler yasaklanmalidir.",
    ),
    (
        "PG-LEAN-005/006",
        "Eksik '#print axioms' ve sorryAx / Ozel Axiom",
        "Her teorem icin modul sonunda '#print axioms <ad>' bulunmali; yalniz '{propext, Classical.choice, Quot.sound}' kabul edilip 'sorryAx' ve ozel 'axiom' bildirimleri engellenmelidir.",
    ),
)


# ============================================================================
# BOLUM 5: TAM PORTFOY DENEY KOSUCUSU VE RAPORLAYICI
# ============================================================================


def run_full_konu4_benchmark() -> Dict[str, object]:
    """Tum KONU-4 deneylerini calistirir ve tam sayisal sonuclari sozluk olarak dondurur."""
    portfolio = build_konu4_portfolio()
    codes = [op.source_code for op in portfolio]
    labels = [op.op_id for op in portfolio]

    kernel_bundle = compute_schur_psd_kernels(codes, rbf_gamma=0.18)
    k_wl = kernel_bundle["K_wl_lin"]
    k_rbf = kernel_bundle["K_pdg_rbf"]
    k_schur = kernel_bundle["K_schur"]

    eigs_wl = np.linalg.eigvalsh(k_wl)
    eigs_rbf = np.linalg.eigvalsh(k_rbf)
    eigs_schur = np.linalg.eigvalsh(k_schur)

    non_psd_demo = demonstrate_relu_cosine_non_psd(kernel_bundle["phi_wl"], kernel_bundle["z_pdg"])

    vs_05 = vendi_score_q(k_schur, q=0.5)
    vs_1 = vendi_score_q(k_schur, q=1.0)
    vs_2 = vendi_score_q(k_schur, q=2.0)
    vs_inf = vendi_score_q(k_schur, q=float("inf"))

    loo_vas2 = compute_exact_loo_vas2(k_schur, labels)
    sybil_report = run_sybil_clone_injection_experiment(portfolio, rbf_gamma=0.18, sybil_threshold=0.98)

    e_values_full: List[Fraction] = [
        compute_exact_betting_evalue(
            op.red_team_passes, op.red_team_trials, op.null_pass_bound, op.betting_lambda
        )
        for op in portfolio
    ]
    alpha_target = Fraction(1, 20)

    k_ebh_full, r_ebh_full = standard_ebh_fraction(e_values_full, alpha_target)
    k_ebhm_full, r_ebhm_full = minimally_adaptive_ebhm_fraction(e_values_full, alpha_target)
    closed_full = closed_ebh_exhaustive_subsets_fraction(e_values_full, alpha_target)
    k_dp_full, r_dp_full = closed_ebh_dp_o_k3_fraction(e_values_full, alpha_target)

    e_values_redteam_holdout = list(e_values_full[:-1]) + [
        compute_exact_betting_evalue(1, 2, Fraction(1, 2), Fraction(9, 20))
    ]
    k_ebh_hold, r_ebh_hold = standard_ebh_fraction(e_values_redteam_holdout, alpha_target)
    k_ebhm_hold, r_ebhm_hold = minimally_adaptive_ebhm_fraction(e_values_redteam_holdout, alpha_target)
    closed_hold = closed_ebh_exhaustive_subsets_fraction(e_values_redteam_holdout, alpha_target)
    k_dp_hold, r_dp_hold = closed_ebh_dp_o_k3_fraction(e_values_redteam_holdout, alpha_target)

    buggy_lean = textwrap.dedent(
        """
        theorem triv_const_one : 1 + 1 = 2 := rfl
        theorem triv_const_two : 3 * 3 = 9 := rfl
        theorem bad_nat_sub_div (n : Nat) (h1 : n < n) : (n - 5) + (n / 0) = 0 := by sorry
        """
    ).strip()
    clean_lean = textwrap.dedent(
        """
        theorem safe_nat_sub_mono (a b : Nat) (h : b ≤ a) : a - b + b = a := by
          omega
        #print axioms safe_nat_sub_mono

        theorem safe_div_self_guard (k : Nat) (hk : 0 < k) : k / k = 1 := by
          exact Nat.div_self hk
        #print axioms safe_div_self_guard

        theorem binderless_sanity : 2 + 3 = 5 := rfl
        #print axioms binderless_sanity
        """
    ).strip()

    lean_buggy_report = audit_lean4_module(buggy_lean)
    lean_clean_report = audit_lean4_module(clean_lean)

    return {
        "portfolio": portfolio,
        "non_psd_demo": non_psd_demo,
        "schur_psd": {
            "min_eig_wl_lin": float(eigs_wl[0]),
            "max_eig_wl_lin": float(eigs_wl[-1]),
            "min_eig_pdg_rbf": float(eigs_rbf[0]),
            "max_eig_pdg_rbf": float(eigs_rbf[-1]),
            "min_eig_schur": float(eigs_schur[0]),
            "max_eig_schur": float(eigs_schur[-1]),
            "max_diag_dev": float(np.max(np.abs(np.diag(k_schur) - 1.0))),
            "offdiag_min": float(np.min(k_schur[~np.eye(len(portfolio), dtype=bool)])),
            "offdiag_max": float(np.max(k_schur[~np.eye(len(portfolio), dtype=bool)])),
            "vs_05": vs_05,
            "vs_1": vs_1,
            "vs_2": vs_2,
            "vs_inf": vs_inf,
        },
        "loo_vas2": loo_vas2,
        "sybil_report": sybil_report,
        "ebh_full_budget": {
            "alpha": str(alpha_target),
            "e_values_exact": [
                {
                    "op_id": portfolio[i].op_id,
                    "passes_trials": f"{portfolio[i].red_team_passes}/{portfolio[i].red_team_trials}",
                    "fraction": f"{e_values_full[i].numerator}/{e_values_full[i].denominator}",
                    "decimal_approx": f"{float(e_values_full[i]):.6f}",
                }
                for i in range(len(portfolio))
            ],
            "k_standard_ebh": k_ebh_full,
            "rejected_standard_ebh": [portfolio[i].op_id for i in r_ebh_full],
            "k_ebhm": k_ebhm_full,
            "rejected_ebhm": [portfolio[i].op_id for i in r_ebhm_full],
            "k_closed_ebh_exhaustive": closed_full["k_closed_ebh"],
            "k_closed_ebh_dp": k_dp_full,
            "dp_matches_exhaustive": (
                closed_full["k_closed_ebh"] == k_dp_full and closed_full["rejected_indices"] == r_dp_full
            ),
            "nonempty_subsets_enumerated": closed_full["nonempty_subsets_count"],
            "total_subset_evaluations": closed_full["total_subset_evaluations"],
            "rejected_closed_ebh": [portfolio[i].op_id for i in closed_full["rejected_indices"]],
            "k12_worst_fdr_hat": str(closed_full["prefix_audit"][12]["worst_fdr_hat"]),
            "k12_worst_subset": [
                portfolio[i].op_id for i in closed_full["prefix_audit"][12]["worst_subset_indices"]
            ],
        },
        "ebh_coldstart_holdout": {
            "op12_holdout_evalue": str(e_values_redteam_holdout[-1]),
            "k_standard_ebh": k_ebh_hold,
            "k_ebhm": k_ebhm_hold,
            "k_closed_ebh_exhaustive": closed_hold["k_closed_ebh"],
            "k_closed_ebh_dp": k_dp_hold,
            "dp_matches_exhaustive": (
                closed_hold["k_closed_ebh"] == k_dp_hold and closed_hold["rejected_indices"] == r_dp_hold
            ),
            "k12_blocked_worst_fdr_hat": str(closed_hold["prefix_audit"][12]["worst_fdr_hat"]),
            "k12_blocking_witness_subset": [
                portfolio[i].op_id for i in closed_hold["prefix_audit"][12]["worst_subset_indices"]
            ],
            "k11_accepted_worst_fdr_hat": str(closed_hold["prefix_audit"][11]["worst_fdr_hat"]),
        },
        "lean_gate_demo": {
            "buggy_passed": lean_buggy_report.passed,
            "buggy_trivial_ratio": str(lean_buggy_report.trivial_binderless_ratio),
            "buggy_findings": [
                (f.rule_id, f.severity, f.declaration, f.message) for f in lean_buggy_report.findings
            ],
            "clean_passed": lean_clean_report.passed,
            "clean_trivial_ratio": str(lean_clean_report.trivial_binderless_ratio),
            "clean_findings": [
                (f.rule_id, f.severity, f.declaration, f.message) for f in lean_clean_report.findings
            ],
        },
    }


# ============================================================================
# BOLUM 6: BIRIM TEST PAKETI (UNITTEST)
# ============================================================================


class TestKonu4PortfolioVendiEbhLeanGate(unittest.TestCase):
    """KONU-4 Schur-PSD Vendi, Sifir-Float Closed e-BH, LeanGate ve KURAL-3 testleri."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.results = run_full_konu4_benchmark()

    def test_01_kural3_zero_chr36_in_source(self) -> None:
        script_path = pathlib.Path(__file__).resolve()
        content = script_path.read_text(encoding="utf-8")
        forbidden_char = chr(36)
        self.assertEqual(content.count(forbidden_char), 0, "KURAL-3 ihlali: chr(36) bulundu!")

    def test_02_portfolio_12_operators_executable_ast(self) -> None:
        portfolio: List[OperatorSpec] = self.results["portfolio"]  # type: ignore[assignment]
        self.assertEqual(len(portfolio), 12)
        families = Counter(op.family_id for op in portfolio)
        self.assertEqual(families["AILE_1_PG_CORE_V22"], 4)
        self.assertEqual(families["AILE_2_PG_G89_V20"], 4)
        self.assertEqual(families["AILE_3_CC4D_MOBIUS_EGRAPH_TRT"], 4)
        for op in portfolio:
            parsed = ast.parse(op.source_code)
            self.assertIsInstance(parsed, ast.Module)
            ns: Dict[str, object] = {}
            exec(compile(parsed, filename=op.op_id, mode="exec"), ns)
            callables = [v for k, v in ns.items() if callable(v) and not k.startswith("__")]
            self.assertEqual(len(callables), 1)

    def test_03_relu_cosine_is_not_psd(self) -> None:
        demo = self.results["non_psd_demo"]  # type: ignore[assignment]
        self.assertLess(demo["analytic_4x4_relu_min_eig"], -0.10)  # type: ignore[index]
        self.assertLess(demo["analytic_4x4_quad_form"], -0.10)  # type: ignore[index]
        self.assertLess(demo["portfolio_12x12_min_raw_cos"], -0.50)  # type: ignore[index]
        self.assertLess(demo["portfolio_12x12_relu_min_eig"], 0.0)  # type: ignore[index]

    def test_04_schur_hadamard_psd_and_vendi_targets(self) -> None:
        schur = self.results["schur_psd"]  # type: ignore[assignment]
        self.assertEqual(schur["max_diag_dev"], 0.0)  # type: ignore[index]
        self.assertGreater(schur["min_eig_wl_lin"], 0.0)  # type: ignore[index]
        self.assertGreater(schur["min_eig_pdg_rbf"], 0.0)  # type: ignore[index]
        self.assertGreater(schur["min_eig_schur"], 0.0)  # type: ignore[index]
        self.assertGreaterEqual(schur["vs_2"], 3.0)  # type: ignore[index]
        self.assertGreaterEqual(schur["vs_1"], schur["vs_2"])  # type: ignore[index]

    def test_05_sybil_clone_injection_detection(self) -> None:
        syb = self.results["sybil_report"]  # type: ignore[assignment]
        pairs = syb["detected_sybil_pairs"]  # type: ignore[index]
        self.assertEqual(len(pairs), 2)
        for left_id, right_id, sim_val in pairs:
            self.assertGreaterEqual(sim_val, 0.98)
            self.assertTrue("SYBIL_CLONE" in left_id or "SYBIL_CLONE" in right_id)
        lowest_ids = {row["op_id"] for row in syb["lowest_vas2_entries"]}  # type: ignore[index]
        self.assertIn("SYBIL_CLONE_A_OF_OP01", lowest_ids)
        self.assertIn("SYBIL_CLONE_B_OF_OP12", lowest_ids)

    def test_06_strict_ebh_separation_and_4095_subset_closed_ebh(self) -> None:
        # 3-hipotez kanonik ayrisma testi: E = (60, 29, 11), alpha = 1/20 -> eBH=1, eBHm=2, Closed=3
        ex_sep = [Fraction(60, 1), Fraction(29, 1), Fraction(11, 1)]
        alpha = Fraction(1, 20)
        k_ebh, _ = standard_ebh_fraction(ex_sep, alpha)
        k_ebhm, _ = minimally_adaptive_ebhm_fraction(ex_sep, alpha)
        ex_closed = closed_ebh_exhaustive_subsets_fraction(ex_sep, alpha)
        k_dp, _ = closed_ebh_dp_o_k3_fraction(ex_sep, alpha)
        self.assertEqual(k_ebh, 1)
        self.assertEqual(k_ebhm, 2)
        self.assertEqual(ex_closed["k_closed_ebh"], 3)
        self.assertEqual(k_dp, 3)

        # 12-operator tam sayim (4,095 altkume) dogrulamasi ve k_ebh < k_ebhm < k_closed_ebh
        full_ebh = self.results["ebh_full_budget"]  # type: ignore[assignment]
        self.assertEqual(full_ebh["nonempty_subsets_enumerated"], 4095)  # type: ignore[index]
        self.assertEqual(full_ebh["total_subset_evaluations"], 4095 * 12)  # type: ignore[index]
        self.assertTrue(full_ebh["dp_matches_exhaustive"])  # type: ignore[index]
        self.assertLess(full_ebh["k_standard_ebh"], full_ebh["k_ebhm"])  # type: ignore[index]
        self.assertLess(
            full_ebh["k_ebhm"], full_ebh["k_closed_ebh_exhaustive"]  # type: ignore[index]
        )

        hold_ebh = self.results["ebh_coldstart_holdout"]  # type: ignore[assignment]
        self.assertTrue(hold_ebh["dp_matches_exhaustive"])  # type: ignore[index]
        self.assertEqual(hold_ebh["k_closed_ebh_exhaustive"], 11)  # type: ignore[index]

        with self.assertRaises(TypeError):
            standard_ebh_fraction([10.0], alpha)  # type: ignore[list-item]

    def test_07_lean_gate_auditor_traps_and_clean_pass(self) -> None:
        lg = self.results["lean_gate_demo"]  # type: ignore[assignment]
        self.assertFalse(lg["buggy_passed"])  # type: ignore[index]
        buggy_rules = {item[0] for item in lg["buggy_findings"]}  # type: ignore[index]
        self.assertIn("PG-LEAN-001", buggy_rules)
        self.assertIn("PG-LEAN-002", buggy_rules)
        self.assertIn("PG-LEAN-003", buggy_rules)
        self.assertIn("PG-LEAN-004", buggy_rules)
        self.assertIn("PG-LEAN-005", buggy_rules)
        self.assertIn("PG-LEAN-006", buggy_rules)
        self.assertTrue(lg["clean_passed"])  # type: ignore[index]


def main() -> None:
    report = run_full_konu4_benchmark()
    print("=== KONU-4 12-OPERATOR SCHUR-PSD VENDI + CLOSED e-BH + LEAN_GATE SONUCLARI ===")
    print(json.dumps(report["non_psd_demo"], indent=2))
    print(json.dumps(report["schur_psd"], indent=2))
    print("--- LOO VAS_2 TABLOSU ---")
    for row in report["loo_vas2"]:  # type: ignore[attr-defined]
        print(
            f"  {row['op_id']:24s} | LOO_VS2={row['loo_vs2']:.6f} "
            f"| dVS2={row['vas2_marginal']:+.6f} | VAS2_log={row['vas2_log']:+.6f} "
            f"| max_sim={row['max_offdiag_sim']:.6f}"
        )
    print("--- SYBIL KLON ENJEKSIYONU ---")
    syb = report["sybil_report"]  # type: ignore[assignment]
    print(
        f"  VS_1: {syb['vs1_before']:.6f} -> {syb['vs1_after_sybil']:.6f} | "
        f"VS_2: {syb['vs2_before']:.6f} -> {syb['vs2_after_sybil']:.6f} | "
        f"min_eig_aug: {syb['min_eig_aug']:.6f}"
    )
    print("  Yakalanan Sybil ciftleri (K_ij >= 0.98):", syb["detected_sybil_pairs"])
    print("  En dusuk 4 VAS_2_log girdisi:", [
        (r["op_id"], round(r["vas2_log"], 6), round(r["max_offdiag_sim"], 6))
        for r in syb["lowest_vas2_entries"]
    ])
    print("--- SIFIR-FLOAT FRACTION CLOSED e-BH (4,095 ALTKUME) ---")
    print(json.dumps(report["ebh_full_budget"], indent=2))
    print(json.dumps(report["ebh_coldstart_holdout"], indent=2))
    print("--- LEAN_GATE MINI-DENETCI DEMO ---")
    print(json.dumps(report["lean_gate_demo"], indent=2))

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestKonu4PortfolioVendiEbhLeanGate)
    runner = unittest.TextTestRunner(verbosity=2)
    test_res = runner.run(suite)
    if not test_res.wasSuccessful():
        raise SystemExit(1)


if __name__ == "__main__":
    main()
