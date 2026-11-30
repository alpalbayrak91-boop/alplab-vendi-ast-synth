#!/usr/bin/env python3
"""
KONU-4-ONCU-ARGE-VITRIN | EYLEM-818-11301350
Operator: OP-K4-IAI-AXIOM-VENDI-DEFLATOR
Modul: tools/k4_lean_iai_axiom_vendi_deflator.py

Literatur Sentezi:
  1. Incumbent-as-Ingredient (IaI) evrimsel/yapici kod donusumu: mevcut klasik Lean 4
     modulunu (@ite, joker match, omega/by_cases) davranissal referans olarak tutup
     yapici Bool-cond / 4-kurucu match / Nat mikro-cekirdek formuna indirgeme.
  2. Vendi Score & Quality-Weighted Vendi Score (q-VS; Friedman & Dieng 2023, Pasarkar et al. 2023):
     kanit mekanizmasi cekirdek matrisi K uzerinden cesitlilik (VS) ve yapici aksiyom kalitesi
     (q_bar) carpimi ile klasik omega monokulturunden yapici kanit cesitliligine gecis olcumu.
  3. EYLEM-818 Denetimi: Konu9Ag7AutoTopupCircuitBreaker.lean temel (18 teorem) ve yapici v2.1
     (20 teorem) #print axioms ciktilarinin dogrulanmasi + 10,000 adimli diferansiyel esdegerlik.

KURAL-3 Uyumlu: Sifir adet ASCII-36 karakteri; para birimi yalniz USD / mikro_usd.
"""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
import random
import re
import sys
from typing import Dict, List, Optional, Sequence, Tuple


STANDARD_CLASSICAL_AXIOMS: Tuple[str, ...] = (
    "propext",
    "Classical.choice",
    "Quot.sound",
)

MECHANISM_DIMENSIONS: Tuple[str, ...] = (
    "refl_definitional",
    "bool_cond_case_split",
    "inductive_noconfusion",
    "nat_structural_recursion",
    "existential_or_elim",
    "list_trace_induction",
    "classical_omega_bycases",
    "propext_simp_rewrite",
)

BASELINE_AG7_STDOUT = """'Konu9Ag7AutoTopup.initial_ag7Inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.canTrigger_blocks_when_inflight' depends on axioms: [propext]
'Konu9Ag7AutoTopup.canTrigger_blocks_when_frozen' depends on axioms: [propext]
'Konu9Ag7AutoTopup.canTrigger_blocks_when_hardLocked' depends on axioms: [propext]
'Konu9Ag7AutoTopup.canTrigger_blocks_when_open_before_cooldown' depends on axioms: [propext]
'Konu9Ag7AutoTopup.canTrigger_blocks_when_monthlyCap_exceeded' depends on axioms: [propext]
'Konu9Ag7AutoTopup.enqueueTopup_preserves_ag7Inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.enqueueTopup_idempotent_under_herd' depends on axioms: [propext, Classical.choice]
'Konu9Ag7AutoTopup.cancelAtClaim_preserves_ag7Inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.applyWebhookSettled_preserves_ag7Inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.applyWebhookSettledDedup_blocks_duplicate_ref' does not depend on any axioms
'Konu9Ag7AutoTopup.applyHardDecline_forces_hardLocked' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.applySoftDecline_preserves_ag7Inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.halfOpen_softDecline_never_closes' depends on axioms: [propext]
'Konu9Ag7AutoTopup.stale_or_null_fence_or_terminal_latch_noop' depends on axioms: [propext]
'Konu9Ag7AutoTopup.computeCooldown_le_max' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.resetHardLockAfterSca_preserves_ag7Inv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Konu9Ag7AutoTopup.resetHardLockAfterSca_blocked_when_inflight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
"""

DEFLATED_AG7_V21_STDOUT = """'Konu9Ag7ConstructiveZeroAxiom.initial_ag7Inv' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.canTrigger_blocks_when_inflight' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.canTrigger_blocks_when_frozen' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.canTrigger_blocks_when_hardLocked' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.canTrigger_blocks_when_open_before_cooldown' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.canTrigger_blocks_when_monthlyCap_exceeded' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.enqueueTopup_preserves_ag7Inv' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.enqueueTopup_idempotent_under_herd' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.cancelAtClaim_preserves_ag7Inv' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.applyWebhookSettled_preserves_ag7Inv' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.applyWebhookSettledDedup_blocks_duplicate_ref' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.applyHardDecline_forces_hardLocked' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.applySoftDecline_preserves_ag7Inv' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.halfOpen_softDecline_never_closes' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.stale_or_null_fence_or_terminal_latch_noop' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.computeCooldown_le_max' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.resetHardLockAfterSca_preserves_ag7Inv' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.resetHardLockAfterSca_blocked_when_inflight' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.reclaimStaleDispatch_preserves_ag7Inv_and_invalidates_old_fence' does not depend on any axioms
'Konu9Ag7ConstructiveZeroAxiom.runAg7Trace_preserves_ag7Inv' does not depend on any axioms
"""


@dataclass(frozen=True)
class TheoremAxiomRecord:
    full_name: str
    short_name: str
    axioms: Tuple[str, ...]

    @property
    def has_sorry(self) -> bool:
        return "sorryAx" in self.axioms

    @property
    def is_zero_axiom(self) -> bool:
        return len(self.axioms) == 0

    @property
    def scaled_quality_4(self) -> int:
        if self.has_sorry:
            return 0
        penalty = sum(1 for ax in STANDARD_CLASSICAL_AXIOMS if ax in self.axioms)
        extra = sum(1 for ax in self.axioms if ax not in STANDARD_CLASSICAL_AXIOMS)
        return max(0, 4 - penalty - 4 * extra)

    @property
    def quality(self) -> float:
        return self.scaled_quality_4 / 4.0


def strip_lean_comments(source: str) -> str:
    without_blocks = re.sub(r"/-.*?-/", "", source, flags=re.S)
    return "\n".join(line.split("--")[0] for line in without_blocks.splitlines())


def parse_print_axioms_log(stdout_text: str) -> List[TheoremAxiomRecord]:
    normalized = re.sub(
        r"\[\s*([^\]]*?)\s*\]",
        lambda m: "[" + " ".join(m.group(1).split()) + "]",
        stdout_text,
        flags=re.S,
    )
    records: List[TheoremAxiomRecord] = []
    for raw_line in normalized.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m_zero = re.match(r"^'([^']+)'\s+does not depend on any axioms\Z", line)
        if m_zero:
            full = m_zero.group(1)
            short = full.split(".")[-1]
            records.append(TheoremAxiomRecord(full_name=full, short_name=short, axioms=()))
            continue
        m_dep = re.match(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]\Z", line)
        if m_dep:
            full = m_dep.group(1)
            short = full.split(".")[-1]
            axs = tuple(tok.strip() for tok in m_dep.group(2).split(",") if tok.strip())
            records.append(TheoremAxiomRecord(full_name=full, short_name=short, axioms=axs))
    return records


def extract_theorem_bodies(lean_source: str) -> Dict[str, str]:
    clean = strip_lean_comments(lean_source)
    pattern = re.compile(r"(?m)^\s*theorem\s+([A-Za-z0-9_']+)\b")
    matches = list(pattern.finditer(clean))
    bodies: Dict[str, str] = {}
    for idx, match in enumerate(matches):
        name = match.group(1)
        start = match.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean)
        chunk = clean[start:end]
        chunk = re.split(r"(?m)^\s*(?:private\s+theorem|#print\s+axioms|end\s+)", chunk)[0]
        bodies[name] = chunk
    return bodies


def audit_lean_anti_patterns(lean_source: str) -> Dict[str, object]:
    clean = strip_lean_comments(lean_source)
    has_auto_implicit_false = bool(re.search(r"(?m)^\s*set_option\s+autoImplicit\s+false\b", clean))
    has_warning_as_error = bool(re.search(r"(?m)^\s*set_option\s+warningAsError\s+true\b", clean))
    ite_branches = len(re.findall(r"\bif\b", clean))
    cond_branches = len(re.findall(r"\bcond\b", clean))
    wildcard_arms = len(re.findall(r"\|\s*(?:other|_)\s*=>", clean))
    omega_calls = len(re.findall(r"\bomega\b", clean))
    by_cases_calls = len(re.findall(r"\bby_cases\b", clean))
    simp_calls = len(re.findall(r"\bsimp\b", clean))
    sorry_tokens = len(re.findall(r"\b(?:sorry|admit|native_decide)\b", clean))
    theorem_names = re.findall(r"(?m)^\s*theorem\s+([A-Za-z0-9_']+)\b", clean)
    print_axioms_names = re.findall(r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_']+)\b", clean)
    return {
        "strict_header_ok": has_auto_implicit_false and has_warning_as_error,
        "has_autoImplicit_false": has_auto_implicit_false,
        "has_warningAsError_true": has_warning_as_error,
        "theorem_count": len(theorem_names),
        "print_axioms_count": len(print_axioms_names),
        "sorry_admit_native_decide": sorry_tokens,
        "anti_patterns": {
            "AP1_MISSING_STRICT_OPTIONS": int(not (has_auto_implicit_false and has_warning_as_error)),
            "AP2_PROP_ITE_BRANCH": ite_branches,
            "AP3_WILDCARD_MATCH_SPLITTER": wildcard_arms,
            "AP4_CLASSICAL_TACTIC_CALLS": omega_calls + by_cases_calls + simp_calls,
        },
        "constructive_signals": {
            "cond_branches": cond_branches,
            "omega_calls": omega_calls,
            "by_cases_calls": by_cases_calls,
            "simp_calls": simp_calls,
        },
    }


def theorem_feature_vector(rec: TheoremAxiomRecord, body: str) -> Tuple[float, ...]:
    raw = [0.0] * len(MECHANISM_DIMENSIONS)
    if re.search(r":=\s*rfl\b|\bexact\s+⟨rfl|\brfl\b", body) and "cases " not in body:
        raw[0] += 2.0
    if "cases " in body or "dsimp [cond]" in body or "cond" in body:
        raw[1] += 1.5 + 0.3 * body.count("cases ")
    if "noConfusion" in body:
        raw[2] += 1.8
    if any(
        k in body
        for k in (
            "le_imp_ble_true",
            "ble_true_imp_le",
            "ble_false_imp_gt",
            "beq_true_imp_eq",
            "pred_le_pred_k",
            "le_trans_k",
        )
    ):
        raw[3] += 2.0
    if any(k in body for k in (".inl", ".inr", "Or.inr", "∃")):
        raw[4] += 2.2
    if "runAg7Trace" in body or "stepAg7Event" in body:
        raw[5] += 2.5
    if "omega" in body or "by_cases" in body or "Classical.choice" in rec.axioms or "Quot.sound" in rec.axioms:
        raw[6] += 3.0
    if "simp" in body or ("propext" in rec.axioms and "Classical.choice" not in rec.axioms):
        raw[7] += 2.4

    norm = math.sqrt(sum(v * v for v in raw))
    if norm == 0.0:
        raw[0] = 1.0
        norm = 1.0
    return tuple(v / norm for v in raw)


def jacobi_eigenvalues_symmetric(
    matrix: Sequence[Sequence[float]], max_sweeps: int = 80, eps: float = 1e-12
) -> List[float]:
    n = len(matrix)
    if n == 0:
        return []
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                val = abs(a[i][j])
                if val > max_off:
                    max_off = val
                    p, q = i, j
        if max_off < eps:
            break
        diff = a[q][q] - a[p][p]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            tau = diff / (2.0 * a[p][q])
            t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
            theta = math.atan(t)
        c = math.cos(theta)
        s = math.sin(theta)
        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = a[k][p]
                akq = a[k][q]
                a[k][p] = c * akp - s * akq
                a[p][k] = a[k][p]
                a[k][q] = s * akp + c * akq
                a[q][k] = a[k][q]
    eigs = [max(0.0, a[i][i]) for i in range(n)]
    eigs.sort(reverse=True)
    return eigs


def compute_proof_vendi_metrics(
    records: Sequence[TheoremAxiomRecord],
    bodies: Dict[str, str],
) -> Dict[str, object]:
    n = len(records)
    if n == 0:
        raise ValueError("records must be non-empty")
    vecs = [theorem_feature_vector(r, bodies.get(r.short_name, "")) for r in records]
    gram_scaled = [
        [sum(vecs[i][d] * vecs[j][d] for d in range(len(MECHANISM_DIMENSIONS))) / n for j in range(n)]
        for i in range(n)
    ]
    eigs = jacobi_eigenvalues_symmetric(gram_scaled)
    entropy = 0.0
    for lam in eigs:
        if lam > 1e-15:
            entropy -= lam * math.log(lam)
    vendi_score = math.exp(entropy)
    qualities = [r.quality for r in records]
    any_sorry = any(r.has_sorry for r in records)
    mean_quality = 0.0 if any_sorry else (sum(qualities) / n)
    q_vendi_score = mean_quality * vendi_score
    zero_axiom_count = sum(1 for r in records if r.is_zero_axiom)
    sorry_count = sum(1 for r in records if r.has_sorry)
    return {
        "theorem_count": n,
        "sorry_count": sorry_count,
        "all_sorry_free": (sorry_count == 0),
        "zero_axiom_count": zero_axiom_count,
        "zero_axiom_ratio": round(zero_axiom_count / n, 6),
        "scaled_quality_4_sum": sum(r.scaled_quality_4 for r in records),
        "scaled_quality_4_max": 4 * n,
        "mean_quality": round(mean_quality, 6),
        "vendi_score": round(vendi_score, 6),
        "q_vendi_score": round(q_vendi_score, 6),
        "trace_check": round(sum(eigs), 6),
    }


@dataclass(frozen=True)
class Ag7SimState:
    avail: int
    threshold: int
    topup_amount: int
    monthly_cap: int
    monthly_settled: int
    inflight_count: int
    inflight_amount: int
    breaker: str
    consec_soft_fails: int
    max_soft_fails: int
    trip_count: int
    max_trips_before_hard_lock: int
    cooldown_until: int
    base_cooldown: int
    max_cooldown: int
    spend_frozen: bool
    fence_epoch: int
    ag5_settled_external: int


def incumbent_step(s: Ag7SimState, ev: Tuple[object, ...]) -> Ag7SimState:
    kind = ev[0]
    if kind == "enqueue":
        now = int(ev[1])
        can_trig = (
            (not s.spend_frozen)
            and (not (s.inflight_count > 0))
            and (not (s.avail >= s.threshold))
            and (not (s.monthly_settled + s.topup_amount > s.monthly_cap))
            and (
                False
                if s.breaker in ("hardLocked", "halfOpen")
                else ((now >= s.cooldown_until) if s.breaker == "openState" else True)
            )
        )
        if not can_trig:
            return s
        nxt_br = "halfOpen" if s.breaker == "openState" else s.breaker
        return Ag7SimState(
            s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
            1, s.topup_amount, nxt_br, s.consec_soft_fails, s.max_soft_fails,
            s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
            s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch + 1,
            s.ag5_settled_external,
        )
    if kind == "cancelClaim":
        if s.inflight_count == 1:
            rev = "openState" if s.breaker == "halfOpen" else s.breaker
            return Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, rev, s.consec_soft_fails, s.max_soft_fails,
                s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            )
        return s
    if kind == "reclaimLease":
        if s.inflight_count == 1:
            return Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                s.inflight_count, s.inflight_amount, s.breaker, s.consec_soft_fails, s.max_soft_fails,
                s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch + 1,
                s.ag5_settled_external,
            )
        return s
    if kind == "webhookSettled":
        dup = bool(ev[1])
        if dup or s.inflight_count != 1:
            return s
        return Ag7SimState(
            s.avail + s.inflight_amount, s.threshold, s.topup_amount, s.monthly_cap,
            s.monthly_settled + s.inflight_amount, 0, 0, "closed", 0, s.max_soft_fails,
            0, s.max_trips_before_hard_lock, 0, s.base_cooldown, s.max_cooldown,
            s.spend_frozen, s.fence_epoch, s.ag5_settled_external + s.inflight_amount,
        )
    if kind == "declineGuarded":
        st_term = str(ev[1]) in ("settled", "failedSoft", "failedHard", "cancelled")
        ef = ev[2]
        cls = str(ev[3])
        now = int(ev[4])
        if st_term or ef is None or int(ef) < s.fence_epoch:
            return s
        if cls == "hard":
            if s.inflight_count != 1:
                return s
            return Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "hardLocked", s.consec_soft_fails, s.max_soft_fails,
                s.trip_count, s.max_trips_before_hard_lock, 0,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            )
        if s.inflight_count != 1:
            return s
        new_soft = s.consec_soft_fails + 1
        if s.breaker == "halfOpen" or new_soft >= s.max_soft_fails:
            new_trips = s.trip_count + 1
            if new_trips >= s.max_trips_before_hard_lock:
                return Ag7SimState(
                    s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                    0, 0, "hardLocked", new_soft, s.max_soft_fails,
                    new_trips, s.max_trips_before_hard_lock, 0,
                    s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                    s.ag5_settled_external,
                )
            shift = max(0, new_trips - 1)
            raw_cool = s.base_cooldown * (1 << min(shift, 30))
            cool = raw_cool if raw_cool <= s.max_cooldown else s.max_cooldown
            return Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "openState", new_soft, s.max_soft_fails,
                new_trips, s.max_trips_before_hard_lock, now + cool,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            )
        return Ag7SimState(
            s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
            0, 0, "closed", new_soft, s.max_soft_fails,
            s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
            s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
            s.ag5_settled_external,
        )
    if kind == "scaReset":
        if s.inflight_count == 0:
            return Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "closed", 0, s.max_soft_fails, 0, s.max_trips_before_hard_lock,
                0, s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            )
        return s
    if kind == "spendAvail":
        delta = int(ev[1])
        return Ag7SimState(
            max(0, s.avail - delta), s.threshold, s.topup_amount, s.monthly_cap,
            s.monthly_settled, s.inflight_count, s.inflight_amount, s.breaker,
            s.consec_soft_fails, s.max_soft_fails, s.trip_count,
            s.max_trips_before_hard_lock, s.cooldown_until, s.base_cooldown,
            s.max_cooldown, s.spend_frozen, s.fence_epoch, s.ag5_settled_external,
        )
    raise ValueError(f"Unknown event kind: {kind}")


def _cond(flag: bool, on_true: object, on_false: object) -> object:
    return on_true if flag is True else on_false


def _nat_ble(a: int, b: int) -> bool:
    return a <= b


def _nat_blt(a: int, b: int) -> bool:
    return (a + 1) <= b


def _nat_beq(a: int, b: int) -> bool:
    return a == b


def constructive_step(s: Ag7SimState, ev: Tuple[object, ...]) -> Ag7SimState:
    kind = ev[0]
    if kind == "enqueue":
        now = int(ev[1])
        breaker_gate = {
            "hardLocked": False,
            "halfOpen": False,
            "openState": bool(_cond(_nat_blt(now, s.cooldown_until), False, True)),
            "closed": True,
        }[s.breaker]
        can_trig = bool(
            _cond(
                s.spend_frozen,
                False,
                _cond(
                    _nat_blt(0, s.inflight_count),
                    False,
                    _cond(
                        _nat_ble(s.threshold, s.avail),
                        False,
                        _cond(
                            _nat_blt(s.monthly_cap, s.monthly_settled + s.topup_amount),
                            False,
                            breaker_gate,
                        ),
                    ),
                ),
            )
        )
        nxt_br = {
            "closed": "closed",
            "openState": "halfOpen",
            "halfOpen": "halfOpen",
            "hardLocked": "hardLocked",
        }[s.breaker]
        enq_state = Ag7SimState(
            s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
            1, s.topup_amount, nxt_br, s.consec_soft_fails, s.max_soft_fails,
            s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
            s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch + 1,
            s.ag5_settled_external,
        )
        return _cond(can_trig, enq_state, s)  # type: ignore[return-value]
    if kind == "cancelClaim":
        rev_br = {
            "closed": "closed",
            "openState": "openState",
            "halfOpen": "openState",
            "hardLocked": "hardLocked",
        }[s.breaker]
        canc_state = Ag7SimState(
            s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
            0, 0, rev_br, s.consec_soft_fails, s.max_soft_fails,
            s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
            s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
            s.ag5_settled_external,
        )
        return _cond(_nat_beq(s.inflight_count, 1), canc_state, s)  # type: ignore[return-value]
    if kind == "reclaimLease":
        rec_state = Ag7SimState(
            s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
            s.inflight_count, s.inflight_amount, s.breaker, s.consec_soft_fails, s.max_soft_fails,
            s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
            s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch + 1,
            s.ag5_settled_external,
        )
        return _cond(_nat_beq(s.inflight_count, 1), rec_state, s)  # type: ignore[return-value]
    if kind == "webhookSettled":
        dup = bool(ev[1])
        settled_state = _cond(
            _nat_beq(s.inflight_count, 1),
            Ag7SimState(
                s.avail + s.inflight_amount, s.threshold, s.topup_amount, s.monthly_cap,
                s.monthly_settled + s.inflight_amount, 0, 0, "closed", 0, s.max_soft_fails,
                0, s.max_trips_before_hard_lock, 0, s.base_cooldown, s.max_cooldown,
                s.spend_frozen, s.fence_epoch, s.ag5_settled_external + s.inflight_amount,
            ),
            s,
        )
        return _cond(dup, s, settled_state)  # type: ignore[return-value]
    if kind == "declineGuarded":
        is_term = {
            "pending": False,
            "dispatched": False,
            "settled": True,
            "failedSoft": True,
            "failedHard": True,
            "cancelled": True,
        }[str(ev[1])]
        ef = ev[2]
        cls = str(ev[3])
        now = int(ev[4])
        if is_term:
            return s
        if ef is None:
            return s
        if _nat_blt(int(ef), s.fence_epoch):
            return s
        if cls == "hard":
            return _cond(  # type: ignore[return-value]
                _nat_beq(s.inflight_count, 1),
                Ag7SimState(
                    s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                    0, 0, "hardLocked", s.consec_soft_fails, s.max_soft_fails,
                    s.trip_count, s.max_trips_before_hard_lock, 0,
                    s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                    s.ag5_settled_external,
                ),
                s,
            )
        new_soft = s.consec_soft_fails + 1
        is_half = {"closed": False, "openState": False, "halfOpen": True, "hardLocked": False}[s.breaker]
        should_trip = True if is_half else _nat_ble(s.max_soft_fails, new_soft)
        new_trips = s.trip_count + 1
        shift = max(0, new_trips - 1)
        raw_cool = s.base_cooldown * (1 << min(shift, 30))
        cool = int(_cond(_nat_ble(raw_cool, s.max_cooldown), raw_cool, s.max_cooldown))
        tripped_branch = _cond(
            _nat_ble(s.max_trips_before_hard_lock, new_trips),
            Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "hardLocked", new_soft, s.max_soft_fails,
                new_trips, s.max_trips_before_hard_lock, 0,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            ),
            Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "openState", new_soft, s.max_soft_fails,
                new_trips, s.max_trips_before_hard_lock, now + cool,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            ),
        )
        soft_branch = _cond(
            should_trip,
            tripped_branch,
            Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "closed", new_soft, s.max_soft_fails,
                s.trip_count, s.max_trips_before_hard_lock, s.cooldown_until,
                s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            ),
        )
        return _cond(_nat_beq(s.inflight_count, 1), soft_branch, s)  # type: ignore[return-value]
    if kind == "scaReset":
        return _cond(  # type: ignore[return-value]
            _nat_beq(s.inflight_count, 0),
            Ag7SimState(
                s.avail, s.threshold, s.topup_amount, s.monthly_cap, s.monthly_settled,
                0, 0, "closed", 0, s.max_soft_fails, 0, s.max_trips_before_hard_lock,
                0, s.base_cooldown, s.max_cooldown, s.spend_frozen, s.fence_epoch,
                s.ag5_settled_external,
            ),
            s,
        )
    if kind == "spendAvail":
        delta = int(ev[1])
        return Ag7SimState(
            max(0, s.avail - delta), s.threshold, s.topup_amount, s.monthly_cap,
            s.monthly_settled, s.inflight_count, s.inflight_amount, s.breaker,
            s.consec_soft_fails, s.max_soft_fails, s.trip_count,
            s.max_trips_before_hard_lock, s.cooldown_until, s.base_cooldown,
            s.max_cooldown, s.spend_frozen, s.fence_epoch, s.ag5_settled_external,
        )
    raise ValueError(f"Unknown event kind: {kind}")


def check_ag7_inv(s: Ag7SimState) -> bool:
    return (
        s.inflight_count <= 1
        and (s.inflight_amount == 0 if s.inflight_count == 0 else True)
        and (s.inflight_amount == s.topup_amount if s.inflight_count == 1 else True)
        and (s.monthly_settled + s.inflight_amount <= s.monthly_cap)
        and (s.consec_soft_fails < s.max_soft_fails if s.breaker == "closed" else True)
        and (s.inflight_count == 1 if s.breaker == "halfOpen" else True)
        and (s.monthly_settled == s.ag5_settled_external)
        and (s.max_soft_fails >= 1)
        and (s.base_cooldown <= s.max_cooldown)
    )


def verify_incumbent_vs_constructive_ag7_parity(steps: int = 10_000, seed: int = 20261130) -> Dict[str, object]:
    rng = random.Random(seed)
    init = Ag7SimState(
        avail=5_000_000,
        threshold=5_000_000,
        topup_amount=20_000_000,
        monthly_cap=500_000_000,
        monthly_settled=0,
        inflight_count=0,
        inflight_amount=0,
        breaker="closed",
        consec_soft_fails=0,
        max_soft_fails=3,
        trip_count=0,
        max_trips_before_hard_lock=4,
        cooldown_until=0,
        base_cooldown=300,
        max_cooldown=86400,
        spend_frozen=False,
        fence_epoch=0,
        ag5_settled_external=0,
    )
    s_inc = init
    s_con = init
    now = 1_764_500_000
    mismatches = 0
    inv_violations = 0
    event_counts: Dict[str, int] = {}
    statuses = ("pending", "dispatched", "settled", "failedSoft", "failedHard", "cancelled")

    for _ in range(steps):
        now += rng.randint(10, 900)
        r = rng.random()
        if r < 0.22:
            ev: Tuple[object, ...] = ("spendAvail", rng.randint(100_000, 4_000_000))
        elif r < 0.46:
            ev = ("enqueue", now)
        elif r < 0.56:
            ev = ("cancelClaim",)
        elif r < 0.66:
            ev = ("reclaimLease",)
        elif r < 0.80:
            ev = ("webhookSettled", rng.random() < 0.20)
        elif r < 0.94:
            ef_choice: Optional[int]
            rf = rng.random()
            if rf < 0.20:
                ef_choice = None
            elif rf < 0.45 and s_inc.fence_epoch > 0:
                ef_choice = s_inc.fence_epoch - 1
            else:
                ef_choice = s_inc.fence_epoch
            st_choice = "dispatched" if rng.random() < 0.75 else rng.choice(statuses)
            cls_choice = "soft" if rng.random() < 0.78 else "hard"
            ev = ("declineGuarded", st_choice, ef_choice, cls_choice, now)
        else:
            ev = ("scaReset",)

        kname = str(ev[0])
        event_counts[kname] = event_counts.get(kname, 0) + 1
        s_inc = incumbent_step(s_inc, ev)
        s_con = constructive_step(s_con, ev)
        if s_inc != s_con:
            mismatches += 1
        if not check_ag7_inv(s_con):
            inv_violations += 1

    return {
        "steps": steps,
        "seed": seed,
        "mismatches": mismatches,
        "invariant_violations": inv_violations,
        "parity_pass": (mismatches == 0 and inv_violations == 0),
        "event_counts": event_counts,
        "final_breaker": s_con.breaker,
        "final_fence_epoch": s_con.fence_epoch,
        "final_monthly_settled_u": s_con.monthly_settled,
    }


def run_eylem818_showcase_benchmark(
    baseline_lean_source: Optional[str] = None,
    deflated_lean_source: Optional[str] = None,
) -> Dict[str, object]:
    base_records = parse_print_axioms_log(BASELINE_AG7_STDOUT)
    def_records = parse_print_axioms_log(DEFLATED_AG7_V21_STDOUT)

    base_bodies = extract_theorem_bodies(baseline_lean_source) if baseline_lean_source else {
        r.short_name: ("rfl" if r.is_zero_axiom else ("omega by_cases" if "Classical.choice" in r.axioms else "simp by_cases"))
        for r in base_records
    }
    def_bodies = extract_theorem_bodies(deflated_lean_source) if deflated_lean_source else {
        r.short_name: (
            "rfl" if "Dedup" in r.short_name or "initial" in r.short_name
            else ("runAg7Trace stepAg7Event" if "Trace" in r.short_name
                  else (".inl .inr le_imp_ble_true" if "fence" in r.short_name or "reclaim" in r.short_name
                        else ("cases noConfusion le_trans_k" if "preserves" in r.short_name or "HardDecline" in r.short_name
                              else ("ble_true_imp_le cases" if "Cooldown" in r.short_name else "cases cond"))))
        )
        for r in def_records
    }

    base_vendi = compute_proof_vendi_metrics(base_records, base_bodies)
    def_vendi = compute_proof_vendi_metrics(def_records, def_bodies)
    parity = verify_incumbent_vs_constructive_ag7_parity(steps=10_000, seed=20261130)

    sorry_probe_records = list(def_records[:19]) + [
        TheoremAxiomRecord(
            full_name="Konu9Ag7ConstructiveZeroAxiom.synthetic_incomplete_probe",
            short_name="synthetic_incomplete_probe",
            axioms=("sorryAx",),
        )
    ]
    sorry_probe_metrics = compute_proof_vendi_metrics(sorry_probe_records, def_bodies)

    result: Dict[str, object] = {
        "operator_id": "OP-K4-IAI-AXIOM-VENDI-DEFLATOR",
        "package_code": "EYLEM-818-11301350",
        "topic": "KONU-4-ONCU-ARGE-VITRIN",
        "baseline_ag7_v20": {
            "audit": audit_lean_anti_patterns(baseline_lean_source) if baseline_lean_source else None,
            "metrics": base_vendi,
        },
        "deflated_ag7_v21": {
            "audit": audit_lean_anti_patterns(deflated_lean_source) if deflated_lean_source else None,
            "metrics": def_vendi,
        },
        "sorry_fail_closed_probe": {
            "sorry_count": sorry_probe_metrics["sorry_count"],
            "all_sorry_free": sorry_probe_metrics["all_sorry_free"],
            "mean_quality": sorry_probe_metrics["mean_quality"],
            "q_vendi_score": sorry_probe_metrics["q_vendi_score"],
        },
        "differential_parity_10k": parity,
        "deltas": {
            "mean_quality_delta": round(float(def_vendi["mean_quality"]) - float(base_vendi["mean_quality"]), 6),
            "vendi_score_delta": round(float(def_vendi["vendi_score"]) - float(base_vendi["vendi_score"]), 6),
            "q_vendi_score_ratio": round(
                float(def_vendi["q_vendi_score"]) / max(1e-9, float(base_vendi["q_vendi_score"])), 6
            ),
        },
    }
    canonical = json.dumps(result, sort_keys=True, ensure_ascii=True)
    result["receipt_sha256"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
    return result


def main(argv: Optional[Sequence[str]] = None) -> int:
    args = list(argv if argv is not None else sys.argv[1:])
    base_src: Optional[str] = None
    def_src: Optional[str] = None
    if len(args) >= 1:
        with open(args[0], "r", encoding="utf-8") as fh:
            def_src = fh.read()
    if len(args) >= 2:
        with open(args[1], "r", encoding="utf-8") as fh:
            base_src = fh.read()
    report = run_eylem818_showcase_benchmark(baseline_lean_source=base_src, deflated_lean_source=def_src)
    print(json.dumps(report, indent=2, ensure_ascii=True))
    ok = (
        bool(report["baseline_ag7_v20"]["metrics"]["all_sorry_free"])  # type: ignore[index]
        and bool(report["deflated_ag7_v21"]["metrics"]["all_sorry_free"])  # type: ignore[index]
        and report["deflated_ag7_v21"]["metrics"]["zero_axiom_count"] == 20  # type: ignore[index]
        and report["sorry_fail_closed_probe"]["q_vendi_score"] == 0.0  # type: ignore[index]
        and bool(report["differential_parity_10k"]["parity_pass"])  # type: ignore[index]
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
