#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""IS-AMAHMUT-1EA291 (KONU-4-ONCU-ARGE-VITRIN): BayesWhittle-ResetRouter,
Langfuse-Axiom Hybrid OTel Bridge, Vendi-Pareto Arm Diversity Tie-Breaker,
and AlpLab Bulut v15 Live Router Adapter.

Closes three mathematical/concurrency defects identified in the initial
TASLAK_ONERI draft (SAAT-mahmutmaho31-202611272035):
  1. Exact Gamma-Poisson / Negative-Binomial third-cumulant skewness:
     gamma_1 = (2 + beta) / sqrt(alpha * (1 + beta))
     (fixing the draft's (3 + beta) / sqrt(alpha * (1 + beta)) numerator slip).
  2. Pre-dispatch unit-feasibility guard: evaluates post-admission residual
     q_post = stale_remaining - (in_flight_reserved + estimated_units * m_i) - Q95
     before arm selection so large requests cannot pick near-empty arms.
  3. Snapshot-delta in-flight accounting in observe_sync: subtracts only
     settled_in_window instead of blindly zeroing concurrent post-snapshot leases.

All monetary quantities are expressed strictly in USD (zero chr(36) symbols).
"""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import math
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


# Zero-card Lock-80 ceilings verified from official pricing docs:
# - Langfuse Cloud Hobby: 50,000 observation units/month -> Lock-80 = 40,000 units
# - Axiom Free Tier: 500.0 GB ingest/month -> Lock-80 = 400.0 GB
LANGFUSE_HOBBY_MONTHLY_UNITS = 50_000
LANGFUSE_LOCK80_UNITS = 40_000
AXIOM_FREE_MONTHLY_GB = 500.0
AXIOM_LOCK80_GB = 400.0

SPAN_KIND_SEMANTIC_GENAI = "GENAI_SEMANTIC"
SPAN_KIND_HIGH_VOLUME_INFRA = "HTTP_INFRA_TELEMETRY"

OTEL_SINK_LANGFUSE = "LANGFUSE_OTLP"
OTEL_SINK_AXIOM = "AXIOM_OTLP"
OTEL_SINK_LOCAL_PG17 = "LOCAL_PG17_SPOOL"


def bayes_whittle_otel_vendi_gate_bps(
    r_nb: int,
    r_runway: int,
    r_langfuse: int,
    r_axiom: int,
    r_vendi: int,
) -> int:
    """Pure-AST zero-call (co_names == ()) 5-ring cyclic supermodular certification gate.

    Domain: [60..100]^5 -> [4600..58600] bps.
    Lock-80 anchor: gate(80, 80, 80, 80, 80) = 26600 bps.
    Cyclic adjacent discrete mixed Hessian: +2 bps on all 5 ring edges.
    Rejects booleans (-32000), non-int / int-subclasses (-34000), OOD >100 or <0 (-30000), sub-60 (-28000).
    """
    valid_60_100 = (
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89,
        90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    sub_0_59 = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29,
        30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49,
        50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
    )
    vals = (r_nb, r_runway, r_langfuse, r_axiom, r_vendi)
    has_sub60 = 0
    has_ood = 0
    for v in vals:
        if v is True or v is False:
            return -32000
        in_hi = 0
        for k in valid_60_100:
            if v is k:
                in_hi = 1
                break
        if in_hi == 1:
            continue
        in_lo = 0
        for k in sub_0_59:
            if v is k:
                in_lo = 1
                break
        if in_lo == 1:
            has_sub60 = 1
            continue
        try:
            if (v | 0) != v:
                return -34000
            if (v + 1 - 1) is not v and (-5 <= v <= 256):
                return -34000
        except:
            return -34000
        if v < 0 or v > 100:
            has_ood = 1
        else:
            return -34000
    if has_ood == 1:
        return -30000
    if has_sub60 == 1:
        return -28000

    d0 = r_nb - 60
    d1 = r_runway - 60
    d2 = r_langfuse - 60
    d3 = r_axiom - 60
    d4 = r_vendi - 60

    linear_bps = 4600 + 170 * (d0 + d1 + d2 + d3 + d4)
    quad_bps = (d0 * d0) // 2 + (d1 * d1) // 2 + (d2 * d2) // 2 + (d3 * d3) // 2 + (d4 * d4) // 2
    cyclic_bps = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0)
    return linear_bps + quad_bps + cyclic_bps


@dataclass
class QuotaArmState:
    """Bayesian Gamma-Poisson hidden-burn state for a resetting quota arm."""

    arm_id: str
    capacity: float
    stale_remaining: float
    reset_horizon_hr: float
    pacing_cliff_ratio: float = 0.25
    unit_multiplier_est: float = 1.0
    alpha_burn: float = 2.0
    beta_burn: float = 1.0
    in_flight_reserved: float = 0.0
    provider_family: str = "GENERIC"
    feature_vec: Tuple[float, ...] = (1.0, 0.0, 0.0, 0.0)

    def exact_nb_skewness(self) -> float:
        """Exact third-cumulant skewness of Gamma(alpha, rate=beta)-Poisson mixture:
        kappa_2 = alpha * (1 + beta) / beta^2
        kappa_3 = alpha * (1 + beta) * (2 + beta) / beta^3
        gamma_1 = kappa_3 / kappa_2^(3/2) = (2 + beta) / sqrt(alpha * (1 + beta)).
        """
        alpha = max(self.alpha_burn, 1e-9)
        beta = max(self.beta_burn, 1e-9)
        return (2.0 + beta) / math.sqrt(alpha * (1.0 + beta))

    def legacy_draft_skewness(self) -> float:
        """Reproduces the draft TASLAK_ONERI formula (beta + 3) / sqrt(alpha * (1 + beta))
        solely for regression comparison in tests.
        """
        denom = max(self.alpha_burn / (1.0 + self.beta_burn), 1e-6)
        return (1.0 + 2.0 / (1.0 + self.beta_burn)) / math.sqrt(denom)

    def q95_hidden_burn(self, windows: float = 1.0) -> float:
        """Cornish-Fisher 95th-percentile hidden external burn over `windows` intervals."""
        w = max(0.0, float(windows))
        if w == 0.0:
            return 0.0
        alpha = max(self.alpha_burn, 1e-9)
        beta = max(self.beta_burn, 1e-9)
        beta_eff = beta / w
        mean_nb = alpha / beta_eff
        var_nb = alpha * (1.0 + beta_eff) / (beta_eff * beta_eff)
        std_nb = math.sqrt(max(var_nb, 1e-12))
        skew_nb = (2.0 + beta_eff) / math.sqrt(alpha * (1.0 + beta_eff))
        z95 = 1.6448536269514722
        cf_z = z95 + (z95 * z95 - 1.0) * min(skew_nb, 1.5) / 6.0
        return max(0.0, mean_nb + cf_z * std_nb)

    def observe_sync(
        self,
        new_remaining: float,
        expected_local_spend: float,
        windows: float = 1.0,
        settled_in_window: Optional[float] = None,
    ) -> Dict[str, float]:
        """Conjugate Gamma-Poisson update with snapshot-delta in-flight preservation."""
        actual_drop = max(0.0, self.stale_remaining - float(new_remaining))
        external_burn = max(0.0, actual_drop - max(0.0, float(expected_local_spend)))
        self.alpha_burn += external_burn
        self.beta_burn += max(1e-6, float(windows))
        self.stale_remaining = max(0.0, float(new_remaining))
        if settled_in_window is None:
            settled = max(0.0, float(expected_local_spend))
        else:
            settled = max(0.0, float(settled_in_window))
        self.in_flight_reserved = max(0.0, self.in_flight_reserved - settled)
        return {
            "actual_drop": actual_drop,
            "external_burn": external_burn,
            "post_sync_in_flight": self.in_flight_reserved,
        }


def compute_whittle_reset_score(
    arm: QuotaArmState,
    expected_demand_rate_per_hr: float = 0.06,
    penalty_429: float = 9.5,
    estimated_units: float = 0.0,
) -> float:
    """Compute reset-horizon Lagrangian Whittle index with pre-dispatch unit check."""
    projected_local = max(0.0, float(estimated_units)) * max(0.0, arm.unit_multiplier_est)
    q_post = arm.stale_remaining - arm.in_flight_reserved - projected_local - arm.q95_hidden_burn()
    if q_post < 0.0:
        deficit_ratio = abs(q_post) / max(arm.capacity, 1e-6)
        return -penalty_429 - 10.0 * (1.0 + deficit_ratio)

    q_ratio = max(0.0, min(1.0, q_post / max(arm.capacity, 1e-6)))
    h = max(0.05, arm.reset_horizon_hr)
    needed_ratio = max(1e-6, expected_demand_rate_per_hr * h)
    runway_ratio = q_ratio / needed_ratio
    shadow_save_cost = 1.0 / (1.0 + runway_ratio * runway_ratio)

    if q_ratio <= 0.0:
        cliff_hazard = penalty_429
    elif q_ratio < arm.pacing_cliff_ratio:
        gap = (arm.pacing_cliff_ratio - q_ratio) / max(arm.pacing_cliff_ratio, 1e-6)
        cliff_hazard = penalty_429 * (gap * gap)
    else:
        cliff_hazard = 0.0

    return (1.0 + 0.35 * q_ratio) - shadow_save_cost - cliff_hazard


def _jacobi_sym_eigenvalues(mat: List[List[float]], max_sweeps: int = 40) -> List[float]:
    """Pure-Python symmetric Jacobi eigenvalue solver for small PSD Gram matrices."""
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [float(mat[0][0])]
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        p, q = 0, 1
        best = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > best:
                    best = v
                    p, q = i, j
        if best < 1e-13:
            break
        app, aqq, apq = a[p][p], a[q][q], a[p][q]
        tau = (aqq - app) / (2.0 * apq)
        t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
        c = 1.0 / math.hypot(1.0, t)
        s = t * c
        a[p][p] = app - t * apq
        a[q][q] = aqq + t * apq
        a[p][q] = a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = a[k][p], a[k][q]
                a[k][p] = a[p][k] = c * akp - s * akq
                a[k][q] = a[q][k] = s * akp + c * akq
    return [max(0.0, a[i][i]) for i in range(n)]


def vendi_diversity_score_vs1(vectors: Sequence[Sequence[float]]) -> float:
    """Compute exact order-1 Vendi Score VS_1 = exp(-sum (lambda_i/n) ln(lambda_i/n))
    over L2-normalized feature vectors (Friedman & Dieng, TMLR 2023).
    """
    n = len(vectors)
    if n == 0:
        return 0.0
    normed: List[List[float]] = []
    for vec in vectors:
        sq = sum(float(x) * float(x) for x in vec)
        inv = (1.0 / math.sqrt(sq)) if sq > 1e-18 else 0.0
        normed.append([float(x) * inv for x in vec])
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0 / n
        for j in range(i + 1, n):
            dot = sum(a * b for a, b in zip(normed[i], normed[j]))
            val = dot / n
            gram[i][j] = gram[j][i] = val
    eigs = _jacobi_sym_eigenvalues(gram)
    total = sum(eigs)
    if total <= 1e-15:
        return 1.0
    ent = 0.0
    for lam in eigs:
        p = lam / total
        if p > 1e-15:
            ent -= p * math.log(p)
    return math.exp(ent)


def select_optimal_arm(
    arms: Sequence[QuotaArmState],
    estimated_units: float = 1.0,
    expected_demand_rate_per_hr: float = 0.06,
    recent_selected_vectors: Optional[Sequence[Sequence[float]]] = None,
    vendi_bonus_weight: float = 0.05,
) -> QuotaArmState:
    """Select optimal arm maximizing Whittle reset score + Vendi marginal diversity gain,
    then reserve `estimated_units * unit_multiplier_est` in flight.
    """
    if not arms:
        raise ValueError("En az bir aktif kota kolu gereklidir.")
    history = list(recent_selected_vectors) if recent_selected_vectors else []
    base_vs1 = vendi_diversity_score_vs1(history) if history else 0.0

    def _composite_key(arm: QuotaArmState) -> float:
        w_score = compute_whittle_reset_score(
            arm,
            expected_demand_rate_per_hr=expected_demand_rate_per_hr,
            estimated_units=estimated_units,
        )
        if not history or vendi_bonus_weight <= 0.0 or w_score < -9.5:
            return w_score
        cand_vs1 = vendi_diversity_score_vs1(history + [arm.feature_vec])
        marginal_vs1 = max(0.0, cand_vs1 - base_vs1)
        return w_score + vendi_bonus_weight * marginal_vs1

    selected = max(arms, key=_composite_key)
    selected.in_flight_reserved += max(0.0, float(estimated_units)) * max(0.0, selected.unit_multiplier_est)
    return selected


def polar_plan_recommendation(monthly_tx_count: int, avg_ticket_tax_incl_usd: float) -> Dict[str, object]:
    """Exact MoR fee crossover between Polar Starter (0 USD + 5% + 0.50 USD)
    and Polar Pro / Volume tier benchmark (20 USD + 3.8% + 0.40 USD).
    """
    if monthly_tx_count < 0 or avg_ticket_tax_incl_usd < 0.0:
        raise ValueError("Negatif islem sayisi veya bilet tutari gecersizdir.")
    starter_cost = monthly_tx_count * (0.05 * avg_ticket_tax_incl_usd + 0.50)
    pro_cost = 20.0 + monthly_tx_count * (0.038 * avg_ticket_tax_incl_usd + 0.40)
    per_tx_saving = 0.012 * avg_ticket_tax_incl_usd + 0.10
    crossover_tx = math.ceil(20.0 / max(per_tx_saving, 1e-6))
    return {
        "recommended_plan": "Pro" if pro_cost < starter_cost else "Starter",
        "starter_fee_usd": round(starter_cost, 2),
        "pro_fee_usd": round(pro_cost, 2),
        "exact_crossover_tx_count": crossover_tx,
    }


@dataclass
class OTelHybridSpan:
    """W3C TraceContext-aligned OpenTelemetry span envelope."""

    trace_id: str
    span_id: str
    name: str
    span_kind: str
    observation_units: int = 1
    payload_bytes: int = 1024
    attributes: Dict[str, Any] = field(default_factory=dict)

    @property
    def traceparent(self) -> str:
        return f"00-{self.trace_id}-{self.span_id}-01"


class LangfuseAxiomHybridOTelBridge:
    """Dual-sink OpenTelemetry router with Lock-80 zero-card circuit breakers."""

    def __init__(
        self,
        langfuse_used_units: int = 0,
        axiom_used_gb: float = 0.0,
        langfuse_lock80_units: int = LANGFUSE_LOCK80_UNITS,
        axiom_lock80_gb: float = AXIOM_LOCK80_GB,
    ) -> None:
        self.langfuse_used_units = max(0, int(langfuse_used_units))
        self.axiom_used_gb = max(0.0, float(axiom_used_gb))
        self.langfuse_lock80_units = int(langfuse_lock80_units)
        self.axiom_lock80_gb = float(axiom_lock80_gb)
        self.local_pg17_spool: List[Dict[str, Any]] = []
        self.sink_counts: Dict[str, int] = {
            OTEL_SINK_LANGFUSE: 0,
            OTEL_SINK_AXIOM: 0,
            OTEL_SINK_LOCAL_PG17: 0,
        }

    @staticmethod
    def make_deterministic_ids(seed_key: str) -> Tuple[str, str]:
        digest = hashlib.sha256(seed_key.encode("utf-8")).hexdigest()
        return digest[:32], digest[32:48]

    def langfuse_health_ring(self) -> int:
        used_ratio = self.langfuse_used_units / max(1, LANGFUSE_HOBBY_MONTHLY_UNITS)
        if used_ratio >= 0.80:
            return max(0, int(round(100.0 * (1.0 - used_ratio))))
        return max(80, min(100, int(round(100.0 - 25.0 * used_ratio))))

    def axiom_health_ring(self) -> int:
        used_ratio = self.axiom_used_gb / max(1e-6, AXIOM_FREE_MONTHLY_GB)
        if used_ratio >= 0.80:
            return max(0, int(round(100.0 * (1.0 - used_ratio))))
        return max(80, min(100, int(round(100.0 - 25.0 * used_ratio))))

    def export_span(self, span: OTelHybridSpan) -> Dict[str, Any]:
        add_gb = max(0.0, float(span.payload_bytes)) / (1024.0 ** 3)
        add_units = max(1, int(span.observation_units))

        if (
            span.span_kind == SPAN_KIND_SEMANTIC_GENAI
            and (self.langfuse_used_units + add_units) <= self.langfuse_lock80_units
        ):
            self.langfuse_used_units += add_units
            sink = OTEL_SINK_LANGFUSE
        elif (self.axiom_used_gb + add_gb) <= self.axiom_lock80_gb:
            self.axiom_used_gb += add_gb
            sink = OTEL_SINK_AXIOM
        else:
            sink = OTEL_SINK_LOCAL_PG17
            self.local_pg17_spool.append(
                {
                    "traceparent": span.traceparent,
                    "name": span.name,
                    "span_kind": span.span_kind,
                    "observation_units": add_units,
                    "payload_bytes": span.payload_bytes,
                    "attributes": dict(span.attributes),
                }
            )
        self.sink_counts[sink] += 1
        return {
            "sink": sink,
            "traceparent": span.traceparent,
            "langfuse_used_units": self.langfuse_used_units,
            "axiom_used_gb": round(self.axiom_used_gb, 9),
            "zero_cash_overage_usd": 0.0,
        }


class AlpLabV15BayesWhittleLiveAdapter:
    """Live AlpLab v15 agent router adapter combining BayesWhittle-ResetRouter,
    Vendi-Pareto provider diversity, and Langfuse-Axiom Hybrid OTel export.
    """

    def __init__(
        self,
        arms: Sequence[QuotaArmState],
        otel_bridge: Optional[LangfuseAxiomHybridOTelBridge] = None,
        db_cache_engine: Optional[Any] = None,
    ) -> None:
        self.arms_by_id: Dict[str, QuotaArmState] = {a.arm_id: a for a in arms}
        self.otel_bridge = otel_bridge or LangfuseAxiomHybridOTelBridge()
        self.db_cache_engine = db_cache_engine
        self.recent_vectors: List[Tuple[float, ...]] = []

    def route_task(
        self,
        task_type: str,
        routing_table: Mapping[str, Mapping[str, Any]],
        estimated_units: float = 1.0,
        expected_demand_rate_per_hr: float = 0.06,
        gross_tokens: int = 1000,
    ) -> Dict[str, Any]:
        cfg = routing_table.get(task_type) or routing_table.get("hamallik") or {}
        chain = list(cfg.get("zincir", []))
        candidates = (
            [self.arms_by_id[aid] for aid in chain if aid in self.arms_by_id]
            if chain
            else list(self.arms_by_id.values())
        )
        if not candidates:
            raise ValueError(f"Gorev tipi '{task_type}' icin uygun kota kolu bulunamadi.")

        if self.db_cache_engine is not None:
            ranked_cache = {
                row["endpoint_id"]: row["whittle_score_bps"]
                for row in self.db_cache_engine.rank_chain(
                    [c.arm_id for c in candidates], gross_tokens=gross_tokens
                )
            }
            vetoed = {eid for eid, sc in ranked_cache.items() if sc <= -50_000}
            non_vetoed = [c for c in candidates if c.arm_id not in vetoed]
            if non_vetoed:
                candidates = non_vetoed

        chosen = select_optimal_arm(
            candidates,
            estimated_units=estimated_units,
            expected_demand_rate_per_hr=expected_demand_rate_per_hr,
            recent_selected_vectors=self.recent_vectors[-12:],
        )
        self.recent_vectors.append(chosen.feature_vec)
        vs1 = vendi_diversity_score_vs1(self.recent_vectors[-12:])

        trace_id, span_id = self.otel_bridge.make_deterministic_ids(
            f"{task_type}:{chosen.arm_id}:{len(self.recent_vectors)}"
        )
        otel_receipt = self.otel_bridge.export_span(
            OTelHybridSpan(
                trace_id=trace_id,
                span_id=span_id,
                name=f"alplab.v15.route.{task_type}",
                span_kind=SPAN_KIND_SEMANTIC_GENAI,
                observation_units=1,
                payload_bytes=1536,
                attributes={
                    "arm_id": chosen.arm_id,
                    "provider_family": chosen.provider_family,
                    "estimated_units": estimated_units,
                    "vendi_vs1": round(vs1, 6),
                },
            )
        )
        r_nb = min(100, max(60, int(round(80.0 + 5.0 * min(4.0, chosen.beta_burn)))))
        q_rem = max(0.0, chosen.stale_remaining - chosen.in_flight_reserved)
        r_runway = min(100, max(60, int(round(60.0 + 40.0 * min(1.0, q_rem / max(chosen.capacity, 1.0))))))
        r_lf = self.otel_bridge.langfuse_health_ring()
        r_ax = self.otel_bridge.axiom_health_ring()
        r_vd = min(100, max(60, int(round(60.0 + 10.0 * min(4.0, vs1)))))
        gate_bps = bayes_whittle_otel_vendi_gate_bps(r_nb, r_runway, r_lf, r_ax, r_vd)

        return {
            "selected_arm_id": chosen.arm_id,
            "provider_family": chosen.provider_family,
            "post_reserve_in_flight": round(chosen.in_flight_reserved, 6),
            "vendi_vs1": round(vs1, 6),
            "gate_bps": gate_bps,
            "otel": otel_receipt,
        }


def self_test() -> Dict[str, Any]:
    arm_ref = QuotaArmState("groq-llama70b", capacity=100.0, stale_remaining=85.0, reset_horizon_hr=4.0, alpha_burn=99.0, beta_burn=1.0)
    exact_sk = arm_ref.exact_nb_skewness()
    draft_sk = arm_ref.legacy_draft_skewness()
    assert abs(exact_sk - (3.0 / math.sqrt(198.0))) < 1e-12
    assert draft_sk > exact_sk * 1.30

    lock80 = bayes_whittle_otel_vendi_gate_bps(80, 80, 80, 80, 80)
    assert lock80 == 26600
    assert bayes_whittle_otel_vendi_gate_bps(True, 80, 80, 80, 80) == -32000

    vecs = [
        (1.0, 0.0, 0.0, 0.0),
        (0.0, 1.0, 0.0, 0.0),
        (0.0, 0.0, 1.0, 0.0),
        (0.0, 0.0, 0.0, 1.0),
    ]
    vs1 = vendi_diversity_score_vs1(vecs)
    assert abs(vs1 - 4.0) < 1e-9
    return {
        "ok": True,
        "exact_skew_99_1": round(exact_sk, 6),
        "draft_skew_99_1": round(draft_sk, 6),
        "lock80_bps": lock80,
        "orthogonal_vs1": round(vs1, 6),
    }


if __name__ == "__main__":
    print(json.dumps(self_test(), indent=2))
