#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit and property-based tests for IS-AMAHMUT-1EA291:
BayesWhittle-ResetRouter, Langfuse-Axiom Hybrid OTel Bridge, Vendi-Pareto
diversity tie-breaking, and AlpLab v15 live router adapter.
"""
from __future__ import annotations

import math
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

try:
    from tools.db_cache_whittle import DbCacheWhittleEngine, EndpointQuotaState
except ImportError:
    DbCacheWhittleEngine = None  # type: ignore[assignment]
    EndpointQuotaState = None  # type: ignore[assignment]
from tools.quota_radar.bayes_whittle_router import (
    AXIOM_LOCK80_GB,
    LANGFUSE_LOCK80_UNITS,
    OTEL_SINK_AXIOM,
    OTEL_SINK_LANGFUSE,
    OTEL_SINK_LOCAL_PG17,
    SPAN_KIND_HIGH_VOLUME_INFRA,
    SPAN_KIND_SEMANTIC_GENAI,
    AlpLabV15BayesWhittleLiveAdapter,
    LangfuseAxiomHybridOTelBridge,
    OTelHybridSpan,
    QuotaArmState,
    bayes_whittle_otel_vendi_gate_bps,
    compute_whittle_reset_score,
    polar_plan_recommendation,
    select_optimal_arm,
    vendi_diversity_score_vs1,
)


class FakeInt(int):
    pass


class TestBayesWhittleResetRouter(unittest.TestCase):
    def test_01_exact_gamma_poisson_skewness_fixes_draft_numerator_bug(self) -> None:
        # Exact third cumulant of NB(r=alpha, rate=beta): gamma_1 = (2 + beta) / sqrt(alpha*(1+beta))
        arm_99 = QuotaArmState("a", capacity=100.0, stale_remaining=80.0, reset_horizon_hr=2.0, alpha_burn=99.0, beta_burn=1.0)
        expected_99 = 3.0 / math.sqrt(198.0)
        self.assertAlmostEqual(arm_99.exact_nb_skewness(), expected_99, places=12)
        # Draft formula produced (3 + 1) / sqrt(198) = 4 / sqrt(198), inflating by +33.33%
        self.assertAlmostEqual(arm_99.legacy_draft_skewness() / arm_99.exact_nb_skewness(), 4.0 / 3.0, places=5)

        arm_2 = QuotaArmState("b", capacity=100.0, stale_remaining=80.0, reset_horizon_hr=2.0, alpha_burn=2.0, beta_burn=1.0)
        self.assertAlmostEqual(arm_2.exact_nb_skewness(), 1.5, places=12)
        self.assertAlmostEqual(arm_2.legacy_draft_skewness(), 2.0, places=6)

    def test_02_pre_dispatch_unit_feasibility_prevents_overcommit_429(self) -> None:
        # Tiny-residual arm looks safe at estimated_units=0, but fails under estimated_units=20
        near_empty = QuotaArmState(
            "tiny-arm",
            capacity=100.0,
            stale_remaining=12.0,
            reset_horizon_hr=0.2,
            alpha_burn=1.0,
            beta_burn=10.0,
            unit_multiplier_est=1.0,
        )
        ample = QuotaArmState(
            "ample-arm",
            capacity=100.0,
            stale_remaining=85.0,
            reset_horizon_hr=4.0,
            alpha_burn=2.0,
            beta_burn=2.0,
            unit_multiplier_est=1.0,
        )
        chosen = select_optimal_arm([near_empty, ample], estimated_units=20.0)
        self.assertEqual(chosen.arm_id, "ample-arm")
        self.assertAlmostEqual(ample.in_flight_reserved, 20.0, places=9)
        self.assertLess(compute_whittle_reset_score(near_empty, estimated_units=20.0), -19.5)

    def test_03_observe_sync_preserves_post_snapshot_inflight_leases(self) -> None:
        arm = QuotaArmState(
            "gemini-flash",
            capacity=1000.0,
            stale_remaining=900.0,
            reset_horizon_hr=3.0,
            in_flight_reserved=45.0,
        )
        # Only 30 units had settled when snapshot=860 arrived; 15 post-snapshot units remain in flight!
        sync_res = arm.observe_sync(new_remaining=860.0, expected_local_spend=30.0, windows=1.0)
        self.assertAlmostEqual(sync_res["actual_drop"], 40.0, places=9)
        self.assertAlmostEqual(sync_res["external_burn"], 10.0, places=9)
        self.assertAlmostEqual(arm.in_flight_reserved, 15.0, places=9)
        self.assertAlmostEqual(arm.alpha_burn, 12.0, places=9)
        self.assertAlmostEqual(arm.beta_burn, 2.0, places=9)

    def test_04_langfuse_axiom_hybrid_otel_lock80_zero_overage(self) -> None:
        bridge = LangfuseAxiomHybridOTelBridge(
            langfuse_used_units=LANGFUSE_LOCK80_UNITS - 1,
            axiom_used_gb=AXIOM_LOCK80_GB - (1024.0 / (1024.0 ** 3)),
        )
        tid, sid = bridge.make_deterministic_ids("seed-1")
        self.assertEqual(len(tid), 32)
        self.assertEqual(len(sid), 16)

        # 1st semantic span fits inside Langfuse Lock-80 (39,999 + 1 <= 40,000)
        r1 = bridge.export_span(OTelHybridSpan(tid, sid, "llm.call.1", SPAN_KIND_SEMANTIC_GENAI, observation_units=1, payload_bytes=512))
        self.assertEqual(r1["sink"], OTEL_SINK_LANGFUSE)
        self.assertEqual(bridge.langfuse_used_units, LANGFUSE_LOCK80_UNITS)

        # 2nd semantic span overflows Langfuse Lock-80 -> shunts cleanly to Axiom (512 B <= 1024 B headroom)
        r2 = bridge.export_span(OTelHybridSpan(tid, sid, "llm.call.2", SPAN_KIND_SEMANTIC_GENAI, observation_units=1, payload_bytes=512))
        self.assertEqual(r2["sink"], OTEL_SINK_AXIOM)

        # High-volume infra span never touches Langfuse; once Axiom hits 400 GB, spools locally to PG17
        r3 = bridge.export_span(OTelHybridSpan(tid, sid, "http.retry", SPAN_KIND_HIGH_VOLUME_INFRA, observation_units=5, payload_bytes=2048))
        self.assertEqual(r3["sink"], OTEL_SINK_LOCAL_PG17)
        self.assertEqual(len(bridge.local_pg17_spool), 1)
        self.assertEqual(r3["zero_cash_overage_usd"], 0.0)

    def test_05_vendi_pareto_arm_diversity_and_live_v15_adapter(self) -> None:
        db_eng = None
        if DbCacheWhittleEngine is not None and EndpointQuotaState is not None:
            db_eng = DbCacheWhittleEngine(sqlite_path=":memory:")
            for eid, fam in (("arm-groq", "GROQ"), ("arm-gemini", "GEMINI"), ("arm-deepseek", "DEEPSEEK"), ("arm-openrouter", "OPENROUTER")):
                db_eng.register_endpoint(EndpointQuotaState(endpoint_id=eid, provider_family=fam, rpd_limit=1000, rpd_remaining=950, concurrency_limit=8))

        arms = [
            QuotaArmState("arm-groq", 100.0, 90.0, 2.0, provider_family="GROQ", feature_vec=(1.0, 0.0, 0.0, 0.0)),
            QuotaArmState("arm-gemini", 100.0, 90.0, 2.0, provider_family="GEMINI", feature_vec=(0.0, 1.0, 0.0, 0.0)),
            QuotaArmState("arm-deepseek", 100.0, 90.0, 2.0, provider_family="DEEPSEEK", feature_vec=(0.0, 0.0, 1.0, 0.0)),
            QuotaArmState("arm-openrouter", 100.0, 90.0, 2.0, provider_family="OPENROUTER", feature_vec=(0.0, 0.0, 0.0, 1.0)),
        ]
        adapter = AlpLabV15BayesWhittleLiveAdapter(arms=arms, db_cache_engine=db_eng)
        routing_table = {"arge_sentez": {"zincir": ["arm-groq", "arm-gemini", "arm-deepseek", "arm-openrouter"]}}

        picked = []
        last_out = {}
        for _ in range(8):
            last_out = adapter.route_task("arge_sentez", routing_table, estimated_units=1.0)
            picked.append(last_out["selected_arm_id"])

        self.assertEqual(len(set(picked)), 4)
        self.assertGreaterEqual(last_out["vendi_vs1"], 3.95)
        self.assertGreaterEqual(last_out["gate_bps"], 26600)

    def test_06_pure_ast_5ring_supermodular_gate_and_hostile_probes(self) -> None:
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps.__code__.co_names, ())
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(60, 60, 60, 60, 60), 4600)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(80, 80, 80, 80, 80), 26600)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(100, 100, 100, 100, 100), 58600)
        # Hostile type & boundary probes
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(True, 80, 80, 80, 80), -32000)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(80, False, 80, 80, 80), -32000)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(80.0, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps("80", 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(FakeInt(80), 80, 80, 80, 80), -34000)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(59, 80, 80, 80, 80), -28000)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(101, 80, 80, 80, 80), -30000)
        self.assertEqual(bayes_whittle_otel_vendi_gate_bps(-1, 80, 80, 80, 80), -30000)

        # 2,000-point randomized supermodularity (cyclic mixed Hessian == +2 bps) & monotonicity PBT
        rng = random.Random(20261201)
        for _ in range(2000):
            pt = [rng.randint(60, 99) for _ in range(5)]
            base = bayes_whittle_otel_vendi_gate_bps(*pt)
            for idx in range(5):
                nxt = (idx + 1) % 5
                p_i = list(pt)
                p_i[idx] += 1
                p_j = list(pt)
                p_j[nxt] += 1
                p_ij = list(pt)
                p_ij[idx] += 1
                p_ij[nxt] += 1
                fi = bayes_whittle_otel_vendi_gate_bps(*p_i)
                fj = bayes_whittle_otel_vendi_gate_bps(*p_j)
                fij = bayes_whittle_otel_vendi_gate_bps(*p_ij)
                self.assertGreater(fi, base)
                self.assertEqual(fij - fi - fj + base, 2)

    def test_07_crn_200_seed_simulation_beats_buggy_draft_on_429_and_polar_crossover(self) -> None:
        # Compare fixed pre-dispatch router vs draft router (which ignores estimated_units in score & zeroes inflight)
        rng = random.Random(10150)
        draft_429 = 0
        fixed_429 = 0
        for _ in range(200):
            rem_small = rng.uniform(28.0, 36.0)
            rem_big = rng.uniform(55.0, 72.0)
            # Draft picks short-horizon small arm even when request needs 18 units!
            a_draft_1 = QuotaArmState("s", 100.0, rem_small, reset_horizon_hr=0.1, alpha_burn=0.5, beta_burn=5.0)
            a_draft_2 = QuotaArmState("b", 100.0, rem_big, reset_horizon_hr=8.0, alpha_burn=2.0, beta_burn=2.0)
            draft_pick = max([a_draft_1, a_draft_2], key=lambda a: compute_whittle_reset_score(a, estimated_units=0.0))
            ext = rng.gammavariate(1.0, 0.5)
            if draft_pick.stale_remaining - 40.0 - ext < 0.0:
                draft_429 += 1

            a_fix_1 = QuotaArmState("s", 100.0, rem_small, reset_horizon_hr=0.1, alpha_burn=0.5, beta_burn=5.0)
            a_fix_2 = QuotaArmState("b", 100.0, rem_big, reset_horizon_hr=8.0, alpha_burn=2.0, beta_burn=2.0)
            fix_pick = select_optimal_arm([a_fix_1, a_fix_2], estimated_units=40.0)
            if (fix_pick.stale_remaining - 40.0 - ext) < 0.0:
                fixed_429 += 1

        self.assertGreater(draft_429, 120)
        self.assertEqual(fixed_429, 0)

        rec = polar_plan_recommendation(monthly_tx_count=60, avg_ticket_tax_incl_usd=25.0)
        self.assertEqual(rec["exact_crossover_tx_count"], 50)
        self.assertEqual(rec["recommended_plan"], "Pro")

    def test_08_zero_chr36_across_module_sql_and_test(self) -> None:
        for rel in (
            "tools/quota_radar/bayes_whittle_router.py",
            "sql/k5_quota_opportunity_radar.sql",
            "tests/test_bayes_whittle_router.py",
        ):
            content = (ROOT / rel).read_text(encoding="utf-8")
            self.assertNotIn(chr(36), content, f"Forbidden chr(36) in {rel}")


if __name__ == "__main__":
    unittest.main()
