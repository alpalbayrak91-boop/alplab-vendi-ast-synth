# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and finite-lattice property tests for hierarchical_quota_lattice."""
from __future__ import annotations

import pathlib
import sys
import unittest
from datetime import datetime, timedelta, timezone

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from alplab_vendi_ast_synth.hierarchical_quota_lattice import (  # noqa: E402
    classify_cooldown_scope,
    effective_cap,
    effective_cooldown,
    effective_cooldown_seconds,
    map_http_status_to_settlement,
    monotonic_cooldown,
    reconcile_policy_rows,
)


class HierarchicalQuotaLatticeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.t0 = datetime(2026, 12, 5, 16, 0, 0, tzinfo=timezone.utc)

    def test_ce1_wildcard_cooldown_dominates_null_and_expired_model_rows(self) -> None:
        star_active = self.t0 + timedelta(hours=24)
        model_expired = self.t0 - timedelta(minutes=5)
        self.assertEqual(effective_cooldown(star_active, None), star_active)
        self.assertEqual(effective_cooldown(star_active.isoformat(), model_expired.isoformat()), star_active)
        self.assertIsNone(effective_cooldown(None, None))

    def test_per_model_429_isolation_when_wildcard_is_none(self) -> None:
        m1_cd = self.t0 + timedelta(minutes=10)
        self.assertEqual(effective_cooldown(None, m1_cd), m1_cd)
        self.assertIsNone(effective_cooldown(None, None))
        self.assertEqual(classify_cooldown_scope("quota"), ("upstream_quota", "model"))
        self.assertEqual(map_http_status_to_settlement(429), ("failed", "quota"))

    def test_ce2_http_402_credit_exhaustion_routes_to_wildcard_scope(self) -> None:
        self.assertEqual(map_http_status_to_settlement(402), ("failed", "provider_http_402"))
        for kind in ("provider_http_402", "CREDITS_EXHAUSTED", "PAYMENT_REQUIRED", "BILLING_EXHAUSTED"):
            self.assertEqual(classify_cooldown_scope(kind), ("upstream_quota", "*"))
        self.assertEqual(classify_cooldown_scope("INFRA_PORT_CLOSED:9222"), ("local_infra", None))

    def test_ce3_and_monotonic_cooldown_never_shortens_quarantine(self) -> None:
        long_q = self.t0 + timedelta(hours=24)
        short_q = self.t0 + timedelta(seconds=60)
        self.assertEqual(monotonic_cooldown(long_q, short_q), long_q)
        self.assertEqual(monotonic_cooldown(short_q, long_q), long_q)

    def test_ce4_reconcile_policy_rows_enforces_db_cap_meet_and_zero_quarantine(self) -> None:
        mem = {
            "daily_calls": 6,
            "daily_input_tokens": 12000,
            "max_concurrency": 2,
            "cooldown_seconds": 60,
            "paid_fallback": False,
            "model_daily_input_tokens": {"gemma-4-31B-it": 12000, "GLM-5.3": 12000},
        }
        rows = {
            "*": {
                "daily_calls": 6,
                "daily_input_tokens": 12000,
                "max_concurrency": 2,
                "cooldown_seconds": 86400,
                "cooldown_until": (self.t0 + timedelta(hours=12)).isoformat(),
                "paid_fallback": False,
            },
            "GLM-5.3": {
                "daily_calls": 0,
                "daily_input_tokens": 0,
                "max_concurrency": 1,
                "cooldown_seconds": 86400,
                "cooldown_until": None,
                "paid_fallback": False,
            },
        }
        lim = reconcile_policy_rows(mem, "GLM-5.3", rows)
        self.assertFalse(lim.paid_fallback_forbidden)
        self.assertEqual(lim.model_daily_calls, 0)
        self.assertEqual(lim.model_daily_tokens, 0)
        self.assertEqual(lim.model_max_concurrency, 1)
        self.assertEqual(lim.account_cooldown_seconds, 86400)
        self.assertEqual(lim.cooldown_until, self.t0 + timedelta(hours=12))

        poisoned = reconcile_policy_rows(mem, "GLM-5.3", {"*": {**rows["*"], "paid_fallback": 1}})
        self.assertTrue(poisoned.paid_fallback_forbidden)

    def test_exhaustive_finite_lattice_laws_and_opsec_hygiene(self) -> None:
        opts = [None, *[self.t0 + timedelta(minutes=k) for k in range(8)]]
        for s in opts:
            for m in opts:
                joined = effective_cooldown(s, m)
                self.assertEqual(joined, effective_cooldown(m, s))
                if s is not None:
                    self.assertIsNotNone(joined)
                    assert joined is not None
                    self.assertGreaterEqual(joined, s)
        for a in range(10):
            self.assertEqual(effective_cap(a, 0), 0)
            for b in range(10):
                c = effective_cap(a, b)
                self.assertLessEqual(c, a)
                self.assertLessEqual(c, b)
                d = effective_cooldown_seconds(a, b)
                self.assertGreaterEqual(d, a)
                self.assertGreaterEqual(d, b)

        for rel in (
            "formal/Konu4HierarchicalQuotaLatticeSoundness.lean",
            "src/alplab_vendi_ast_synth/hierarchical_quota_lattice.py",
            "tests/test_hierarchical_quota_lattice.py",
        ):
            raw = (ROOT / rel).read_bytes()
            self.assertEqual(raw.count(36), 0, f"ASCII-36 forbidden in {rel}")


if __name__ == "__main__":
    unittest.main()
