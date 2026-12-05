# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Hierarchical (account, provider, model) fail-closed quota lattice operator.

Implements the constructive lattice verified in
`formal/Konu4HierarchicalQuotaLatticeSoundness.lean`:
1. Wildcard-dominant cooldown join: effective_cooldown(cd_star, cd_model) = max over non-None.
2. HTTP 402 / account-level daily-quota wildcard ('*') quarantine propagation vs
   HTTP 429 / model-level quota sibling isolation.
3. Fail-closed cap meet between in-memory policy limits and database row limits
   (min on call/token/concurrency caps, max on cooldown_seconds, strict paid_fallback=False).
"""
from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Mapping

ACCOUNT_CREDIT_EXHAUSTED_KINDS: frozenset[str] = frozenset({
    "provider_http_402",
    "CREDITS_EXHAUSTED",
    "PAYMENT_REQUIRED",
    "BILLING_EXHAUSTED",
})

PER_MODEL_QUOTA_KINDS: frozenset[str] = frozenset({
    "quota",
    "UPSTREAM_QUOTA",
    "KOTA_SINIR_DOLU",
})

LOCAL_INFRA_PREFIXES: tuple[str, ...] = (
    "INFRA_PORT_CLOSED",
    "GONDERILMEDI_MODEL_DOGRULANAMADI",
    "WORKER_RESTARTED",
)

LOCAL_INFRA_KINDS: frozenset[str] = frozenset({
    "INFRA_PORT_CLOSED",
    "MODEL_DOGRULANAMADI",
    "WORKER_RESTARTED",
    "worker_restarted",
    "worker_restarted_or_expired",
})


def parse_utc_ts(val: datetime | str | None) -> datetime | None:
    """Normalize optional ISO-8601 string or datetime into UTC-aware datetime."""
    if val is None:
        return None
    if isinstance(val, datetime):
        return val.astimezone(timezone.utc) if val.tzinfo else val.replace(tzinfo=timezone.utc)
    parsed = datetime.fromisoformat(str(val))
    return parsed.astimezone(timezone.utc) if parsed.tzinfo else parsed.replace(tzinfo=timezone.utc)


def effective_cooldown(
    cd_star: datetime | str | None,
    cd_model: datetime | str | None,
) -> datetime | None:
    """Return hierarchical join max(cd_star, cd_model) over active UTC timestamps."""
    ts_star = parse_utc_ts(cd_star)
    ts_model = parse_utc_ts(cd_model)
    if ts_star is None:
        return ts_model
    if ts_model is None:
        return ts_star
    return ts_star if ts_star >= ts_model else ts_model


def monotonic_cooldown(
    previous: datetime | str | None,
    proposed: datetime | str | None,
) -> datetime | None:
    """Ensure cooldown updates never shorten an already-active quarantine."""
    return effective_cooldown(previous, proposed)


def effective_cap(mem_cap: int, db_cap: int | None) -> int:
    """Fail-closed meet between in-memory cap and optional nonnegative DB row cap."""
    if type(mem_cap) is not int or mem_cap < 0:
        raise ValueError("mem_cap must be a nonnegative int")
    if db_cap is None:
        return mem_cap
    if type(db_cap) is not int or db_cap < 0:
        raise ValueError("db_cap must be None or a nonnegative int")
    return mem_cap if mem_cap <= db_cap else db_cap


def effective_cooldown_seconds(mem_seconds: int, db_seconds: int | None) -> int:
    """Fail-closed join on cooldown durations (longer cooldown wins)."""
    if type(mem_seconds) is not int or mem_seconds < 0:
        raise ValueError("mem_seconds must be a nonnegative int")
    if db_seconds is None:
        return mem_seconds
    if type(db_seconds) is not int or db_seconds < 0:
        raise ValueError("db_seconds must be None or a nonnegative int")
    return mem_seconds if mem_seconds >= db_seconds else db_seconds


def classify_cooldown_scope(error_kind: str | None) -> tuple[str, str | None]:
    """Map error_kind to (error_domain, cooldown_scope) where scope in {'*', 'model', None}."""
    if not error_kind:
        return ("none", None)
    raw = str(error_kind).strip()
    upper = raw.upper()
    if raw in LOCAL_INFRA_KINDS or any(upper.startswith(p) for p in LOCAL_INFRA_PREFIXES):
        return ("local_infra", None)
    if (
        raw in ACCOUNT_CREDIT_EXHAUSTED_KINDS
        or upper in ACCOUNT_CREDIT_EXHAUSTED_KINDS
        or raw.lower().startswith("provider_http_402")
    ):
        return ("upstream_quota", "*")
    if raw in PER_MODEL_QUOTA_KINDS or upper in PER_MODEL_QUOTA_KINDS:
        return ("upstream_quota", "model")
    return ("upstream_or_runtime", None)


def map_http_status_to_settlement(status_code: int | None) -> tuple[str, str | None]:
    """Fail-closed HTTP status classifier separating 402 credit exhaustion from 429 rate limits."""
    if status_code is None or type(status_code) is not int:
        return ("review", "invalid_http_status")
    if status_code == 402:
        return ("failed", "provider_http_402")
    if status_code == 429:
        return ("failed", "quota")
    if status_code >= 500:
        return ("review", "provider_server_error")
    if not 200 <= status_code < 300:
        return ("failed", "provider_http_error")
    return ("complete", None)


@dataclass(frozen=True)
class EffectivePolicyLimits:
    account_daily_calls: int
    account_daily_tokens: int
    account_max_concurrency: int
    account_cooldown_seconds: int
    model_daily_calls: int | None
    model_daily_tokens: int | None
    model_max_concurrency: int
    model_cooldown_seconds: int
    cooldown_until: datetime | None
    paid_fallback_forbidden: bool


def reconcile_policy_rows(
    memory_policy: Mapping[str, object],
    requested_model: str,
    rows_by_model: Mapping[str, Mapping[str, object]],
) -> EffectivePolicyLimits:
    """Reconcile in-memory route policy with '*' and model DB rows fail-closed."""
    pf_bad = bool(memory_policy.get("paid_fallback", False) is not False)
    for row in rows_by_model.values():
        pf = row.get("paid_fallback")
        if pf is not None and bool(pf) is not False:
            pf_bad = True

    db_star = rows_by_model.get("*") or {}
    db_model = (rows_by_model.get(requested_model) if requested_model != "*" else None) or {}

    mem_calls = int(memory_policy["daily_calls"])  # type: ignore[arg-type]
    mem_tokens = int(memory_policy["daily_input_tokens"])  # type: ignore[arg-type]
    mem_conc = int(memory_policy["max_concurrency"])  # type: ignore[arg-type]
    mem_cd = int(memory_policy.get("cooldown_seconds", 300))  # type: ignore[arg-type]

    star_calls = db_star.get("daily_calls") if type(db_star.get("daily_calls")) is int else None
    star_tokens = db_star.get("daily_input_tokens") if type(db_star.get("daily_input_tokens")) is int else None
    star_conc = db_star.get("max_concurrency") if type(db_star.get("max_concurrency")) is int else None
    star_cd = db_star.get("cooldown_seconds") if type(db_star.get("cooldown_seconds")) is int else None

    acct_calls = effective_cap(mem_calls, star_calls)
    acct_tokens = effective_cap(mem_tokens, star_tokens)
    acct_conc = effective_cap(mem_conc, star_conc)
    acct_cd = effective_cooldown_seconds(mem_cd, star_cd)

    mcaps = memory_policy.get("model_daily_input_tokens")
    dict_m_tok = mcaps[requested_model] if isinstance(mcaps, Mapping) and type(mcaps.get(requested_model)) is int else None
    db_m_tok = db_model.get("daily_input_tokens") if type(db_model.get("daily_input_tokens")) is int else None
    if dict_m_tok is not None and db_m_tok is not None:
        eff_m_tok: int | None = effective_cap(dict_m_tok, db_m_tok)
    else:
        eff_m_tok = db_m_tok if db_m_tok is not None else dict_m_tok

    eff_m_calls = db_model.get("daily_calls") if type(db_model.get("daily_calls")) is int else None
    db_m_conc = db_model.get("max_concurrency") if type(db_model.get("max_concurrency")) is int else None
    eff_m_conc = effective_cap(acct_conc, db_m_conc)
    db_m_cd = db_model.get("cooldown_seconds") if type(db_model.get("cooldown_seconds")) is int else None
    eff_m_cd = effective_cooldown_seconds(acct_cd, db_m_cd)

    joined_cd = effective_cooldown(
        db_star.get("cooldown_until"),  # type: ignore[arg-type]
        db_model.get("cooldown_until"),  # type: ignore[arg-type]
    )

    return EffectivePolicyLimits(
        account_daily_calls=acct_calls,
        account_daily_tokens=acct_tokens,
        account_max_concurrency=acct_conc,
        account_cooldown_seconds=acct_cd,
        model_daily_calls=eff_m_calls,
        model_daily_tokens=eff_m_tok,
        model_max_concurrency=eff_m_conc,
        model_cooldown_seconds=eff_m_cd,
        cooldown_until=joined_cd,
        paid_fallback_forbidden=pf_bad,
    )


__all__ = [
    "ACCOUNT_CREDIT_EXHAUSTED_KINDS",
    "EffectivePolicyLimits",
    "LOCAL_INFRA_KINDS",
    "PER_MODEL_QUOTA_KINDS",
    "classify_cooldown_scope",
    "effective_cap",
    "effective_cooldown",
    "effective_cooldown_seconds",
    "map_http_status_to_settlement",
    "monotonic_cooldown",
    "parse_utc_ts",
    "reconcile_policy_rows",
]
