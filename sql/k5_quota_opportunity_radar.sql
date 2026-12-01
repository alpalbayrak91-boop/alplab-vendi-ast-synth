-- SPDX-FileCopyrightText: 2026 AlpLab Research
-- SPDX-License-Identifier: MIT
-- IS-AMAHMUT-1EA291: Bi-Temporal PostgreSQL 17 Schema for BayesWhittle-ResetRouter,
-- Verified Ecosystem Opportunity Gates, and Langfuse-Axiom Hybrid OTel Lock-80 Ledger.
-- Strict zero-chr(36) SQL DDL (USD-only monetary columns).

CREATE TABLE IF NOT EXISTS public.k5_quota_arm_posterior (
    arm_id TEXT PRIMARY KEY,
    provider_name TEXT NOT NULL,
    provider_family TEXT NOT NULL DEFAULT 'GENERIC',
    capacity_units DOUBLE PRECISION NOT NULL CHECK (capacity_units > 0),
    stale_remaining_units DOUBLE PRECISION NOT NULL CHECK (stale_remaining_units >= 0),
    in_flight_reserved_units DOUBLE PRECISION NOT NULL DEFAULT 0 CHECK (in_flight_reserved_units >= 0),
    pacing_cliff_ratio DOUBLE PRECISION NOT NULL DEFAULT 0.25
        CHECK (pacing_cliff_ratio >= 0 AND pacing_cliff_ratio < 1),
    unit_multiplier_est DOUBLE PRECISION NOT NULL DEFAULT 1.0 CHECK (unit_multiplier_est > 0),
    alpha_burn DOUBLE PRECISION NOT NULL DEFAULT 2.0 CHECK (alpha_burn > 0),
    beta_burn DOUBLE PRECISION NOT NULL DEFAULT 1.0 CHECK (beta_burn > 0),
    reset_at TIMESTAMPTZ NOT NULL,
    valid_from TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    valid_until TIMESTAMPTZ,
    synced_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    CHECK (valid_until IS NULL OR valid_until > valid_from)
);

CREATE TABLE IF NOT EXISTS public.k5_verified_ecosystem_gates (
    gate_id TEXT PRIMARY KEY,
    provider_or_funder TEXT NOT NULL,
    max_benefit_usd NUMERIC(14, 2) NOT NULL CHECK (max_benefit_usd >= 0),
    gate_status TEXT NOT NULL CHECK (gate_status IN ('OPEN_ROLLING', 'OPEN_DEADLINE', 'CLOSED_TRAP')),
    deadline_utc TIMESTAMPTZ,
    requires_incorporation BOOLEAN NOT NULL DEFAULT FALSE,
    requires_company_domain BOOLEAN NOT NULL DEFAULT FALSE,
    critical_trap_summary TEXT NOT NULL,
    official_source_url TEXT NOT NULL,
    valid_from TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    valid_until TIMESTAMPTZ,
    recorded_at TIMESTAMPTZ NOT NULL DEFAULT NOW(),
    is_active BOOLEAN NOT NULL DEFAULT TRUE,
    CHECK (valid_until IS NULL OR valid_until > valid_from)
);

CREATE TABLE IF NOT EXISTS public.k5_otel_hybrid_span_ledger (
    span_seq BIGSERIAL PRIMARY KEY,
    traceparent TEXT NOT NULL CHECK (char_length(traceparent) = 55),
    span_name TEXT NOT NULL,
    span_kind TEXT NOT NULL CHECK (span_kind IN ('GENAI_SEMANTIC', 'HTTP_INFRA_TELEMETRY')),
    routed_sink TEXT NOT NULL CHECK (routed_sink IN ('LANGFUSE_OTLP', 'AXIOM_OTLP', 'LOCAL_PG17_SPOOL')),
    observation_units INTEGER NOT NULL DEFAULT 1 CHECK (observation_units >= 1),
    payload_bytes BIGINT NOT NULL DEFAULT 0 CHECK (payload_bytes >= 0),
    langfuse_cum_units INTEGER NOT NULL DEFAULT 0 CHECK (langfuse_cum_units >= 0 AND langfuse_cum_units <= 40000),
    axiom_cum_bytes BIGINT NOT NULL DEFAULT 0 CHECK (axiom_cum_bytes >= 0 AND axiom_cum_bytes <= 429496729600),
    zero_cash_overage_usd NUMERIC(10, 4) NOT NULL DEFAULT 0.0000 CHECK (zero_cash_overage_usd = 0.0000),
    created_at TIMESTAMPTZ NOT NULL DEFAULT NOW()
);

CREATE OR REPLACE FUNCTION public.fn_k5_exact_nb_q95_burn(
    p_alpha DOUBLE PRECISION,
    p_beta DOUBLE PRECISION
) RETURNS DOUBLE PRECISION
LANGUAGE sql
IMMUTABLE
PARALLEL SAFE
AS '
    SELECT GREATEST(
        0.0,
        (p_alpha / p_beta)
        + (
            1.6448536269514722
            + (1.6448536269514722 * 1.6448536269514722 - 1.0)
              * LEAST((2.0 + p_beta) / sqrt(p_alpha * (1.0 + p_beta)), 1.5) / 6.0
          ) * sqrt(p_alpha * (1.0 + p_beta) / (p_beta * p_beta))
    );
';
