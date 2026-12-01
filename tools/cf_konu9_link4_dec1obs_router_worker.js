// SPDX-License-Identifier: MIT
// KONU-9 LINK4 Dec 1, 2026 Workers Logs / Observability Resilient Edge Router
// Paket: FLEX-202611281610-898C64 | IS-ID: IS-K9-LINK4-DEC1OBS-EDGE-ROUTER-20261128
// Pure ESM Cloudflare Worker (0 external dependencies, 0 chr(36) KURAL-3 strict, 0.0000 USD cash burn).
// Closes commercial LINK4 traps (Bitly, Dub.co, Rebrandly, Short.io) + Dec 1, 2026 Cloudflare Observability cliff.

import {
  hasTraversalToken,
  normalizePathnameZeroRegex,
  isValidDomainZeroRegex,
  isValidSlugZeroRegex,
  isPrivateOrBlockedHostZeroRegex,
} from "./cf_konu9_link4_zero_regex_path_guard.js";

async function getSubtleCrypto() {
  if (globalThis.crypto && globalThis.crypto.subtle) {
    return globalThis.crypto.subtle;
  }
  const nodeCrypto = await import("node:crypto");
  return nodeCrypto.webcrypto.subtle;
}


const GENESIS_HASH = "0000000000000000000000000000000000000000000000000000000000000000";

const ALLOWED_PRODUCTS = Object.assign(Object.create(null), {
  muhur: true,
  plakakes_2d: true,
  altech_saha_pro: true,
  tahta_lab: true,
  tastetwin: true,
  kiosk: true,
  ekonomi: true,
});

export function isValidIdempotencyKeyZeroRegex(idemKey) {
  if (typeof idemKey !== "string") {
    return false;
  }
  if (idemKey.length < 8 || idemKey.length > 128) {
    return false;
  }
  for (let i = 0; i < idemKey.length; i += 1) {
    const c = idemKey.charCodeAt(i);
    const isLower = c >= 97 && c <= 122;
    const isUpper = c >= 65 && c <= 90;
    const isDigit = c >= 48 && c <= 57;
    const isAllowedPunct = c === 46 || c === 95 || c === 58 || c === 45;
    if (!isLower && !isUpper && !isDigit && !isAllowedPunct) {
      return false;
    }
  }
  return true;
}

const DEFAULT_LIMITS = Object.freeze({
  d1WritesLock80: 80000,
  d1ReadsLock80: 4000000,
  d1DbBytesLock80: 400000000,
  obsBytesLock80: 400000000,
  obsEventsLock80: 160000,
  writesPerCreate: 4,
  writesPerEdit: 3,
  writesPerClick: 3,
  writesPerTombstone: 3,
  maxReplayWindowSec: 300,
});

const SECURITY_HEADERS = Object.freeze({
  "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'; base-uri 'none'",
  "X-Content-Type-Options": "nosniff",
  "Referrer-Policy": "no-referrer",
  "Cache-Control": "no-store",
  "X-Link4-Zero-Card": "0.0000-USD-LOCK80",
});

function jsonResponse(bodyObj, status, extraHeaders) {
  const headers = Object.assign(
    { "Content-Type": "application/json; charset=utf-8" },
    SECURITY_HEADERS,
    extraHeaders || {}
  );
  return new Response(JSON.stringify(bodyObj), { status: status, headers: headers });
}

function parsePositiveInt(val, fallback) {
  if (typeof val === "boolean" || val === null || val === undefined) {
    return fallback;
  }
  const n = Number(val);
  if (!Number.isInteger(n) || n <= 0) {
    return fallback;
  }
  return n;
}

export function getLimits(env) {
  const e = env || {};
  return {
    d1WritesLock80: parsePositiveInt(e.LINK4_D1_FREE_DAILY_WRITES_LOCK80, DEFAULT_LIMITS.d1WritesLock80),
    d1ReadsLock80: parsePositiveInt(e.LINK4_D1_FREE_DAILY_READS_LOCK80, DEFAULT_LIMITS.d1ReadsLock80),
    d1DbBytesLock80: parsePositiveInt(e.LINK4_D1_FREE_PER_DB_BYTES_LOCK80, DEFAULT_LIMITS.d1DbBytesLock80),
    obsBytesLock80: parsePositiveInt(e.LINK4_OBS_DEC1_FREE_DAILY_BYTES_LOCK80, DEFAULT_LIMITS.obsBytesLock80),
    obsEventsLock80: parsePositiveInt(e.LINK4_OBS_DEC1_FREE_DAILY_EVENTS_LOCK80, DEFAULT_LIMITS.obsEventsLock80),
    writesPerCreate: parsePositiveInt(e.LINK4_WRITES_PER_CREATE, DEFAULT_LIMITS.writesPerCreate),
    writesPerEdit: parsePositiveInt(e.LINK4_WRITES_PER_EDIT, DEFAULT_LIMITS.writesPerEdit),
    writesPerClick: parsePositiveInt(e.LINK4_WRITES_PER_CLICK, DEFAULT_LIMITS.writesPerClick),
    writesPerTombstone: parsePositiveInt(e.LINK4_WRITES_PER_TOMBSTONE, DEFAULT_LIMITS.writesPerTombstone),
    maxReplayWindowSec: DEFAULT_LIMITS.maxReplayWindowSec,
  };
}

export function computeDec1ObsSamplingBps(rawDailyBytes, rawDailyEvents, byteCap, eventCap, otelPersist) {
  const inputs = [rawDailyBytes, rawDailyEvents, byteCap, eventCap, otelPersist];
  for (let i = 0; i < inputs.length; i += 1) {
    if (typeof inputs[i] !== "number" || !Number.isInteger(inputs[i])) {
      return 0;
    }
  }
  if (byteCap <= 0 || eventCap <= 0 || rawDailyBytes < 0 || rawDailyEvents < 0) {
    return 0;
  }
  const mult = otelPersist !== 0 ? 2 : 1;
  const effBytes = rawDailyBytes * mult;
  const effEvents = rawDailyEvents * mult;
  const bpsBytes = effBytes <= byteCap ? 10000 : Math.floor((byteCap * 10000) / effBytes);
  const bpsEvents = effEvents <= eventCap ? 10000 : Math.floor((eventCap * 10000) / effEvents);
  return Math.max(0, Math.min(10000, Math.min(bpsBytes, bpsEvents)));
}

export function isPrivateOrBlockedHost(hostname) {
  return isPrivateOrBlockedHostZeroRegex(hostname);
}

export function isSafeHttpsDestination(rawUrl) {
  if (typeof rawUrl !== "string") {
    return { ok: false, reason: "URL_NOT_STRING" };
  }
  const trimmed = rawUrl.trim();
  if (trimmed.length < 10 || trimmed.length > 2048) {
    return { ok: false, reason: "URL_LENGTH_INVALID" };
  }
  if (/[\r\n\t\x00-\x1f]/.test(trimmed)) {
    return { ok: false, reason: "URL_CONTROL_CHARS" };
  }
  let parsed;
  try {
    parsed = new URL(trimmed);
  } catch (_err) {
    return { ok: false, reason: "URL_PARSE_FAILED" };
  }
  if (parsed.protocol !== "https:") {
    return { ok: false, reason: "HTTPS_REQUIRED" };
  }
  if (parsed.username || parsed.password) {
    return { ok: false, reason: "URL_CREDENTIALS_FORBIDDEN" };
  }
  if (isPrivateOrBlockedHost(parsed.hostname)) {
    return { ok: false, reason: "SSRF_HOST_BLOCKED" };
  }
  return { ok: true, normalized: parsed.toString() };
}

export function validateDomainAndSlug(domain, slug) {
  if (typeof domain !== "string" || typeof slug !== "string") {
    return { ok: false, reason: "INVALID_DOMAIN_OR_SLUG_TYPE" };
  }
  const d = domain.trim().toLowerCase();
  const s = slug.trim();
  if (!isValidDomainZeroRegex(d)) {
    return { ok: false, reason: "INVALID_DOMAIN_FORMAT" };
  }
  if (!isValidSlugZeroRegex(s)) {
    return { ok: false, reason: "INVALID_OR_FORBIDDEN_SLUG" };
  }
  return { ok: true, domain: d, slug: s };
}

export function redactPii(text) {
  let out = String(text || "");
  out = out.replace(/[a-zA-Z0-9._%+-]+@[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}/g, "[REDACTED_EMAIL]");
  out = out.replace(/\b[1-9]\d{10}\b/g, "[REDACTED_TCKN]");
  out = out.replace(/Bearer\s+[A-Za-z0-9._-]+/gi, "Bearer [REDACTED_TOKEN]");
  out = out.replace(/([?&](?:token|secret|key|auth)=)[^&\s]+/gi, function (_m, p1) {
    return p1 + "[REDACTED_SECRET]";
  });
  return out;
}

function toHex(arrayBuffer) {
  const bytes = new Uint8Array(arrayBuffer);
  let hex = "";
  for (let i = 0; i < bytes.length; i += 1) {
    hex += bytes[i].toString(16).padStart(2, "0");
  }
  return hex;
}

export async function sha256Hex(message) {
  const data = new TextEncoder().encode(String(message));
  const digest = await (await getSubtleCrypto()).digest("SHA-256", data);
  return toHex(digest);
}

export async function hmacSha256Hex(secret, message) {
  const enc = new TextEncoder();
  const key = await (await getSubtleCrypto()).importKey(
    "raw",
    enc.encode(String(secret)),
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"]
  );
  const sig = await (await getSubtleCrypto()).sign("HMAC", key, enc.encode(String(message)));
  return toHex(sig);
}

function timingSafeEqualHex(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff |= a.charCodeAt(i) ^ b.charCodeAt(i);
  }
  return diff === 0;
}

export async function verifyAdminHmac(request, rawBody, env, nowSec) {
  const secret = env && env.LINK4_HMAC_SECRET;
  if (!secret || String(secret).length < 16) {
    return { ok: false, status: 403, reason: "AUTH_DENIED" };
  }
  const url = new URL(request.url);
  if (
    url.searchParams.has("token") ||
    url.searchParams.has("secret") ||
    url.searchParams.has("api_key") ||
    url.searchParams.has("key")
  ) {
    return { ok: false, status: 400, reason: "QUERY_SECRET_FORBIDDEN" };
  }
  const sigHeader = request.headers.get("X-Link4-Signature") || "";
  const tsHeader = request.headers.get("X-Link4-Timestamp") || "";
  if (!sigHeader || !tsHeader) {
    return { ok: false, status: 403, reason: "AUTH_DENIED" };
  }
  const tsNum = Number(tsHeader);
  const now = typeof nowSec === "number" ? nowSec : Math.floor(Date.now() / 1000);
  const limits = getLimits(env);
  if (!Number.isInteger(tsNum) || Math.abs(now - tsNum) > limits.maxReplayWindowSec) {
    return { ok: false, status: 403, reason: "AUTH_DENIED" };
  }
  const canonical =
    request.method.toUpperCase() +
    "\n" +
    url.pathname +
    "\n" +
    String(tsNum) +
    "\n" +
    String(rawBody || "");
  const expected = await hmacSha256Hex(secret, canonical);
  if (!timingSafeEqualHex(sigHeader.toLowerCase(), expected.toLowerCase())) {
    return { ok: false, status: 403, reason: "AUTH_DENIED" };
  }
  return { ok: true, status: 200, reason: "OK" };
}

function getUtcDay(nowMs) {
  return new Date(nowMs).toISOString().slice(0, 10);
}

async function getDailyQuotaRow(db, dayUtc) {
  const row = await db
    .prepare(
      "SELECT day_utc, d1_writes_used, d1_reads_used, d1_db_bytes_est, obs_bytes_used, obs_events_used, obs_shed_count FROM link4_daily_quota WHERE day_utc = ?"
    )
    .bind(dayUtc)
    .first();
  if (row) {
    return row;
  }
  return {
    day_utc: dayUtc,
    d1_writes_used: 0,
    d1_reads_used: 0,
    d1_db_bytes_est: 0,
    obs_bytes_used: 0,
    obs_events_used: 0,
    obs_shed_count: 0,
  };
}

async function getLatestWormHash(db) {
  const row = await db
    .prepare("SELECT payload_sha256 FROM link4_worm_audit ORDER BY seq DESC LIMIT 1")
    .first();
  return row && row.payload_sha256 ? row.payload_sha256 : GENESIS_HASH;
}

function extractRawUrlPathBeforeQueryOrHash(rawUrlString) {
  const s = String(rawUrlString || "");
  if (!s) {
    return "";
  }
  let start = 0;
  const schemeIdx = s.indexOf("://");
  if (schemeIdx >= 0) {
    const slashIdx = s.indexOf("/", schemeIdx + 3);
    const qAfterHost = s.indexOf("?", schemeIdx + 3);
    const hAfterHost = s.indexOf("#", schemeIdx + 3);
    if (
      slashIdx < 0 ||
      (qAfterHost >= 0 && qAfterHost < slashIdx) ||
      (hAfterHost >= 0 && hAfterHost < slashIdx)
    ) {
      return "/";
    }
    start = slashIdx;
  }
  let end = s.length;
  const qIdx = s.indexOf("?", start);
  if (qIdx >= 0 && qIdx < end) {
    end = qIdx;
  }
  const hIdx = s.indexOf("#", start);
  if (hIdx >= 0 && hIdx < end) {
    end = hIdx;
  }
  return s.slice(start, end);
}

function hasPathTraversal(rawUrlString) {
  const pathSlice = extractRawUrlPathBeforeQueryOrHash(rawUrlString);
  return hasTraversalToken(pathSlice);
}

function emitTailSafe(env, quotaRow, limits, record) {
  const serialized = redactPii(JSON.stringify(record));
  const estBytes = new TextEncoder().encode(serialized).length + 256;
  const nextBytes = (quotaRow.obs_bytes_used || 0) + estBytes;
  const nextEvents = (quotaRow.obs_events_used || 0) + 1;
  if (nextBytes > limits.obsBytesLock80 || nextEvents > limits.obsEventsLock80) {
    return { emitted: false, shed: true, estBytes: estBytes };
  }
  if (env && typeof env.TAIL_SINK === "function") {
    env.TAIL_SINK(serialized);
  }
  return { emitted: true, shed: false, estBytes: estBytes };
}

export async function handleLink4Request(request, env, nowMsOverride) {
  const nowMs = typeof nowMsOverride === "number" ? nowMsOverride : Date.now();
  const nowIso = new Date(nowMs).toISOString();
  const nowSec = Math.floor(nowMs / 1000);
  const dayUtc = getUtcDay(nowMs);
  const limits = getLimits(env);
  const db = env && env.LINK4_DB;

  if (!db) {
    return jsonResponse({ error: "D1_BINDING_MISSING" }, 503);
  }

  if (hasPathTraversal(request.url)) {
    return jsonResponse({ error: "PATH_TRAVERSAL_BLOCKED" }, 400);
  }

  const url = new URL(request.url);
  const method = request.method.toUpperCase();
  const pathCheck = normalizePathnameZeroRegex(url.pathname);
  if (!pathCheck.ok) {
    return jsonResponse({ error: pathCheck.reason }, 400);
  }
  const path = "/" + pathCheck.normalized;

  if (method === "GET" && path === "/health") {
    const quota = await getDailyQuotaRow(db, dayUtc);
    const samplingBps = computeDec1ObsSamplingBps(
      quota.obs_bytes_used,
      quota.obs_events_used,
      limits.obsBytesLock80,
      limits.obsEventsLock80,
      0
    );
    return jsonResponse(
      {
        status: "ok",
        service: "konu9-link4-dec1obs-router",
        day_utc: dayUtc,
        cost_usd: "0.0000 USD",
        d1_writes_used: quota.d1_writes_used,
        d1_writes_lock80: limits.d1WritesLock80,
        obs_bytes_used: quota.obs_bytes_used,
        obs_bytes_lock80: limits.obsBytesLock80,
        obs_events_used: quota.obs_events_used,
        obs_events_lock80: limits.obsEventsLock80,
        obs_sampling_bps: samplingBps,
      },
      200
    );
  }

  if (method === "GET" && path.startsWith("/r/")) {
    const parts = path.slice(3).split("/");
    if (parts.length !== 2) {
      return jsonResponse({ error: "INVALID_REDIRECT_PATH" }, 404);
    }
    const check = validateDomainAndSlug(parts[0], parts[1]);
    if (!check.ok) {
      return jsonResponse({ error: check.reason }, 400);
    }
    const tomb = await db
      .prepare("SELECT tombstoned_at FROM link4_tombstones WHERE domain = ? AND slug = ?")
      .bind(check.domain, check.slug)
      .first();
    if (tomb) {
      return jsonResponse({ error: "LINK_TOMBSTONED_GONE", tombstoned_at: tomb.tombstoned_at }, 410);
    }
    const link = await db
      .prepare(
        "SELECT destination_url, redirect_code, product_code, status FROM link4_links WHERE domain = ? AND slug = ?"
      )
      .bind(check.domain, check.slug)
      .first();
    if (!link || link.status !== "active") {
      return jsonResponse({ error: "LINK_NOT_FOUND" }, 404);
    }

    const quota = await getDailyQuotaRow(db, dayUtc);
    const writesNeeded = limits.writesPerClick;
    let clickRecorded = false;
    if (
      quota.d1_writes_used + writesNeeded <= limits.d1WritesLock80 &&
      quota.d1_db_bytes_est + 512 <= limits.d1DbBytesLock80
    ) {
      const clientIp = request.headers.get("CF-Connecting-IP") || "0.0.0.0";
      const ipSalt = (env && env.LINK4_IP_SALT_SECRET) || "default-salt-rotate-me";
      const actorHash = await sha256Hex(dayUtc + ":" + ipSalt + ":" + clientIp);
      const prevHash = await getLatestWormHash(db);
      const payloadHash = await sha256Hex(
        prevHash + "|CLICK|" + check.domain + "|" + check.slug + "|" + nowIso
      );
      await db.batch([
        db
          .prepare("UPDATE link4_links SET click_count = click_count + 1, updated_at = ? WHERE domain = ? AND slug = ?")
          .bind(nowIso, check.domain, check.slug),
        db
          .prepare(
            "INSERT INTO link4_worm_audit (event_day, event_type, domain, slug, product_code, actor_hash, payload_sha256, prev_hash, created_at) VALUES (?, 'CLICK', ?, ?, ?, ?, ?, ?, ?)"
          )
          .bind(dayUtc, check.domain, check.slug, link.product_code, actorHash, payloadHash, prevHash, nowIso),
        db
          .prepare(
            "INSERT INTO link4_daily_quota (day_utc, d1_writes_used, d1_reads_used, d1_db_bytes_est, obs_bytes_used, obs_events_used, obs_shed_count, updated_at) VALUES (?, ?, 3, 512, 0, 0, 0, ?) ON CONFLICT(day_utc) DO UPDATE SET d1_writes_used = d1_writes_used + excluded.d1_writes_used, d1_reads_used = d1_reads_used + 3, d1_db_bytes_est = d1_db_bytes_est + 512, updated_at = excluded.updated_at"
          )
          .bind(dayUtc, writesNeeded, nowIso),
      ]);
      clickRecorded = true;
    }

    const redirectHeaders = Object.assign(
      {
        Location: link.destination_url,
        "X-Link4-Click-Recorded": clickRecorded ? "1" : "0-lock80-shed",
      },
      SECURITY_HEADERS
    );
    return new Response(null, { status: link.redirect_code, headers: redirectHeaders });
  }

  if (path.startsWith("/api/v1/")) {
    const rawBody = method === "GET" || method === "DELETE" ? "" : await request.text();
    const auth = await verifyAdminHmac(request, rawBody, env, nowSec);
    if (!auth.ok) {
      const quota = await getDailyQuotaRow(db, dayUtc);
      const tailRes = emitTailSafe(env, quota, limits, {
        level: "warn",
        event_kind: "quota_gate",
        status: auth.status,
        path: path,
        reason: auth.reason,
      });
      if (tailRes.shed && quota.d1_writes_used + 1 <= limits.d1WritesLock80) {
        await db
          .prepare(
            "INSERT INTO link4_daily_quota (day_utc, d1_writes_used, obs_shed_count, updated_at) VALUES (?, 1, 1, ?) ON CONFLICT(day_utc) DO UPDATE SET d1_writes_used = d1_writes_used + 1, obs_shed_count = obs_shed_count + 1, updated_at = excluded.updated_at"
          )
          .bind(dayUtc, nowIso)
          .run();
      }
      return jsonResponse({ error: auth.reason }, auth.status);
    }

    if (method === "GET" && path === "/api/v1/observability/budget") {
      const quota = await getDailyQuotaRow(db, dayUtc);
      const samplingBps = computeDec1ObsSamplingBps(
        quota.obs_bytes_used,
        quota.obs_events_used,
        limits.obsBytesLock80,
        limits.obsEventsLock80,
        0
      );
      return jsonResponse(
        {
          day_utc: dayUtc,
          dec1_policy_effective: "2026-12-01",
          free_daily_ingestion_cap_bytes: 500000000,
          lock80_daily_ingestion_cap_bytes: limits.obsBytesLock80,
          obs_bytes_used: quota.obs_bytes_used,
          obs_events_used: quota.obs_events_used,
          obs_events_lock80: limits.obsEventsLock80,
          obs_shed_count: quota.obs_shed_count,
          obs_sampling_bps: samplingBps,
          paid_storage_cliff_mb: 42857,
          paid_storage_lock80_mb: 34285,
          d1_writes_used: quota.d1_writes_used,
          d1_writes_lock80: limits.d1WritesLock80,
          d1_db_bytes_est: quota.d1_db_bytes_est,
          d1_db_bytes_lock80: limits.d1DbBytesLock80,
          cash_cost_usd: "0.0000 USD",
        },
        200
      );
    }

    if (method === "POST" && path === "/api/v1/links") {
      const idemKey = request.headers.get("Idempotency-Key") || "";
      if (!isValidIdempotencyKeyZeroRegex(idemKey)) {
        return jsonResponse({ error: "IDEMPOTENCY_KEY_REQUIRED" }, 400);
      }
      const existingIdem = await db
        .prepare("SELECT status_code, response_json FROM link4_idempotency_keys WHERE idem_key = ?")
        .bind(idemKey)
        .first();
      if (existingIdem) {
        return jsonResponse(JSON.parse(existingIdem.response_json), 200, { "X-Idempotent-Replay": "1" });
      }

      let body;
      try {
        body = JSON.parse(rawBody || "{}");
      } catch (_err) {
        return jsonResponse({ error: "INVALID_JSON" }, 400);
      }
      const ds = validateDomainAndSlug(body.domain, body.slug);
      if (!ds.ok) {
        return jsonResponse({ error: ds.reason }, 400);
      }
      const productCode = String(body.product_code || "").trim();
      if (!Object.prototype.hasOwnProperty.call(ALLOWED_PRODUCTS, productCode)) {
        return jsonResponse({ error: "INVALID_PRODUCT_CODE" }, 400);
      }
      const urlCheck = isSafeHttpsDestination(body.destination_url);
      if (!urlCheck.ok) {
        return jsonResponse({ error: urlCheck.reason }, 400);
      }
      const redirectCode = body.redirect_code === 301 ? 301 : 302;

      const quota = await getDailyQuotaRow(db, dayUtc);
      if (
        quota.d1_writes_used + limits.writesPerCreate > limits.d1WritesLock80 ||
        quota.d1_db_bytes_est + 1024 > limits.d1DbBytesLock80
      ) {
        return jsonResponse({ error: "D1_LOCK80_WRITE_SHIELD" }, 429);
      }

      const tomb = await db
        .prepare("SELECT 1 AS hit FROM link4_tombstones WHERE domain = ? AND slug = ?")
        .bind(ds.domain, ds.slug)
        .first();
      if (tomb) {
        return jsonResponse({ error: "SLUG_TOMBSTONED_NO_REUSE" }, 409);
      }
      const dup = await db
        .prepare("SELECT 1 AS hit FROM link4_links WHERE domain = ? AND slug = ?")
        .bind(ds.domain, ds.slug)
        .first();
      if (dup) {
        return jsonResponse({ error: "SLUG_ALREADY_EXISTS" }, 409);
      }

      const actorHash = await sha256Hex("admin:" + dayUtc);
      const prevHash = await getLatestWormHash(db);
      const payloadHash = await sha256Hex(
        prevHash + "|CREATE|" + ds.domain + "|" + ds.slug + "|" + urlCheck.normalized + "|" + nowIso
      );
      const respObj = {
        short_url: "https://" + ds.domain + "/" + ds.slug,
        domain: ds.domain,
        slug: ds.slug,
        product_code: productCode,
        destination_url: urlCheck.normalized,
        redirect_code: redirectCode,
        worm_sha256: payloadHash,
      };

      await db.batch([
        db
          .prepare(
            "INSERT INTO link4_links (domain, slug, product_code, destination_url, redirect_code, edit_count, click_count, status, created_at, updated_at) VALUES (?, ?, ?, ?, ?, 0, 0, 'active', ?, ?)"
          )
          .bind(ds.domain, ds.slug, productCode, urlCheck.normalized, redirectCode, nowIso, nowIso),
        db
          .prepare(
            "INSERT INTO link4_worm_audit (event_day, event_type, domain, slug, product_code, actor_hash, payload_sha256, prev_hash, created_at) VALUES (?, 'CREATE', ?, ?, ?, ?, ?, ?, ?)"
          )
          .bind(dayUtc, ds.domain, ds.slug, productCode, actorHash, payloadHash, prevHash, nowIso),
        db
          .prepare(
            "INSERT INTO link4_idempotency_keys (idem_key, route, status_code, response_json, created_at) VALUES (?, 'POST /api/v1/links', 201, ?, ?)"
          )
          .bind(idemKey, JSON.stringify(respObj), nowIso),
        db
          .prepare(
            "INSERT INTO link4_daily_quota (day_utc, d1_writes_used, d1_reads_used, d1_db_bytes_est, obs_bytes_used, obs_events_used, obs_shed_count, updated_at) VALUES (?, ?, 3, 1024, 0, 0, 0, ?) ON CONFLICT(day_utc) DO UPDATE SET d1_writes_used = d1_writes_used + excluded.d1_writes_used, d1_reads_used = d1_reads_used + 3, d1_db_bytes_est = d1_db_bytes_est + 1024, updated_at = excluded.updated_at"
          )
          .bind(dayUtc, limits.writesPerCreate, nowIso),
      ]);

      return jsonResponse(respObj, 201);
    }

    if (method === "PATCH" && path.startsWith("/api/v1/links/")) {
      const parts = path.slice("/api/v1/links/".length).split("/");
      if (parts.length !== 2) {
        return jsonResponse({ error: "INVALID_LINK_PATH" }, 400);
      }
      const ds = validateDomainAndSlug(parts[0], parts[1]);
      if (!ds.ok) {
        return jsonResponse({ error: ds.reason }, 400);
      }
      let body;
      try {
        body = JSON.parse(rawBody || "{}");
      } catch (_err) {
        return jsonResponse({ error: "INVALID_JSON" }, 400);
      }
      const urlCheck = isSafeHttpsDestination(body.destination_url);
      if (!urlCheck.ok) {
        return jsonResponse({ error: urlCheck.reason }, 400);
      }
      const quota = await getDailyQuotaRow(db, dayUtc);
      if (quota.d1_writes_used + limits.writesPerEdit > limits.d1WritesLock80) {
        return jsonResponse({ error: "D1_LOCK80_WRITE_SHIELD" }, 429);
      }
      const existing = await db
        .prepare("SELECT product_code, edit_count, status FROM link4_links WHERE domain = ? AND slug = ?")
        .bind(ds.domain, ds.slug)
        .first();
      if (!existing || existing.status !== "active") {
        return jsonResponse({ error: "LINK_NOT_FOUND" }, 404);
      }

      const actorHash = await sha256Hex("admin:" + dayUtc);
      const prevHash = await getLatestWormHash(db);
      const payloadHash = await sha256Hex(
        prevHash + "|EDIT|" + ds.domain + "|" + ds.slug + "|" + urlCheck.normalized + "|" + nowIso
      );
      await db.batch([
        db
          .prepare(
            "UPDATE link4_links SET destination_url = ?, edit_count = edit_count + 1, updated_at = ? WHERE domain = ? AND slug = ?"
          )
          .bind(urlCheck.normalized, nowIso, ds.domain, ds.slug),
        db
          .prepare(
            "INSERT INTO link4_worm_audit (event_day, event_type, domain, slug, product_code, actor_hash, payload_sha256, prev_hash, created_at) VALUES (?, 'EDIT', ?, ?, ?, ?, ?, ?, ?)"
          )
          .bind(dayUtc, ds.domain, ds.slug, existing.product_code, actorHash, payloadHash, prevHash, nowIso),
        db
          .prepare(
            "INSERT INTO link4_daily_quota (day_utc, d1_writes_used, d1_reads_used, d1_db_bytes_est, obs_bytes_used, obs_events_used, obs_shed_count, updated_at) VALUES (?, ?, 2, 512, 0, 0, 0, ?) ON CONFLICT(day_utc) DO UPDATE SET d1_writes_used = d1_writes_used + excluded.d1_writes_used, d1_reads_used = d1_reads_used + 2, d1_db_bytes_est = d1_db_bytes_est + 512, updated_at = excluded.updated_at"
          )
          .bind(dayUtc, limits.writesPerEdit, nowIso),
      ]);
      return jsonResponse(
        {
          domain: ds.domain,
          slug: ds.slug,
          destination_url: urlCheck.normalized,
          edit_count: existing.edit_count + 1,
          worm_sha256: payloadHash,
        },
        200
      );
    }

    if (method === "DELETE" && path.startsWith("/api/v1/links/")) {
      const parts = path.slice("/api/v1/links/".length).split("/");
      if (parts.length !== 2) {
        return jsonResponse({ error: "INVALID_LINK_PATH" }, 400);
      }
      const ds = validateDomainAndSlug(parts[0], parts[1]);
      if (!ds.ok) {
        return jsonResponse({ error: ds.reason }, 400);
      }
      const quota = await getDailyQuotaRow(db, dayUtc);
      if (quota.d1_writes_used + limits.writesPerTombstone > limits.d1WritesLock80) {
        return jsonResponse({ error: "D1_LOCK80_WRITE_SHIELD" }, 429);
      }
      const existing = await db
        .prepare("SELECT product_code, status FROM link4_links WHERE domain = ? AND slug = ?")
        .bind(ds.domain, ds.slug)
        .first();
      if (!existing || existing.status !== "active") {
        return jsonResponse({ error: "LINK_NOT_FOUND" }, 404);
      }
      const actorHash = await sha256Hex("admin:" + dayUtc);
      const prevHash = await getLatestWormHash(db);
      const payloadHash = await sha256Hex(
        prevHash + "|TOMBSTONE|" + ds.domain + "|" + ds.slug + "|" + nowIso
      );
      await db.batch([
        db
          .prepare("UPDATE link4_links SET status = 'tombstoned', updated_at = ? WHERE domain = ? AND slug = ?")
          .bind(nowIso, ds.domain, ds.slug),
        db
          .prepare("INSERT INTO link4_tombstones (domain, slug, tombstoned_at, reason) VALUES (?, ?, ?, ?)")
          .bind(ds.domain, ds.slug, nowIso, "ADMIN_TOMBSTONE_NO_REUSE"),
        db
          .prepare(
            "INSERT INTO link4_worm_audit (event_day, event_type, domain, slug, product_code, actor_hash, payload_sha256, prev_hash, created_at) VALUES (?, 'TOMBSTONE', ?, ?, ?, ?, ?, ?, ?)"
          )
          .bind(dayUtc, ds.domain, ds.slug, existing.product_code, actorHash, payloadHash, prevHash, nowIso),
        db
          .prepare(
            "INSERT INTO link4_daily_quota (day_utc, d1_writes_used, d1_reads_used, d1_db_bytes_est, obs_bytes_used, obs_events_used, obs_shed_count, updated_at) VALUES (?, ?, 2, 512, 0, 0, 0, ?) ON CONFLICT(day_utc) DO UPDATE SET d1_writes_used = d1_writes_used + excluded.d1_writes_used, d1_reads_used = d1_reads_used + 2, d1_db_bytes_est = d1_db_bytes_est + 512, updated_at = excluded.updated_at"
          )
          .bind(dayUtc, limits.writesPerTombstone, nowIso),
      ]);
      return new Response(null, { status: 204, headers: SECURITY_HEADERS });
    }
  }

  return jsonResponse({ error: "ROUTE_NOT_FOUND" }, 404);
}

export default {
  async fetch(request, env, _ctx) {
    return handleLink4Request(request, env);
  },
};
