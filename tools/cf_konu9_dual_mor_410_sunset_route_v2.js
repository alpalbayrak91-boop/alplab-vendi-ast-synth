// SPDX-License-Identifier: MIT
// KONU-9 7-SKU Lemon Squeezy 410 BLOCKED_SUNSET + Hardened Dual-MoR v2.0 Cloudflare Worker Route
// Hardened in FLEX-202611301640-D3C51A (Wave 2): Closes double-encoded (/%252e%252e/), split-nibble
// (/%25%32%65%25%32%65/), encoded-slash (%2f/%252f), encoded-control (%00/%2500), malformed-percent,
// pre-WHATWG raw request.url dot-segment collapse, and non-boundary prefix collision in v2.0 fetch handler.
// Fixes 4 live defects in v1 (K9LSMOR2): D1 prototype lookup bypass, D2 INSERT OR IGNORE idempotency split-brain,
// D3 real Paddle-Signature (ts:rawBody) / Polar Standard Webhooks (id.ts.rawBody, dual-key) / Creem / PayTR HMAC + strict ts,
// D4 JSON null/array 500 crash & SQLite request_method CHECK 500 crash.
// KURAL-3 compliant: 0 chr(36), integer micro-USD (1 USD = 1,000,000 uUSD), Strict-CSP3 JSON responses.

import {
  canonicalizeDualMorPathname,
  hasInvisibleOrControlCharsDualMor,
  hasTraversalTokenDualMor,
  isBoundaryPrefixDualMor,
  resolveDualMorD1Binding
} from "./cf_konu9_dual_mor_410_sunset_route.js";

async function getSubtleCrypto() {
  if (globalThis.crypto && globalThis.crypto.subtle) {
    return globalThis.crypto.subtle;
  }
  const nodeCrypto = await import("node:crypto");
  return nodeCrypto.webcrypto.subtle;
}


const MICRO_USD_PER_USD = 1000000;
const WEBHOOK_MAX_SKEW_SEC = 300;

function extractRawUrlPathSliceV2(rawUrl) {
  if (typeof rawUrl !== "string" || rawUrl.length === 0) {
    return "";
  }
  let start = 0;
  const schemeIdx = rawUrl.indexOf("://");
  if (schemeIdx >= 0) {
    const slashIdx = rawUrl.indexOf("/", schemeIdx + 3);
    const qAfterHost = rawUrl.indexOf("?", schemeIdx + 3);
    const hAfterHost = rawUrl.indexOf("#", schemeIdx + 3);
    if (
      slashIdx < 0 ||
      (qAfterHost >= 0 && qAfterHost < slashIdx) ||
      (hAfterHost >= 0 && hAfterHost < slashIdx)
    ) {
      return "/";
    }
    start = slashIdx;
  }
  let end = rawUrl.length;
  const qIdx = rawUrl.indexOf("?", start);
  if (qIdx >= 0 && qIdx < end) {
    end = qIdx;
  }
  const hIdx = rawUrl.indexOf("#", start);
  if (hIdx >= 0 && hIdx < end) {
    end = hIdx;
  }
  return rawUrl.slice(start, end);
}

function hasRawUrlPreWhatwgTraversalV2(rawUrl) {
  const slice = extractRawUrlPathSliceV2(rawUrl);
  if (!slice) {
    return false;
  }
  const check = canonicalizeDualMorPathname(slice);
  return !check.ok;
}

function isStrictUnixTsStr(s) {
  if (typeof s !== "string" || s.length < 10 || s.length > 13) return false;
  if (s.charCodeAt(0) < 49 || s.charCodeAt(0) > 57) return false;
  for (let i = 1; i < s.length; i += 1) {
    const c = s.charCodeAt(i);
    if (c < 48 || c > 57) return false;
  }
  return true;
}

function isStrictHex64(s) {
  if (typeof s !== "string" || s.length !== 64) return false;
  for (let i = 0; i < 64; i += 1) {
    const c = s.charCodeAt(i);
    const ok = (c >= 48 && c <= 57) || (c >= 65 && c <= 70) || (c >= 97 && c <= 102);
    if (!ok) return false;
  }
  return true;
}

function hasOwn(obj, key) {
  return typeof key === "string" && Object.prototype.hasOwnProperty.call(obj, key);
}

const ALLOWED_HTTP_METHODS = Object.freeze(Object.assign(Object.create(null), {
  GET: true,
  POST: true,
  PUT: true,
  PATCH: true,
  DELETE: true,
  HEAD: true,
  OPTIONS: true
}));

const CANONICAL_SKUS = Object.freeze(Object.assign(Object.create(null), {
  "MUH-PRO-EXP":     Object.freeze({ gross_uusd: 149000000, kind: "DIGITAL",  oss_backed: true }),
  "MUH-STR-49":      Object.freeze({ gross_uusd:  49000000, kind: "DIGITAL",  oss_backed: true }),
  "PK2D-ATOLYE-29":  Object.freeze({ gross_uusd:  29000000, kind: "DIGITAL",  oss_backed: true }),
  "ALT-IND-19":      Object.freeze({ gross_uusd:  19000000, kind: "DIGITAL",  oss_backed: false }),
  "TTW-PRO-8":       Object.freeze({ gross_uusd:   8000000, kind: "DIGITAL",  oss_backed: true }),
  "KSK-PORTION-615": Object.freeze({ gross_uusd:   6150000, kind: "PHYSICAL", oss_backed: false }),
  "TLB-YKS-6":       Object.freeze({ gross_uusd:   6000000, kind: "DIGITAL",  oss_backed: false })
}));

const RAIL_FEES = Object.freeze(Object.assign(Object.create(null), {
  "PADDLE_MOR":         Object.freeze({ bps: 500, fixed_uusd: 500000, kind: "MOR_DIGITAL" }),
  "POLAR_STARTER_MOR":  Object.freeze({ bps: 500, fixed_uusd: 500000, kind: "MOR_DIGITAL" }),
  "POLAR_PRO_MOR":      Object.freeze({ bps: 380, fixed_uusd: 400000, kind: "MOR_DIGITAL" }),
  "CREEM_MOR":          Object.freeze({ bps: 390, fixed_uusd: 400000, kind: "MOR_DIGITAL" }),
  "PAYTR_DIRECT_TR":    Object.freeze({ bps: 219, fixed_uusd:      0, kind: "DIRECT_TR"   }),
  "GITHUB_SPONSORS_TR": Object.freeze({ bps:   0, fixed_uusd:      0, kind: "OSS_SPONSOR" })
}));

function normalizeHttpMethod(method) {
  const upper = String(method || "").toUpperCase();
  return hasOwn(ALLOWED_HTTP_METHODS, upper) ? upper : "OTHER";
}

function computeFeeAndNetUusd(grossUusd, railName) {
  if (!Number.isSafeInteger(grossUusd) || grossUusd < 0 || !hasOwn(RAIL_FEES, railName)) {
    return { est_fee_uusd: 0, est_net_uusd: 0 };
  }
  const spec = RAIL_FEES[railName];
  const pctFee = Math.floor((grossUusd * spec.bps + 5000) / 10000);
  const rawFee = pctFee + spec.fixed_uusd;
  const estFee = rawFee > grossUusd ? grossUusd : rawFee;
  const estNet = grossUusd - estFee;
  return { est_fee_uusd: estFee, est_net_uusd: estNet };
}

function evaluateMorRoute(skuId, requestedRail, preBiggMode) {
  if (!hasOwn(CANONICAL_SKUS, skuId)) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_UNSUPPORTED_SKU",
      gross_uusd: 0,
      est_fee_uusd: 0,
      est_net_uusd: 0
    };
  }
  const sku = CANONICAL_SKUS[skuId];
  if (!hasOwn(RAIL_FEES, requestedRail)) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_UNSUPPORTED_RAIL",
      gross_uusd: sku.gross_uusd,
      est_fee_uusd: 0,
      est_net_uusd: sku.gross_uusd
    };
  }
  const rail = RAIL_FEES[requestedRail];
  const feeCalc = computeFeeAndNetUusd(sku.gross_uusd, requestedRail);

  if (rail.kind === "OSS_SPONSOR") {
    if (!sku.oss_backed) {
      return {
        http_status: 422,
        decision_code: "BLOCKED_NON_OSS_SPONSORSHIP",
        gross_uusd: sku.gross_uusd,
        est_fee_uusd: 0,
        est_net_uusd: sku.gross_uusd
      };
    }
    return {
      http_status: 200,
      decision_code: "ALLOW_OSS_SPONSORSHIP_ONLY",
      gross_uusd: sku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  if (sku.kind === "PHYSICAL" && rail.kind === "MOR_DIGITAL") {
    return {
      http_status: 422,
      decision_code: "BLOCKED_PHYSICAL_GOOD_MOR",
      gross_uusd: sku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  if (preBiggMode !== 0) {
    return {
      http_status: 403,
      decision_code: "HOLD_PRE_BIGG_ENTITY_REQUIRED",
      gross_uusd: sku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  if (rail.kind === "DIRECT_TR") {
    return {
      http_status: 200,
      decision_code: "ALLOW_PAYTR_DIRECT",
      gross_uusd: sku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  return {
    http_status: 200,
    decision_code: "ALLOW_MOR_DIGITAL",
    gross_uusd: sku.gross_uusd,
    est_fee_uusd: feeCalc.est_fee_uusd,
    est_net_uusd: feeCalc.est_net_uusd
  };
}

function parseStrictUnixTs(raw) {
  if (typeof raw !== "string" || !isStrictUnixTsStr(raw)) {
    return null;
  }
  const val = Number(raw);
  if (!Number.isSafeInteger(val) || val <= 0) {
    return null;
  }
  return val;
}

function bytesToHex(uint8) {
  return Array.from(uint8).map(function (b) {
    return b.toString(16).padStart(2, "0");
  }).join("");
}

function bytesToBase64(uint8) {
  let bin = "";
  for (let i = 0; i < uint8.length; i += 1) {
    bin += String.fromCharCode(uint8[i]);
  }
  return btoa(bin);
}

function base64ToBytes(b64) {
  try {
    const bin = atob(b64);
    const out = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i += 1) {
      out[i] = bin.charCodeAt(i);
    }
    return out;
  } catch (_err) {
    return null;
  }
}

async function sha256Hex(text) {
  const bytes = new TextEncoder().encode(text);
  const digest = await (await getSubtleCrypto()).digest("SHA-256", bytes);
  return bytesToHex(new Uint8Array(digest));
}

function constantTimeEqualStr(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff = diff | (a.charCodeAt(i) ^ b.charCodeAt(i));
  }
  return diff === 0;
}

async function hmacSha256Raw(keyBytes, message) {
  const key = await (await getSubtleCrypto()).importKey(
    "raw",
    keyBytes,
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"]
  );
  const sig = await (await getSubtleCrypto()).sign("HMAC", key, new TextEncoder().encode(message));
  return new Uint8Array(sig);
}

function parsePaddleSignatureHeader(headerVal) {
  if (typeof headerVal !== "string" || headerVal.length === 0) {
    return null;
  }
  const parts = headerVal.split(";");
  let tsStr = null;
  const h1List = [];
  for (let i = 0; i < parts.length; i += 1) {
    const token = parts[i].trim();
    if (!token) {
      continue;
    }
    const eqIdx = token.indexOf("=");
    if (eqIdx <= 0) {
      return null;
    }
    const k = token.slice(0, eqIdx).trim();
    const v = token.slice(eqIdx + 1).trim();
    if (k === "ts") {
      if (tsStr !== null) {
        return null;
      }
      tsStr = v;
    } else if (k === "h1") {
      if (!isStrictHex64(v)) {
        return null;
      }
      h1List.push(v.toLowerCase());
    }
  }
  const tsSec = parseStrictUnixTs(tsStr);
  if (tsSec === null || h1List.length === 0) {
    return null;
  }
  return { tsStr: tsStr, tsSec: tsSec, h1List: h1List };
}

function parseStandardWebhookV1Signatures(headerVal) {
  if (typeof headerVal !== "string" || headerVal.length === 0) {
    return [];
  }
  const trimmed = headerVal.trim();
  const out = [];
  let cur = "";
  for (let i = 0; i < trimmed.length; i += 1) {
    const c = trimmed.charCodeAt(i);
    if (c === 32 || c === 9 || c === 10 || c === 13) {
      if (cur.startsWith("v1,") && cur.length > 3) {
        out.push(cur.slice(3));
      }
      cur = "";
    } else {
      cur += trimmed.charAt(i);
    }
  }
  if (cur.startsWith("v1,") && cur.length > 3) {
    out.push(cur.slice(3));
  }
  return out;
}

function jsonResponse(payload, status) {
  return new Response(JSON.stringify(payload), {
    status: status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": "no-store",
      "X-Content-Type-Options": "nosniff",
      "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'"
    }
  });
}

async function handleLegacySunsetBlock(request, env, legacyRail, httpStatus, decisionCode, canonicalPath) {
  const url = new URL(request.url);
  const safePath = typeof canonicalPath === "string" && canonicalPath.length > 0 ? canonicalPath : url.pathname;
  const bodyText = (request.method === "GET" || request.method === "HEAD") ? "" : (await request.text());
  const nowIso = new Date().toISOString();
  const clientIp = request.headers.get("CF-Connecting-IP") || "0.0.0.0";
  const clientHash = await sha256Hex("k9-client:" + clientIp);
  const payloadSha = await sha256Hex(bodyText || "");
  const normMethod = normalizeHttpMethod(request.method);
  const blockId = "BLK-" + (await sha256Hex(nowIso + ":" + safePath + ":" + payloadSha)).slice(0, 16).toUpperCase();
  const rawSku = url.searchParams.get("sku_id");
  const skuId = (typeof rawSku === "string" && rawSku.length > 0 && rawSku.length <= 64 && !hasInvisibleOrControlCharsDualMor(rawSku))
    ? rawSku.trim()
    : null;
  const db = resolveDualMorD1Binding(env);

  if (db) {
    await db.prepare(
      "INSERT INTO konu9_mor_sunset_blocks " +
      "(block_id, observed_utc, request_path, request_method, legacy_rail, http_status, decision_code, sku_id, client_hash, payload_sha256) " +
      "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10)"
    ).bind(
      blockId, nowIso, safePath, normMethod,
      legacyRail, httpStatus, decisionCode, skuId, clientHash, payloadSha
    ).run();
  }

  return jsonResponse({
    ok: false,
    block_id: blockId,
    legacy_rail: legacyRail,
    request_method: normMethod,
    decision_code: decisionCode,
    migration_alternatives: ["PADDLE_MOR", "POLAR_STARTER_MOR", "CREEM_MOR", "PAYTR_DIRECT_TR"]
  }, httpStatus);
}

async function handleRouteDecision(request, env) {
  let body;
  try {
    body = await request.json();
  } catch (_err) {
    return jsonResponse({ ok: false, error: "INVALID_JSON" }, 400);
  }
  if (body === null || typeof body !== "object" || Array.isArray(body)) {
    return jsonResponse({ ok: false, error: "INVALID_JSON_OBJECT" }, 400);
  }

  const skuId = typeof body.sku_id === "string" ? body.sku_id : "";
  const requestedRail = typeof body.requested_rail === "string" ? body.requested_rail : "";
  const preBiggMode = body.pre_bigg_mode === 0 ? 0 : 1;
  const idempotencyKey = typeof body.idempotency_key === "string" ? body.idempotency_key.trim() : "";
  if (idempotencyKey.length < 8 || idempotencyKey.length > 128) {
    return jsonResponse({ ok: false, error: "IDEMPOTENCY_KEY_REQUIRED" }, 400);
  }

  const decision = evaluateMorRoute(skuId, requestedRail, preBiggMode);
  const nowIso = new Date().toISOString();
  const receiptMaterial = [
    idempotencyKey, skuId, requestedRail, String(preBiggMode),
    String(decision.http_status), decision.decision_code,
    String(decision.gross_uusd), String(decision.est_fee_uusd), String(decision.est_net_uusd)
  ].join("|");
  const receiptSha = await sha256Hex(receiptMaterial);
  const routeId = "RTE-" + receiptSha.slice(0, 16).toUpperCase();
  const db = resolveDualMorD1Binding(env);

  if (db && hasOwn(CANONICAL_SKUS, skuId) && hasOwn(RAIL_FEES, requestedRail)) {
    const ins = await db.prepare(
      "INSERT OR IGNORE INTO konu9_mor_route_ledger " +
      "(route_id, created_utc, idempotency_key, sku_id, requested_rail, pre_bigg_mode, http_status, decision_code, gross_uusd, est_fee_uusd, est_net_uusd, receipt_sha256) " +
      "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12)"
    ).bind(
      routeId, nowIso, idempotencyKey, skuId, requestedRail, preBiggMode,
      decision.http_status, decision.decision_code,
      decision.gross_uusd, decision.est_fee_uusd, decision.est_net_uusd, receiptSha
    ).run();
    const changes = (ins && ins.meta && typeof ins.meta.changes === "number") ? ins.meta.changes : 0;
    if (changes === 0) {
      const existing = await db.prepare(
        "SELECT route_id, sku_id, requested_rail, pre_bigg_mode, http_status, decision_code, gross_uusd, est_fee_uusd, est_net_uusd, receipt_sha256 " +
        "FROM konu9_mor_route_ledger WHERE idempotency_key = ?1"
      ).bind(idempotencyKey).first();
      if (existing && existing.receipt_sha256 !== receiptSha) {
        const conflictId = "CNF-" + (await sha256Hex(nowIso + ":" + idempotencyKey + ":" + receiptSha)).slice(0, 16).toUpperCase();
        await db.prepare(
          "INSERT INTO konu9_mor_idempotency_conflicts " +
          "(conflict_id, observed_utc, idempotency_key, existing_route_id, existing_receipt_sha256, attempted_sku_id, attempted_rail, attempted_receipt_sha256) " +
          "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8)"
        ).bind(
          conflictId, nowIso, idempotencyKey, existing.route_id, existing.receipt_sha256,
          skuId, requestedRail, receiptSha
        ).run();
        return jsonResponse({
          ok: false,
          error: "IDEMPOTENCY_CONFLICT",
          conflict_id: conflictId,
          existing_route_id: existing.route_id,
          existing_receipt_sha256: existing.receipt_sha256,
          attempted_receipt_sha256: receiptSha
        }, 409);
      }
      if (existing) {
        return jsonResponse({
          ok: existing.http_status === 200,
          idempotent_replay: true,
          route_id: existing.route_id,
          sku_id: existing.sku_id,
          requested_rail: existing.requested_rail,
          pre_bigg_mode: existing.pre_bigg_mode,
          decision_code: existing.decision_code,
          gross_uusd: existing.gross_uusd,
          est_fee_uusd: existing.est_fee_uusd,
          est_net_uusd: existing.est_net_uusd,
          receipt_sha256: existing.receipt_sha256
        }, existing.http_status);
      }
    }
  }

  return jsonResponse({
    ok: decision.http_status === 200,
    idempotent_replay: false,
    route_id: routeId,
    sku_id: skuId,
    requested_rail: requestedRail,
    pre_bigg_mode: preBiggMode,
    decision_code: decision.decision_code,
    gross_uusd: decision.gross_uusd,
    est_fee_uusd: decision.est_fee_uusd,
    est_net_uusd: decision.est_net_uusd,
    receipt_sha256: receiptSha
  }, decision.http_status);
}

async function recordWebhookReplayGuard(env, provider, webhookKey, eventTsSec, bodySha) {
  const db = resolveDualMorD1Binding(env);
  if (!db) {
    return { ok: true };
  }
  const nowIso = new Date().toISOString();
  const res = await db.prepare(
    "INSERT OR IGNORE INTO konu9_mor_webhook_replay_guard " +
    "(webhook_key, provider, event_ts_sec, received_utc, body_sha256) " +
    "VALUES (?1, ?2, ?3, ?4, ?5)"
  ).bind(webhookKey, provider, eventTsSec, nowIso, bodySha).run();
  const changes = (res && res.meta && typeof res.meta.changes === "number") ? res.meta.changes : 0;
  if (changes === 0) {
    return { ok: false, status: 409, error: "REPLAY_DETECTED" };
  }
  return { ok: true };
}

async function handlePaddleWebhook(request, env, nowSecOverride) {
  const rawBody = await request.text();
  const parsed = parsePaddleSignatureHeader(request.headers.get("Paddle-Signature") || "");
  if (!parsed) {
    return jsonResponse({ ok: false, error: "PADDLE_SIGNATURE_MALFORMED" }, 401);
  }
  const nowSec = typeof nowSecOverride === "number" ? nowSecOverride : Math.floor(Date.now() / 1000);
  if (Math.abs(nowSec - parsed.tsSec) > WEBHOOK_MAX_SKEW_SEC) {
    return jsonResponse({ ok: false, error: "WEBHOOK_TIMESTAMP_SKEW" }, 401);
  }
  const secret = env && env.PADDLE_WEBHOOK_SECRET;
  if (!secret) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SECRET_UNCONFIGURED" }, 503);
  }
  const expectedHex = bytesToHex(await hmacSha256Raw(new TextEncoder().encode(secret), parsed.tsStr + ":" + rawBody));
  let matched = false;
  for (let i = 0; i < parsed.h1List.length; i += 1) {
    if (constantTimeEqualStr(parsed.h1List[i], expectedHex)) {
      matched = true;
    }
  }
  if (!matched) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SIGNATURE_INVALID" }, 401);
  }
  const bodySha = await sha256Hex(rawBody);
  const webhookKey = "PADDLE_MOR:" + parsed.tsStr + ":" + bodySha.slice(0, 24);
  const guard = await recordWebhookReplayGuard(env, "PADDLE_MOR", webhookKey, parsed.tsSec, bodySha);
  if (!guard.ok) {
    return jsonResponse({ ok: false, error: guard.error, webhook_key: webhookKey }, guard.status);
  }
  return jsonResponse({ ok: true, provider: "PADDLE_MOR", webhook_key: webhookKey, body_sha256: bodySha }, 200);
}

async function handlePolarWebhook(request, env, nowSecOverride) {
  const rawBody = await request.text();
  const webhookId = (request.headers.get("webhook-id") || "").trim();
  const tsStr = (request.headers.get("webhook-timestamp") || "").trim();
  const sigHeader = request.headers.get("webhook-signature") || "";
  const tsSec = parseStrictUnixTs(tsStr);
  if (!webhookId || tsSec === null) {
    return jsonResponse({ ok: false, error: "POLAR_HEADERS_MALFORMED" }, 401);
  }
  const nowSec = typeof nowSecOverride === "number" ? nowSecOverride : Math.floor(Date.now() / 1000);
  if (Math.abs(nowSec - tsSec) > WEBHOOK_MAX_SKEW_SEC) {
    return jsonResponse({ ok: false, error: "WEBHOOK_TIMESTAMP_SKEW" }, 401);
  }
  const secret = env && env.POLAR_WEBHOOK_SECRET;
  if (!secret) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SECRET_UNCONFIGURED" }, 503);
  }
  const candidates = parseStandardWebhookV1Signatures(sigHeader);
  if (candidates.length === 0) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SIGNATURE_MISSING" }, 401);
  }
  const signedPayload = webhookId + "." + tsStr + "." + rawBody;
  const keyCandidates = [new TextEncoder().encode(secret)];
  if (secret.startsWith("whsec_")) {
    const decoded = base64ToBytes(secret.slice(6));
    if (decoded && decoded.length > 0) {
      keyCandidates.push(decoded);
    }
  }
  let matched = false;
  for (let k = 0; k < keyCandidates.length; k += 1) {
    const expectedB64 = bytesToBase64(await hmacSha256Raw(keyCandidates[k], signedPayload));
    for (let i = 0; i < candidates.length; i += 1) {
      if (constantTimeEqualStr(candidates[i], expectedB64)) {
        matched = true;
      }
    }
  }
  if (!matched) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SIGNATURE_INVALID" }, 401);
  }
  const bodySha = await sha256Hex(rawBody);
  const webhookKey = "POLAR_MOR:" + webhookId;
  const guard = await recordWebhookReplayGuard(env, "POLAR_MOR", webhookKey, tsSec, bodySha);
  if (!guard.ok) {
    return jsonResponse({ ok: false, error: guard.error, webhook_key: webhookKey }, guard.status);
  }
  return jsonResponse({ ok: true, provider: "POLAR_MOR", webhook_key: webhookKey, body_sha256: bodySha }, 200);
}

async function handleCreemWebhook(request, env, nowSecOverride) {
  const rawBody = await request.text();
  const sigHeader = (request.headers.get("creem-signature") || "").trim();
  if (!isStrictHex64(sigHeader)) {
    return jsonResponse({ ok: false, error: "CREEM_SIGNATURE_MALFORMED" }, 401);
  }
  const secret = env && env.CREEM_WEBHOOK_SECRET;
  if (!secret) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SECRET_UNCONFIGURED" }, 503);
  }
  const expectedHex = bytesToHex(await hmacSha256Raw(new TextEncoder().encode(secret), rawBody));
  if (!constantTimeEqualStr(sigHeader.toLowerCase(), expectedHex)) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SIGNATURE_INVALID" }, 401);
  }
  const nowSec = typeof nowSecOverride === "number" ? nowSecOverride : Math.floor(Date.now() / 1000);
  const bodySha = await sha256Hex(rawBody);
  const webhookKey = "CREEM_MOR:" + bodySha.slice(0, 32);
  const guard = await recordWebhookReplayGuard(env, "CREEM_MOR", webhookKey, nowSec, bodySha);
  if (!guard.ok) {
    return jsonResponse({ ok: false, error: guard.error, webhook_key: webhookKey }, guard.status);
  }
  return jsonResponse({ ok: true, provider: "CREEM_MOR", webhook_key: webhookKey, body_sha256: bodySha }, 200);
}

async function handlePaytrWebhook(request, env, nowSecOverride) {
  const rawBody = await request.text();
  const params = new URLSearchParams(rawBody);
  const merchantOid = params.get("merchant_oid") || "";
  const status = params.get("status") || "";
  const totalAmount = params.get("total_amount") || "";
  const hashParam = params.get("hash") || "";
  if (!merchantOid || !status || !totalAmount || !hashParam) {
    return jsonResponse({ ok: false, error: "PAYTR_FIELDS_MISSING" }, 400);
  }
  const merchantKey = env && env.PAYTR_MERCHANT_KEY;
  const merchantSalt = env && env.PAYTR_MERCHANT_SALT;
  if (!merchantKey || !merchantSalt) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SECRET_UNCONFIGURED" }, 503);
  }
  const expectedB64 = bytesToBase64(
    await hmacSha256Raw(new TextEncoder().encode(merchantKey), merchantOid + merchantSalt + status + totalAmount)
  );
  if (!constantTimeEqualStr(hashParam, expectedB64)) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SIGNATURE_INVALID" }, 401);
  }
  const nowSec = typeof nowSecOverride === "number" ? nowSecOverride : Math.floor(Date.now() / 1000);
  const bodySha = await sha256Hex(rawBody);
  const webhookKey = "PAYTR_DIRECT_TR:" + merchantOid + ":" + status;
  const guard = await recordWebhookReplayGuard(env, "PAYTR_DIRECT_TR", webhookKey, nowSec, bodySha);
  if (!guard.ok) {
    return jsonResponse({ ok: false, error: guard.error, webhook_key: webhookKey }, guard.status);
  }
  return new Response("OK", { status: 200, headers: { "Content-Type": "text/plain; charset=utf-8", "Cache-Control": "no-store" } });
}

export default {
  async fetch(request, env) {
    const rawSlice = extractRawUrlPathSliceV2(request && request.url);
    if (rawSlice) {
      const preCheck = canonicalizeDualMorPathname(rawSlice);
      if (!preCheck.ok) {
        return jsonResponse({ ok: false, status: 400, error: preCheck.reason }, 400);
      }
    }
    const url = new URL(request.url);
    const normPath = canonicalizeDualMorPathname(url.pathname);
    if (!normPath.ok) {
      return jsonResponse({ ok: false, status: 400, error: normPath.reason }, 400);
    }
    const path = normPath.canonical;

    if (
      isBoundaryPrefixDualMor(path, "/api/v1/checkout/lemonsqueezy") ||
      isBoundaryPrefixDualMor(path, "/api/v1/webhooks/lemonsqueezy")
    ) {
      return handleLegacySunsetBlock(request, env, "LEMON_SQUEEZY", 410, "BLOCKED_SUNSET", path);
    }
    if (
      isBoundaryPrefixDualMor(path, "/api/v1/checkout/stripe-managed") ||
      isBoundaryPrefixDualMor(path, "/api/v1/webhooks/stripe-managed")
    ) {
      return handleLegacySunsetBlock(request, env, "STRIPE_MANAGED_PAYMENTS", 422, "BLOCKED_GEO_TR", path);
    }
    if (path === "/api/v1/checkout/route" && request.method === "POST") {
      return handleRouteDecision(request, env);
    }
    if (path === "/api/v1/webhooks/paddle" && request.method === "POST") {
      return handlePaddleWebhook(request, env);
    }
    if (path === "/api/v1/webhooks/polar" && request.method === "POST") {
      return handlePolarWebhook(request, env);
    }
    if (path === "/api/v1/webhooks/creem" && request.method === "POST") {
      return handleCreemWebhook(request, env);
    }
    if (path === "/api/v1/webhooks/paytr" && request.method === "POST") {
      return handlePaytrWebhook(request, env);
    }
    return jsonResponse({ ok: false, error: "NOT_FOUND" }, 404);
  }
};

export {
  CANONICAL_SKUS,
  RAIL_FEES,
  MICRO_USD_PER_USD,
  hasOwn,
  extractRawUrlPathSliceV2,
  hasRawUrlPreWhatwgTraversalV2,
  hasTraversalTokenDualMor,
  canonicalizeDualMorPathname,
  isBoundaryPrefixDualMor,
  normalizeHttpMethod,
  parseStrictUnixTs,
  parsePaddleSignatureHeader,
  parseStandardWebhookV1Signatures,
  computeFeeAndNetUusd,
  evaluateMorRoute,
  handleRouteDecision,
  handlePaddleWebhook,
  handlePolarWebhook,
  handleCreemWebhook,
  handlePaytrWebhook,
  handleLegacySunsetBlock
};
