// SPDX-License-Identifier: MIT

async function getSubtleCrypto() {
  if (globalThis.crypto && globalThis.crypto.subtle) {
    return globalThis.crypto.subtle;
  }
  const nodeCrypto = await import("node:crypto");
  return nodeCrypto.webcrypto.subtle;
}

// KONU-9 7-SKU Lemon Squeezy 410 BLOCKED_SUNSET + Dual-MoR (Paddle/Polar/Creem/PayTR) Cloudflare Worker Route
// Hardened in FLEX-202611301640-D3C51A: Zero-Regex multi-pass %25 + split-nibble RFC 3986 traversal guard,
// encoded control-char & malformed-% rejection, segment-boundary sunset matching, and unified D1 binding.
// KURAL-3 compliant: 0 chr(36), integer micro-USD (1 USD = 1,000,000 uUSD), Strict-CSP3 JSON responses
// Pairs with: tools/cf_konu9_dual_mor_410_d1_migration.sql, tools/cf_konu9_dual_mor_410_d1_migration_v2.sql
// Wired into: tools/cf_konu9_4saas_checkout_breaker_v26_45_strict_hex_chrn4_worker.js (EYLEM-2438 + FLEX-D3C51A)
// Cross-findings: BLG-63619F21, BLG-11485CF9, BLG-C4091DFA, BLG-BF595DAC, V15-TUR-20261130164320-9F22C3

const MICRO_USD_PER_USD = 1000000;
const WEBHOOK_MAX_SKEW_SEC = 300;

const CANONICAL_SKUS = Object.freeze({
  "MUH-PRO-EXP":     { gross_uusd: 149000000, kind: "DIGITAL",  oss_backed: true },
  "MUH-STR-49":      { gross_uusd:  49000000, kind: "DIGITAL",  oss_backed: true },
  "PK2D-ATOLYE-29":  { gross_uusd:  29000000, kind: "DIGITAL",  oss_backed: true },
  "ALT-IND-19":      { gross_uusd:  19000000, kind: "DIGITAL",  oss_backed: false },
  "TTW-PRO-8":       { gross_uusd:   8000000, kind: "DIGITAL",  oss_backed: true },
  "KSK-PORTION-615": { gross_uusd:   6150000, kind: "PHYSICAL", oss_backed: false },
  "TLB-YKS-6":       { gross_uusd:   6000000, kind: "DIGITAL",  oss_backed: false }
});

const RAIL_FEES = Object.freeze({
  "PADDLE_MOR":         { bps: 500, fixed_uusd: 500000, kind: "MOR_DIGITAL" },
  "POLAR_STARTER_MOR":  { bps: 500, fixed_uusd: 500000, kind: "MOR_DIGITAL" },
  "POLAR_PRO_MOR":      { bps: 380, fixed_uusd: 400000, kind: "MOR_DIGITAL" },
  "CREEM_MOR":          { bps: 390, fixed_uusd: 400000, kind: "MOR_DIGITAL" },
  "PAYTR_DIRECT_TR":    { bps: 219, fixed_uusd:      0, kind: "DIRECT_TR"   },
  "GITHUB_SPONSORS_TR": { bps:   0, fixed_uusd:      0, kind: "OSS_SPONSOR" }
});

// Null-prototype hardened registries used by evaluateDualMorRoute & computeOrderFeeUusd (v26.45 bridge)
const CANONICAL_SKUS_DUAL_MOR = Object.freeze(Object.assign(Object.create(null), {
  "MUH-PRO-EXP":     Object.freeze({ gross_uusd: 149000000, kind: "DIGITAL",  oss_backed: true }),
  "MUH-STR-49":      Object.freeze({ gross_uusd:  49000000, kind: "DIGITAL",  oss_backed: true }),
  "PK2D-ATOLYE-29":  Object.freeze({ gross_uusd:  29000000, kind: "DIGITAL",  oss_backed: true }),
  "ALT-IND-19":      Object.freeze({ gross_uusd:  19000000, kind: "DIGITAL",  oss_backed: false }),
  "TTW-PRO-8":       Object.freeze({ gross_uusd:   8000000, kind: "DIGITAL",  oss_backed: true }),
  "KSK-PORTION-615": Object.freeze({ gross_uusd:   6150000, kind: "PHYSICAL", oss_backed: false }),
  "TLB-YKS-6":       Object.freeze({ gross_uusd:   6000000, kind: "DIGITAL",  oss_backed: false })
}));

const RAIL_FEES_DUAL_MOR = Object.freeze(Object.assign(Object.create(null), {
  "PADDLE_MOR":         Object.freeze({ bps: 500, fixed_uusd: 500000, kind: "MOR_DIGITAL" }),
  "POLAR_STARTER_MOR":  Object.freeze({ bps: 500, fixed_uusd: 500000, kind: "MOR_DIGITAL" }),
  "POLAR_PRO_MOR":      Object.freeze({ bps: 380, fixed_uusd: 400000, kind: "MOR_DIGITAL" }),
  "CREEM_MOR":          Object.freeze({ bps: 390, fixed_uusd: 400000, kind: "MOR_DIGITAL" }),
  "PAYTR_DIRECT_TR":    Object.freeze({ bps: 219, fixed_uusd:      0, kind: "DIRECT_TR"   }),
  "GITHUB_SPONSORS_TR": Object.freeze({ bps:   0, fixed_uusd:      0, kind: "OSS_SPONSOR" })
}));

const ALLOWED_HTTP_METHODS_DUAL_MOR = Object.freeze(Object.assign(Object.create(null), {
  GET: true,
  POST: true,
  PUT: true,
  PATCH: true,
  DELETE: true,
  HEAD: true,
  OPTIONS: true
}));

function hasOwnDualMor(obj, key) {
  return typeof key === "string" && Object.prototype.hasOwnProperty.call(obj, key);
}

function hexNibbleDualMor(c) {
  if (c >= 48 && c <= 57) {
    return c - 48;
  }
  if (c >= 65 && c <= 70) {
    return c - 55;
  }
  if (c >= 97 && c <= 102) {
    return c - 87;
  }
  return -1;
}

function asciiLowerDualMor(str) {
  const s = String(str || "");
  let out = "";
  for (let i = 0; i < s.length; i += 1) {
    const c = s.charCodeAt(i);
    if (c >= 65 && c <= 90) {
      out += String.fromCharCode(c + 32);
    } else {
      out += s.charAt(i);
    }
  }
  return out;
}

function hasInvisibleOrControlCharsDualMor(raw) {
  if (typeof raw !== "string") {
    return false;
  }
  for (let i = 0; i < raw.length; i += 1) {
    const c = raw.charCodeAt(i);
    if (
      c <= 31 || c === 127 || c === 160 || c === 173 || c === 1564 ||
      (c >= 8203 && c <= 8207) || (c >= 8232 && c <= 8238) ||
      c === 8288 || (c >= 8294 && c <= 8297) || c === 65279
    ) {
      return true;
    }
  }
  return false;
}

function hasMalformedPercentDualMor(raw) {
  if (typeof raw !== "string") {
    return true;
  }
  const n = raw.length;
  for (let i = 0; i < n; i += 1) {
    if (raw.charCodeAt(i) === 37) {
      if (i + 2 >= n) {
        return true;
      }
      if (hexNibbleDualMor(raw.charCodeAt(i + 1)) < 0 || hexNibbleDualMor(raw.charCodeAt(i + 2)) < 0) {
        return true;
      }
      i += 2;
    }
  }
  return false;
}

function unfoldPct25OnceDualMor(raw) {
  const s = asciiLowerDualMor(raw);
  let out = "";
  let i = 0;
  const n = s.length;
  while (i < n) {
    if (
      i + 2 < n &&
      s.charCodeAt(i) === 37 &&
      s.charCodeAt(i + 1) === 50 &&
      s.charCodeAt(i + 2) === 53
    ) {
      out += "%";
      i += 3;
    } else {
      out += s.charAt(i);
      i += 1;
    }
  }
  return out;
}

function unfoldAsciiHexPctOnceDualMor(raw) {
  const s = String(raw || "");
  let out = "";
  let i = 0;
  const n = s.length;
  while (i < n) {
    if (i + 2 < n && s.charCodeAt(i) === 37) {
      const hi = hexNibbleDualMor(s.charCodeAt(i + 1));
      const lo = hexNibbleDualMor(s.charCodeAt(i + 2));
      if (hi >= 0 && lo >= 0) {
        const byteVal = hi * 16 + lo;
        if (byteVal <= 127) {
          out += String.fromCharCode(byteVal);
          i += 3;
          continue;
        }
      }
    }
    out += s.charAt(i);
    i += 1;
  }
  return out;
}

function hasSinglePassTraversalDualMor(lowerCandidate) {
  return (
    lowerCandidate.includes("..") ||
    lowerCandidate.includes("%2e") ||
    lowerCandidate.includes("%2f") ||
    lowerCandidate.includes("%5c") ||
    lowerCandidate.includes("\\")
  );
}

function hasDotSegmentDualMor(str) {
  const parts = str.split("/");
  for (let i = 0; i < parts.length; i += 1) {
    const seg = parts[i];
    if (seg === "." || seg === "..") {
      return true;
    }
  }
  return false;
}

function hasTraversalTokenDualMor(raw) {
  const low = asciiLowerDualMor(raw);
  if (hasSinglePassTraversalDualMor(low) || hasDotSegmentDualMor(low)) {
    return true;
  }
  const pct25 = unfoldPct25OnceDualMor(low);
  if (hasSinglePassTraversalDualMor(pct25) || hasDotSegmentDualMor(pct25)) {
    return true;
  }
  const hex1 = asciiLowerDualMor(unfoldAsciiHexPctOnceDualMor(low));
  return hasSinglePassTraversalDualMor(hex1) || hasDotSegmentDualMor(hex1);
}

function canonicalizeDualMorPathname(rawPathname) {
  if (
    typeof rawPathname !== "string" ||
    rawPathname.length === 0 ||
    rawPathname.length > 2048 ||
    rawPathname.charCodeAt(0) !== 47
  ) {
    return { ok: false, status: 400, reason: "PATH_INVALID_OR_TOO_LONG", canonical: "" };
  }
  if (hasInvisibleOrControlCharsDualMor(rawPathname)) {
    return { ok: false, status: 400, reason: "PATH_CONTROL_CHARS", canonical: "" };
  }
  if (hasMalformedPercentDualMor(rawPathname)) {
    return { ok: false, status: 400, reason: "PATH_MALFORMED_PERCENT_ENCODING", canonical: "" };
  }
  let cur = rawPathname;
  for (let step = 0; step < 4; step += 1) {
    if (hasInvisibleOrControlCharsDualMor(cur)) {
      return { ok: false, status: 400, reason: "PATH_CONTROL_CHARS", canonical: "" };
    }
    const low = asciiLowerDualMor(cur);
    const pct25 = unfoldPct25OnceDualMor(low);
    if (
      hasSinglePassTraversalDualMor(low) ||
      hasDotSegmentDualMor(low) ||
      hasSinglePassTraversalDualMor(pct25) ||
      hasDotSegmentDualMor(pct25)
    ) {
      return { ok: false, status: 400, reason: "PATH_TRAVERSAL_BLOCKED", canonical: "" };
    }
    if (step === 3 && low.includes("%25")) {
      return { ok: false, status: 400, reason: "PATH_TRAVERSAL_BLOCKED", canonical: "" };
    }
    cur = unfoldAsciiHexPctOnceDualMor(cur);
  }
  if (hasInvisibleOrControlCharsDualMor(cur)) {
    return { ok: false, status: 400, reason: "PATH_CONTROL_CHARS", canonical: "" };
  }
  const finalLow = asciiLowerDualMor(cur);
  if (hasSinglePassTraversalDualMor(finalLow) || hasDotSegmentDualMor(finalLow)) {
    return { ok: false, status: 400, reason: "PATH_TRAVERSAL_BLOCKED", canonical: "" };
  }
  let collapsed = "";
  let prevSlash = false;
  for (let i = 0; i < finalLow.length; i += 1) {
    const ch = finalLow.charCodeAt(i);
    if (ch === 47) {
      if (!prevSlash) {
        collapsed += "/";
        prevSlash = true;
      }
    } else {
      collapsed += finalLow.charAt(i);
      prevSlash = false;
    }
  }
  if (collapsed.length === 0) {
    collapsed = "/";
  }
  let end = collapsed.length;
  while (end > 1 && collapsed.charCodeAt(end - 1) === 47) {
    end -= 1;
  }
  const canonical = collapsed.slice(0, end);
  if (hasDotSegmentDualMor(canonical)) {
    return { ok: false, status: 400, reason: "PATH_TRAVERSAL_BLOCKED", canonical: "" };
  }
  return { ok: true, status: 200, reason: "OK", canonical: canonical };
}

function isBoundaryPrefixDualMor(canonicalPath, prefix) {
  return canonicalPath === prefix || canonicalPath.startsWith(prefix + "/");
}

function normalizeLegacyRailSlug(rawRail) {
  if (typeof rawRail !== "string") {
    return "";
  }
  const low = rawRail.trim().toLowerCase();
  let out = "";
  for (let i = 0; i < low.length; i += 1) {
    const c = low.charCodeAt(i);
    if ((c >= 97 && c <= 122) || (c >= 48 && c <= 57)) {
      out += low[i];
    }
  }
  return out;
}

function normalizeHttpMethodDualMor(method) {
  const upper = String(method || "").toUpperCase();
  return hasOwnDualMor(ALLOWED_HTTP_METHODS_DUAL_MOR, upper) ? upper : "OTHER";
}

function resolveDualMorD1Binding(env) {
  if (!env || typeof env !== "object") {
    return null;
  }
  if (env.K9_LEDGER_DB && typeof env.K9_LEDGER_DB.prepare === "function") {
    return env.K9_LEDGER_DB;
  }
  if (env.KONU9_D1 && typeof env.KONU9_D1.prepare === "function") {
    return env.KONU9_D1;
  }
  return null;
}

function computeOrderFeeUusd(grossUusd, railName) {
  if (!Number.isSafeInteger(grossUusd) || grossUusd < 0) {
    return { gross_uusd: 0, est_fee_uusd: 0, est_net_uusd: 0 };
  }
  if (!hasOwnDualMor(RAIL_FEES_DUAL_MOR, railName)) {
    return { gross_uusd: grossUusd, est_fee_uusd: 0, est_net_uusd: grossUusd };
  }
  const spec = RAIL_FEES_DUAL_MOR[railName];
  const pctFee = Math.floor((grossUusd * spec.bps + 5000) / 10000);
  const rawFee = pctFee + spec.fixed_uusd;
  const estFee = rawFee > grossUusd ? grossUusd : rawFee;
  const estNet = grossUusd - estFee;
  return {
    gross_uusd: grossUusd,
    est_fee_uusd: estFee,
    est_net_uusd: estNet
  };
}

function evaluateDualMorRoute(skuId, requestedRail, preBiggMode) {
  if (
    (typeof skuId === "string" && hasInvisibleOrControlCharsDualMor(skuId)) ||
    (typeof requestedRail === "string" && hasInvisibleOrControlCharsDualMor(requestedRail))
  ) {
    return {
      http_status: 400,
      decision_code: "BLOCKED_CONTROL_CHAR",
      gross_uusd: 0,
      est_fee_uusd: 0,
      est_net_uusd: 0
    };
  }

  const knownSku = hasOwnDualMor(CANONICAL_SKUS_DUAL_MOR, skuId) ? CANONICAL_SKUS_DUAL_MOR[skuId] : null;
  const knownGross = knownSku ? knownSku.gross_uusd : 0;
  const normRail = normalizeLegacyRailSlug(requestedRail);

  if (
    normRail === "lemonsqueezy" ||
    normRail === "lemonsqueezymor" ||
    normRail === "lsmor"
  ) {
    return {
      http_status: 410,
      decision_code: "BLOCKED_SUNSET",
      legacy_rail: "LEMON_SQUEEZY",
      gross_uusd: knownGross,
      est_fee_uusd: 0,
      est_net_uusd: 0
    };
  }

  if (
    normRail === "stripemanaged" ||
    normRail === "stripemanagedpayments" ||
    normRail === "stripemor"
  ) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_GEO_TR",
      legacy_rail: "STRIPE_MANAGED_PAYMENTS",
      gross_uusd: knownGross,
      est_fee_uusd: 0,
      est_net_uusd: 0
    };
  }

  if (!knownSku) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_UNSUPPORTED_SKU",
      gross_uusd: 0,
      est_fee_uusd: 0,
      est_net_uusd: 0
    };
  }

  if (!hasOwnDualMor(RAIL_FEES_DUAL_MOR, requestedRail)) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_UNSUPPORTED_RAIL",
      gross_uusd: knownSku.gross_uusd,
      est_fee_uusd: 0,
      est_net_uusd: knownSku.gross_uusd
    };
  }

  const rail = RAIL_FEES_DUAL_MOR[requestedRail];
  const feeCalc = computeOrderFeeUusd(knownSku.gross_uusd, requestedRail);

  if (rail.kind === "OSS_SPONSOR") {
    if (!knownSku.oss_backed) {
      return {
        http_status: 422,
        decision_code: "BLOCKED_NON_OSS_SPONSORSHIP",
        gross_uusd: knownSku.gross_uusd,
        est_fee_uusd: 0,
        est_net_uusd: knownSku.gross_uusd
      };
    }
    return {
      http_status: 200,
      decision_code: "ALLOW_OSS_SPONSORSHIP_ONLY",
      gross_uusd: knownSku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  if (knownSku.kind === "PHYSICAL" && rail.kind === "MOR_DIGITAL") {
    return {
      http_status: 422,
      decision_code: "BLOCKED_PHYSICAL_GOOD_MOR",
      gross_uusd: knownSku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  if (preBiggMode !== 0) {
    return {
      http_status: 403,
      decision_code: "HOLD_PRE_BIGG_ENTITY_REQUIRED",
      gross_uusd: knownSku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  if (rail.kind === "DIRECT_TR") {
    return {
      http_status: 200,
      decision_code: "ALLOW_PAYTR_DIRECT",
      gross_uusd: knownSku.gross_uusd,
      est_fee_uusd: feeCalc.est_fee_uusd,
      est_net_uusd: feeCalc.est_net_uusd
    };
  }

  return {
    http_status: 200,
    decision_code: "ALLOW_MOR_DIGITAL",
    recommended_mor_rail: knownSku.gross_uusd >= 29000000 ? "PADDLE_MOR" : "POLAR_STARTER_MOR",
    gross_uusd: knownSku.gross_uusd,
    est_fee_uusd: feeCalc.est_fee_uusd,
    est_net_uusd: feeCalc.est_net_uusd
  };
}

function computeFeeAndNetUusd(grossUusd, railName) {
  const spec = RAIL_FEES[railName];
  if (!spec) {
    return { est_fee_uusd: 0, est_net_uusd: grossUusd };
  }
  const pctFee = Math.floor((grossUusd * spec.bps + 5000) / 10000);
  const rawFee = pctFee + spec.fixed_uusd;
  const estFee = rawFee > grossUusd ? grossUusd : rawFee;
  const estNet = grossUusd - estFee;
  return { est_fee_uusd: estFee, est_net_uusd: estNet };
}

function evaluateMorRoute(skuId, requestedRail, preBiggMode) {
  const sku = hasOwnDualMor(CANONICAL_SKUS, skuId) ? CANONICAL_SKUS[skuId] : null;
  if (!sku) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_UNSUPPORTED_RAIL",
      gross_uusd: 0,
      est_fee_uusd: 0,
      est_net_uusd: 0
    };
  }
  const rail = hasOwnDualMor(RAIL_FEES, requestedRail) ? RAIL_FEES[requestedRail] : null;
  if (!rail) {
    return {
      http_status: 422,
      decision_code: "BLOCKED_UNSUPPORTED_RAIL",
      gross_uusd: sku.gross_uusd,
      est_fee_uusd: 0,
      est_net_uusd: sku.gross_uusd
    };
  }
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

  if (preBiggMode === 1) {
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

async function sha256Hex(text) {
  const bytes = new TextEncoder().encode(text);
  const digest = await (await getSubtleCrypto()).digest("SHA-256", bytes);
  const arr = Array.from(new Uint8Array(digest));
  return arr.map(function (b) { return b.toString(16).padStart(2, "0"); }).join("");
}

function constantTimeEqualHex(a, b) {
  if (typeof a !== "string" || typeof b !== "string" || a.length !== b.length) {
    return false;
  }
  let diff = 0;
  for (let i = 0; i < a.length; i += 1) {
    diff = diff | (a.charCodeAt(i) ^ b.charCodeAt(i));
  }
  return diff === 0;
}

async function hmacSha256Hex(secret, message) {
  const enc = new TextEncoder();
  const key = await (await getSubtleCrypto()).importKey(
    "raw",
    enc.encode(secret),
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"]
  );
  const sig = await (await getSubtleCrypto()).sign("HMAC", key, enc.encode(message));
  const arr = Array.from(new Uint8Array(sig));
  return arr.map(function (b) { return b.toString(16).padStart(2, "0"); }).join("");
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
  const blockId = "BLK-" + (await sha256Hex(nowIso + ":" + safePath + ":" + payloadSha)).slice(0, 16).toUpperCase();
  const rawSku = url.searchParams.get("sku_id");
  const skuId = (typeof rawSku === "string" && rawSku.length > 0 && rawSku.length <= 64 && !hasInvisibleOrControlCharsDualMor(rawSku))
    ? rawSku.trim()
    : null;
  const normMethod = normalizeHttpMethodDualMor(request.method);
  const d1 = resolveDualMorD1Binding(env);

  if (d1) {
    await d1.prepare(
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
  if (!body || typeof body !== "object" || Array.isArray(body)) {
    return jsonResponse({ ok: false, error: "INVALID_JSON_OBJECT" }, 400);
  }

  const skuId = String(body.sku_id || "");
  const requestedRail = String(body.requested_rail || "");
  const preBiggMode = body.pre_bigg_mode === 0 ? 0 : 1;
  const idempotencyKey = String(body.idempotency_key || "");
  if (!idempotencyKey || idempotencyKey.length < 8) {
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
  const d1 = resolveDualMorD1Binding(env);

  if (d1 && hasOwnDualMor(CANONICAL_SKUS, skuId) && hasOwnDualMor(RAIL_FEES, requestedRail)) {
    await d1.prepare(
      "INSERT OR IGNORE INTO konu9_mor_route_ledger " +
      "(route_id, created_utc, idempotency_key, sku_id, requested_rail, pre_bigg_mode, http_status, decision_code, gross_uusd, est_fee_uusd, est_net_uusd, receipt_sha256) " +
      "VALUES (?1, ?2, ?3, ?4, ?5, ?6, ?7, ?8, ?9, ?10, ?11, ?12)"
    ).bind(
      routeId, nowIso, idempotencyKey, skuId, requestedRail, preBiggMode,
      decision.http_status, decision.decision_code,
      decision.gross_uusd, decision.est_fee_uusd, decision.est_net_uusd, receiptSha
    ).run();
  }

  return jsonResponse({
    ok: decision.http_status === 200,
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

async function handleMorWebhook(request, env, provider) {
  const rawBody = await request.text();
  const tsHeader = request.headers.get("X-Konu9-Webhook-Ts") || "";
  const sigHeader = request.headers.get("X-Konu9-Webhook-Sig") || "";
  const eventTsSec = Number.parseInt(tsHeader, 10);
  const nowSec = Math.floor(Date.now() / 1000);

  if (!Number.isFinite(eventTsSec) || eventTsSec <= 0 || Math.abs(nowSec - eventTsSec) > WEBHOOK_MAX_SKEW_SEC) {
    return jsonResponse({ ok: false, error: "WEBHOOK_TIMESTAMP_SKEW" }, 401);
  }

  const secret = provider === "PADDLE_MOR" ? (env && env.PADDLE_WEBHOOK_SECRET) : (env && env.POLAR_WEBHOOK_SECRET);
  if (!secret) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SECRET_UNCONFIGURED" }, 503);
  }

  const expectedSig = await hmacSha256Hex(secret, String(eventTsSec) + "." + rawBody);
  if (!constantTimeEqualHex(sigHeader.toLowerCase(), expectedSig.toLowerCase())) {
    return jsonResponse({ ok: false, error: "WEBHOOK_SIGNATURE_INVALID" }, 401);
  }

  const bodySha = await sha256Hex(rawBody);
  const webhookKey = provider + ":" + String(eventTsSec) + ":" + bodySha.slice(0, 24);
  const nowIso = new Date().toISOString();
  const d1 = resolveDualMorD1Binding(env);

  if (d1) {
    const res = await d1.prepare(
      "INSERT OR IGNORE INTO konu9_mor_webhook_replay_guard " +
      "(webhook_key, provider, event_ts_sec, received_utc, body_sha256) " +
      "VALUES (?1, ?2, ?3, ?4, ?5)"
    ).bind(webhookKey, provider, eventTsSec, nowIso, bodySha).run();
    const changes = (res && res.meta && typeof res.meta.changes === "number") ? res.meta.changes : 0;
    if (changes === 0) {
      return jsonResponse({ ok: false, error: "REPLAY_DETECTED", webhook_key: webhookKey }, 409);
    }
  }

  return jsonResponse({ ok: true, provider: provider, webhook_key: webhookKey, body_sha256: bodySha }, 200);
}

function extractRawUrlPathSliceV1(rawUrl) {
  if (typeof rawUrl !== "string" || rawUrl.length === 0) return "";
  let start = 0;
  const schemeIdx = rawUrl.indexOf("://");
  if (schemeIdx >= 0) {
    const slashAfterHost = rawUrl.indexOf("/", schemeIdx + 3);
    if (slashAfterHost < 0) return "/";
    start = slashAfterHost;
  }
  let end = rawUrl.length;
  for (let i = start; i < rawUrl.length; i += 1) {
    const code = rawUrl.charCodeAt(i);
    if (code === 0x3f || code === 0x23) {
      end = i;
      break;
    }
  }
  return rawUrl.slice(start, end) || "/";
}

export default {
  async fetch(request, env) {
    const rawSlice = extractRawUrlPathSliceV1(request && request.url);
    if (rawSlice) {
      const preCheck = canonicalizeDualMorPathname(rawSlice);
      if (!preCheck.ok) {
        return jsonResponse({ ok: false, error: preCheck.reason }, 400);
      }
    }
    const url = new URL(request.url);
    const normPath = canonicalizeDualMorPathname(url.pathname);
    if (!normPath.ok) {
      return jsonResponse({ ok: false, error: normPath.reason }, 400);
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
      return handleMorWebhook(request, env, "PADDLE_MOR");
    }
    if (path === "/api/v1/webhooks/polar" && request.method === "POST") {
      return handleMorWebhook(request, env, "POLAR_MOR");
    }
    return jsonResponse({ ok: false, error: "NOT_FOUND" }, 404);
  }
};

export {
  CANONICAL_SKUS,
  RAIL_FEES,
  CANONICAL_SKUS_DUAL_MOR,
  RAIL_FEES_DUAL_MOR,
  MICRO_USD_PER_USD,
  hasOwnDualMor,
  hasInvisibleOrControlCharsDualMor,
  unfoldPct25OnceDualMor,
  unfoldAsciiHexPctOnceDualMor,
  hasTraversalTokenDualMor,
  canonicalizeDualMorPathname,
  isBoundaryPrefixDualMor,
  normalizeLegacyRailSlug,
  normalizeHttpMethodDualMor,
  resolveDualMorD1Binding,
  computeOrderFeeUusd,
  evaluateDualMorRoute,
  computeFeeAndNetUusd,
  evaluateMorRoute
};
