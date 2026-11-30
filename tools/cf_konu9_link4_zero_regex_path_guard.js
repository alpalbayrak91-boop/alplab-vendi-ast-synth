// KONU-9-MIKRO-URUN-KREDI & KONU-4-ONCU-ARGE-VITRIN — Zero-Regex / Zero-chr(36) Cloudflare Worker Guard
// Paket: EYLEM-12641-11301750 | Dayanak: V15-TUR-20261128190015-BED176 & V15-TUR-20261130012613-BB82A1
// KURAL-3 strict: 0 chr(36) characters. Immune to both "chr(36) -> USD" regex anchor corruption,
// "\\x24" double-escaped hex-anchor defects, double-percent "%252e" traversal, and split-nibble "%25%32%65" traversal.

const FORBIDDEN_SLUGS = new Set([
  "__proto__",
  "constructor",
  "prototype",
  "toString",
  "valueOf",
  "hasOwnProperty",
  "health",
  "api",
]);

function isAsciiLowerAlpha(c) {
  return c >= 97 && c <= 122;
}

function isAsciiUpperAlpha(c) {
  return c >= 65 && c <= 90;
}

function isAsciiDigit(c) {
  return c >= 48 && c <= 57;
}

function hexNibbleValue(c) {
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

function hasControlChars(str) {
  for (let i = 0; i < str.length; i += 1) {
    const code = str.charCodeAt(i);
    if (code <= 31 || code === 127) {
      return true;
    }
  }
  return false;
}

export function unfold_pct25_once(raw) {
  const s = String(raw || "").toLowerCase();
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

export function unfold_ascii_hex_pct_once(raw) {
  const s = String(raw || "");
  let out = "";
  let i = 0;
  const n = s.length;
  while (i < n) {
    if (i + 2 < n && s.charCodeAt(i) === 37) {
      const hi = hexNibbleValue(s.charCodeAt(i + 1));
      const lo = hexNibbleValue(s.charCodeAt(i + 2));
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

function hasSinglePassTraversalToken(candidate) {
  return (
    candidate.includes("..") ||
    candidate.includes("%2e") ||
    candidate.includes("%2f..") ||
    candidate.includes("..%2f") ||
    candidate.includes("%5c") ||
    candidate.includes("\\")
  );
}

export function hasTraversalToken(raw) {
  const lower = String(raw || "").toLowerCase();
  if (hasSinglePassTraversalToken(lower)) {
    return true;
  }
  const unfoldedPct25 = unfold_pct25_once(lower);
  if (hasSinglePassTraversalToken(unfoldedPct25)) {
    return true;
  }
  const unfoldedHex = unfold_ascii_hex_pct_once(lower).toLowerCase();
  return hasSinglePassTraversalToken(unfoldedHex);
}

export function normalizePathnameZeroRegex(pathname) {
  if (typeof pathname !== "string") {
    return { ok: false, reason: "PATH_NOT_STRING", normalized: "" };
  }
  if (pathname.length > 2048) {
    return { ok: false, reason: "PATH_TOO_LONG", normalized: "" };
  }
  if (hasControlChars(pathname)) {
    return { ok: false, reason: "PATH_CONTROL_CHARS", normalized: "" };
  }
  if (hasTraversalToken(pathname)) {
    return { ok: false, reason: "PATH_TRAVERSAL_BLOCKED", normalized: "" };
  }
  const rawSegments = pathname.split("/");
  const cleanSegments = [];
  for (let i = 0; i < rawSegments.length; i += 1) {
    const seg = rawSegments[i];
    if (seg.length === 0) {
      continue;
    }
    if (seg === "." || seg === "..") {
      return { ok: false, reason: "PATH_DOT_SEGMENT_BLOCKED", normalized: "" };
    }
    cleanSegments.push(seg);
  }
  return {
    ok: true,
    reason: "OK",
    normalized: cleanSegments.join("/"),
    segments: cleanSegments,
  };
}

export function isValidDomainZeroRegex(domain) {
  if (typeof domain !== "string") {
    return false;
  }
  const d = domain.trim().toLowerCase();
  if (d.length < 3 || d.length > 128) {
    return false;
  }
  const labels = d.split(".");
  if (labels.length < 2) {
    return false;
  }
  for (let i = 0; i < labels.length; i += 1) {
    const label = labels[i];
    if (label.length < 1 || label.length > 63) {
      return false;
    }
    if (label.charCodeAt(0) === 45 || label.charCodeAt(label.length - 1) === 45) {
      return false;
    }
    for (let j = 0; j < label.length; j += 1) {
      const c = label.charCodeAt(j);
      if (!isAsciiLowerAlpha(c) && !isAsciiDigit(c) && c !== 45) {
        return false;
      }
    }
  }
  return true;
}

export function isValidSlugZeroRegex(slug) {
  if (typeof slug !== "string") {
    return false;
  }
  if (slug.length < 1 || slug.length > 64) {
    return false;
  }
  if (FORBIDDEN_SLUGS.has(slug)) {
    return false;
  }
  for (let i = 0; i < slug.length; i += 1) {
    const c = slug.charCodeAt(i);
    if (
      !isAsciiLowerAlpha(c) &&
      !isAsciiUpperAlpha(c) &&
      !isAsciiDigit(c) &&
      c !== 95 &&
      c !== 45
    ) {
      return false;
    }
  }
  return true;
}

export function parseIpv4ZeroRegex(hostname) {
  const parts = hostname.split(".");
  if (parts.length !== 4) {
    return null;
  }
  const octets = [];
  for (let i = 0; i < 4; i += 1) {
    const p = parts[i];
    if (p.length < 1 || p.length > 3) {
      return null;
    }
    for (let j = 0; j < p.length; j += 1) {
      if (!isAsciiDigit(p.charCodeAt(j))) {
        return null;
      }
    }
    const n = Number(p);
    if (!Number.isInteger(n) || n < 0 || n > 255) {
      return null;
    }
    octets.push(n);
  }
  return octets;
}

export function isPrivateOrBlockedHostZeroRegex(hostname) {
  const h = String(hostname || "").toLowerCase().trim();
  if (!h) {
    return true;
  }
  if (
    h === "localhost" ||
    h === "0.0.0.0" ||
    h === "::1" ||
    h === "[::1]" ||
    h.endsWith(".localhost") ||
    h.endsWith(".local") ||
    h.endsWith(".internal")
  ) {
    return true;
  }
  if (h.startsWith("[") || h.includes(":")) {
    const clean6 = h.startsWith("[") && h.endsWith("]") ? h.slice(1, -1) : h;
    if (
      clean6 === "::1" ||
      clean6 === "::" ||
      clean6.startsWith("fc") ||
      clean6.startsWith("fd") ||
      clean6.startsWith("fe8") ||
      clean6.startsWith("fe9") ||
      clean6.startsWith("fea") ||
      clean6.startsWith("feb") ||
      clean6.startsWith("::ffff:")
    ) {
      return true;
    }
  }
  const octets = parseIpv4ZeroRegex(h);
  if (octets !== null) {
    const a = octets[0];
    const b = octets[1];
    if (a === 0 || a === 10 || a === 127) {
      return true;
    }
    if (a === 169 && b === 254) {
      return true;
    }
    if (a === 172 && b >= 16 && b <= 31) {
      return true;
    }
    if (a === 192 && b === 168) {
      return true;
    }
    if (a === 100 && b >= 64 && b <= 127) {
      return true;
    }
  }
  return false;
}

export function legacyBrokenUsdRegexStrip(pathname) {
  return String(pathname).replace(/^\/+|\/+ USD /g, "");
}

export function legacyBrokenX24SlugTest(slug) {
  const broken = new RegExp("^[a-zA-Z0-9_-]{1,64}\\x24");
  return broken.test(String(slug));
}

export function legacyBrokenX24Ipv4Match(host) {
  const broken = new RegExp("^(\\d{1,3})\\.(\\d{1,3})\\.(\\d{1,3})\\.(\\d{1,3})\\x24");
  return broken.exec(String(host)) !== null;
}
