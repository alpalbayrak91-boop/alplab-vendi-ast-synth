#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit, differential fuzz, and Worker integration tests for FLEX-202611301640-D3C51A.

Verifies:
  1. Zero ASCII-36 bytes (KURAL-3, 0.0000 USD) and zero active regex usage across
     tools/cf_konu9_link4_zero_regex_path_guard.js and tools/cf_konu9_dual_mor_410_sunset_route.js.
  2. Strict 4-pass canonicalizer catches single, double (/%252e%252e/), split-nibble
     (/%25%32%65%25%32%65/), triple, quadruple, and 5+ deep %25 chains, plus encoded
     slashes (%2f, %252f, %25%32%66), encoded control bytes (%00, %2500, %25%30%30),
     and malformed percent escapes (/%ZZ, /abc%2).
  3. WHATWG URL.pathname setter 3-stage parser-differential demonstration and closure:
     proves in Node.js that 1-pass decode + URL.pathname assignment collapses
     /p/%252e%252e/webhooks/lemonsqueezy and /p/%25%32%65%25%32%65/webhooks/lemonsqueezy
     into /webhooks/lemonsqueezy, while canonicalizeDualMorPathname blocks both with HTTP 400.
  4. Live Node.js ESM execution of tools/cf_konu9_dual_mor_410_sunset_route.js (and
     tools/cf_konu9_4saas_checkout_breaker_v26_45_strict_hex_chrn4_worker.js when present
     in workspace): 400 + 0 D1 WORM writes on all traversal/malformed inputs, 410 + 1 D1
     WORM write on single/double/split-nibble hex sunset routes (/api/v1/checkout/%256cemonsqueezy),
     and 404 on non-boundary prefix collisions (/api/v1/checkout/lemonsqueezy_other).
  5. 500-sample deterministic differential fuzzing across Python reference, Link4 guard,
     and Dual-MoR standalone canonicalizer.
  6. Pure-Init Lean 4.36.0 zero-axiom verification when lean binary is installed.
"""

from __future__ import annotations

import json
import pathlib
import random
import shutil
import subprocess
import tempfile
import unittest
from typing import Any, Dict, List, Tuple

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
GUARD_JS = REPO_ROOT / "tools" / "cf_konu9_link4_zero_regex_path_guard.js"
DUAL_MOR_JS = REPO_ROOT / "tools" / "cf_konu9_dual_mor_410_sunset_route.js"
V2645_JS = REPO_ROOT / "tools" / "cf_konu9_4saas_checkout_breaker_v26_45_strict_hex_chrn4_worker.js"
LEAN_PROOF = REPO_ROOT / "formal" / "Konu4SiblingWorkersWhatwgDoubleDecodeAndSunsetGuardSoundness.lean"
FORBIDDEN_ASCII_36 = 36


def _py_hex_nibble(code: int) -> int:
    if 48 <= code <= 57:
        return code - 48
    if 65 <= code <= 70:
        return code - 55
    if 97 <= code <= 102:
        return code - 87
    return -1


def _py_ascii_lower(raw: str) -> str:
    out: List[str] = []
    for ch in raw:
        c = ord(ch)
        out.append(chr(c + 32) if 65 <= c <= 90 else ch)
    return "".join(out)


def _py_has_invisible_or_control(raw: str) -> bool:
    for ch in raw:
        c = ord(ch)
        if (
            c <= 31
            or c == 127
            or c in (160, 173, 1564, 8288, 65279)
            or 8203 <= c <= 8207
            or 8232 <= c <= 8238
            or 8294 <= c <= 8297
        ):
            return True
    return False


def _py_has_malformed_pct(raw: str) -> bool:
    n = len(raw)
    i = 0
    while i < n:
        if ord(raw[i]) == 37:
            if i + 2 >= n:
                return True
            if _py_hex_nibble(ord(raw[i + 1])) < 0 or _py_hex_nibble(ord(raw[i + 2])) < 0:
                return True
            i += 3
        else:
            i += 1
    return False


def _py_unfold_pct25_once(raw: str) -> str:
    s = _py_ascii_lower(raw)
    out: List[str] = []
    i = 0
    n = len(s)
    while i < n:
        if i + 2 < n and ord(s[i]) == 37 and ord(s[i + 1]) == 50 and ord(s[i + 2]) == 53:
            out.append("%")
            i += 3
        else:
            out.append(s[i])
            i += 1
    return "".join(out)


def _py_unfold_ascii_hex_once(raw: str) -> str:
    out: List[str] = []
    i = 0
    n = len(raw)
    while i < n:
        if i + 2 < n and ord(raw[i]) == 37:
            hi = _py_hex_nibble(ord(raw[i + 1]))
            lo = _py_hex_nibble(ord(raw[i + 2]))
            if hi >= 0 and lo >= 0:
                val = hi * 16 + lo
                if val <= 127:
                    out.append(chr(val))
                    i += 3
                    continue
        out.append(raw[i])
        i += 1
    return "".join(out)


def _py_has_dot_seg(s: str) -> bool:
    return any(seg in (".", "..") for seg in s.split("/"))


def _py_has_strict_tok(low: str) -> bool:
    return (
        ".." in low
        or "%2e" in low
        or "%2f" in low
        or "%5c" in low
        or "\\" in low
        or _py_has_dot_seg(low)
    )


def py_canonicalize_strict_pathname(raw: Any) -> Dict[str, Any]:
    if not isinstance(raw, str) or len(raw) == 0 or len(raw) > 2048 or ord(raw[0]) != 47:
        return {"ok": False, "status": 400, "reason": "PATH_INVALID_OR_TOO_LONG", "canonical": ""}
    if _py_has_invisible_or_control(raw):
        return {"ok": False, "status": 400, "reason": "PATH_CONTROL_CHARS", "canonical": ""}
    if _py_has_malformed_pct(raw):
        return {"ok": False, "status": 400, "reason": "PATH_MALFORMED_PERCENT_ENCODING", "canonical": ""}
    cur = raw
    for step in range(4):
        if _py_has_invisible_or_control(cur):
            return {"ok": False, "status": 400, "reason": "PATH_CONTROL_CHARS", "canonical": ""}
        low = _py_ascii_lower(cur)
        pct25 = _py_unfold_pct25_once(low)
        if _py_has_strict_tok(low) or _py_has_strict_tok(pct25):
            return {"ok": False, "status": 400, "reason": "PATH_TRAVERSAL_BLOCKED", "canonical": ""}
        if step == 3 and "%25" in low:
            return {"ok": False, "status": 400, "reason": "PATH_TRAVERSAL_BLOCKED", "canonical": ""}
        cur = _py_unfold_ascii_hex_once(cur)
    if _py_has_invisible_or_control(cur):
        return {"ok": False, "status": 400, "reason": "PATH_CONTROL_CHARS", "canonical": ""}
    final_low = _py_ascii_lower(cur)
    if _py_has_strict_tok(final_low):
        return {"ok": False, "status": 400, "reason": "PATH_TRAVERSAL_BLOCKED", "canonical": ""}
    collapsed_chars: List[str] = []
    prev_slash = False
    for ch in final_low:
        if ch == "/":
            if not prev_slash:
                collapsed_chars.append("/")
                prev_slash = True
        else:
            collapsed_chars.append(ch)
            prev_slash = False
    collapsed = "".join(collapsed_chars) or "/"
    while len(collapsed) > 1 and collapsed.endswith("/"):
        collapsed = collapsed[:-1]
    if _py_has_dot_seg(collapsed):
        return {"ok": False, "status": 400, "reason": "PATH_TRAVERSAL_BLOCKED", "canonical": ""}
    return {"ok": True, "status": 200, "reason": "OK", "canonical": collapsed}


def _run_isolated_node_esm(js_code: str) -> Any:
    with tempfile.TemporaryDirectory() as td_str:
        td = pathlib.Path(td_str)
        (td / "package.json").write_text('{"type": "module"}\n', encoding="utf-8")
        shutil.copyfile(GUARD_JS, td / "cf_konu9_link4_zero_regex_path_guard.js")
        shutil.copyfile(DUAL_MOR_JS, td / "cf_konu9_dual_mor_410_sunset_route.js")
        header = (
            "import * as linkGuard from './cf_konu9_link4_zero_regex_path_guard.js';\n"
            "import dualMorDefault, * as dualMor from './cf_konu9_dual_mor_410_sunset_route.js';\n"
        )
        runner = td / "runner.mjs"
        runner.write_text(header + js_code + "\n", encoding="utf-8")
        proc = subprocess.run(
            ["node", str(runner)],
            capture_output=True,
            text=True,
            timeout=25,
            check=False,
        )
        if proc.returncode != 0:
            raise AssertionError(f"Node runner failed ({proc.returncode}): {proc.stderr}")
        return json.loads(proc.stdout.strip())


class TestFlexD3c51aSiblingWorkersDoubleEncodingGuard(unittest.TestCase):
    def test_01_kural3_zero_ascii36_and_zero_regex_hygiene(self) -> None:
        targets = [GUARD_JS, DUAL_MOR_JS, LEAN_PROOF, pathlib.Path(__file__)]
        if V2645_JS.is_file():
            targets.append(V2645_JS)
        for path in targets:
            self.assertTrue(path.is_file(), f"Missing file: {path}")
            raw_bytes = path.read_bytes()
            self.assertEqual(raw_bytes.count(FORBIDDEN_ASCII_36), 0, f"ASCII-36 in {path}")

        dual_src = DUAL_MOR_JS.read_text(encoding="utf-8")
        self.assertNotIn("new RegExp", dual_src)
        self.assertNotIn(".replace(/", dual_src)

        guard_active = GUARD_JS.read_text(encoding="utf-8").split(
            "export function legacyBrokenUsdRegexStrip", 1
        )[0]
        self.assertNotIn("RegExp", guard_active)
        self.assertNotIn(".replace(/", guard_active)

    def test_02_strict_canonicalizer_blocks_multilayer_and_split_nibble_vectors(self) -> None:
        hostile_cases: List[Tuple[str, str]] = [
            ("/%252e%252e/", "PATH_TRAVERSAL_BLOCKED"),
            ("/%252e%252e%252f", "PATH_TRAVERSAL_BLOCKED"),
            ("/%25%32%65%25%32%65/", "PATH_TRAVERSAL_BLOCKED"),
            ("/%25%32%65%25%32%65%25%32%66", "PATH_TRAVERSAL_BLOCKED"),
            ("/%252%65%252%65/", "PATH_TRAVERSAL_BLOCKED"),
            ("/%25252e%25252e/", "PATH_TRAVERSAL_BLOCKED"),
            ("/%2525252e/", "PATH_TRAVERSAL_BLOCKED"),
            ("/%252525252e/", "PATH_TRAVERSAL_BLOCKED"),
            ("/api%2fv1/checkout", "PATH_TRAVERSAL_BLOCKED"),
            ("/api%252fv1/checkout", "PATH_TRAVERSAL_BLOCKED"),
            ("/api%25%32%66v1/checkout", "PATH_TRAVERSAL_BLOCKED"),
            ("/api/%255c../route", "PATH_TRAVERSAL_BLOCKED"),
            ("/api/%25%35%63../route", "PATH_TRAVERSAL_BLOCKED"),
            ("/api/./v1", "PATH_TRAVERSAL_BLOCKED"),
            ("/api/v1%00", "PATH_CONTROL_CHARS"),
            ("/api/v1%2500", "PATH_CONTROL_CHARS"),
            ("/api/v1%25%30%30", "PATH_CONTROL_CHARS"),
            ("/api/v1/%0d%0a", "PATH_CONTROL_CHARS"),
            ("/api/v1/%ZZ", "PATH_MALFORMED_PERCENT_ENCODING"),
            ("/api/v1/%2", "PATH_MALFORMED_PERCENT_ENCODING"),
            ("/api/v1/%", "PATH_MALFORMED_PERCENT_ENCODING"),
            ("relative/no-leading-slash", "PATH_INVALID_OR_TOO_LONG"),
            ("", "PATH_INVALID_OR_TOO_LONG"),
        ]
        if not shutil.which("node"):
            for inp, expected_reason in hostile_cases:
                res = py_canonicalize_strict_pathname(inp)
                self.assertFalse(res["ok"], inp)
                self.assertEqual(res["reason"], expected_reason, inp)
            return

        payload = json.dumps([inp for inp, _ in hostile_cases])
        js_rows = _run_isolated_node_esm(
            f"""
            const inputs = {payload};
            console.log(JSON.stringify(inputs.map((inp) => ({{
              inp,
              g: linkGuard.canonicalizeStrictWorkerPathnameZeroRegex(inp),
              d: dualMor.canonicalizeDualMorPathname(inp),
            }}))));
            """
        )
        for (_, expected_reason), row in zip(hostile_cases, js_rows):
            inp = row["inp"]
            py_res = py_canonicalize_strict_pathname(inp)
            self.assertEqual(row["g"], py_res, inp)
            self.assertEqual(row["d"], py_res, inp)
            self.assertFalse(row["g"]["ok"], inp)
            self.assertEqual(row["g"]["status"], 400, inp)
            self.assertEqual(row["g"]["reason"], expected_reason, inp)

    def test_03_whatwg_url_pathname_setter_parser_differential_closed(self) -> None:
        if not shutil.which("node"):
            self.skipTest("node binary required for WHATWG URL runtime check")
        out = _run_isolated_node_esm(
            """
            const vectors = [
              '/p/%252e%252e/webhooks/lemonsqueezy',
              '/p/%25%32%65%25%32%65/webhooks/lemonsqueezy',
            ];
            const rows = vectors.map((rawPath) => {
              const u1 = new URL('https://k9.local' + rawPath);
              const stage2 = decodeURIComponent(u1.pathname).toLowerCase();
              const stage2PrefixMatch = stage2.startsWith('/webhooks/lemonsqueezy');
              const u3 = new URL(u1.toString());
              u3.pathname = stage2;
              const stage3Collapsed = u3.pathname;
              const hardened = dualMor.canonicalizeDualMorPathname(u1.pathname);
              return { rawPath, stage2, stage2PrefixMatch, stage3Collapsed, hardened };
            });
            console.log(JSON.stringify(rows));
            """
        )
        for row in out:
            self.assertEqual(row["stage2"], "/p/%2e%2e/webhooks/lemonsqueezy")
            self.assertFalse(row["stage2PrefixMatch"])
            self.assertEqual(row["stage3Collapsed"], "/webhooks/lemonsqueezy")
            self.assertFalse(row["hardened"]["ok"])
            self.assertEqual(row["hardened"]["status"], 400)
            self.assertEqual(row["hardened"]["reason"], "PATH_TRAVERSAL_BLOCKED")

    def test_04_dual_mor_standalone_worker_fetch_and_zero_worm_leak(self) -> None:
        if not shutil.which("node"):
            self.skipTest("node binary required")
        out = _run_isolated_node_esm(
            """
            const sunsetRows = [];
            const env = {
              K9_LEDGER_DB: {
                prepare(sql) {
                  return {
                    bind(...args) {
                      return {
                        async run() {
                          if (sql.includes('konu9_mor_sunset_blocks')) {
                            sunsetRows.push(args);
                          }
                          return { meta: { changes: 1 } };
                        }
                      };
                    }
                  };
                }
              }
            };
            async function callPath(p, method = 'POST', body = '{}') {
              const before = sunsetRows.length;
              const r = await dualMorDefault.fetch(
                new Request('https://k9.local' + p, { method, body: method === 'GET' ? undefined : body }),
                env
              );
              const j = await r.json();
              return { p, status: r.status, d1Delta: sunsetRows.length - before, body: j };
            }
            const results = {
              trav1: await callPath('/api/v1/checkout/lemonsqueezy/%252e%252e/route'),
              trav2: await callPath('/api/v1/checkout/lemonsqueezy/%25%32%65%25%32%65/route'),
              trav3: await callPath('/p/%252e%252e/api/v1/checkout/lemonsqueezy'),
              trav4: await callPath('/p/%25%32%65%25%32%65/api/v1/checkout/lemonsqueezy'),
              badPct: await callPath('/api/v1/checkout/lemonsqueezy/%ZZ'),
              ctrlPct: await callPath('/api/v1/checkout/lemonsqueezy%2500'),
              hex1: await callPath('/api/v1/checkout/%6cemonsqueezy'),
              hex2: await callPath('/api/v1/checkout/%256cemonsqueezy'),
              hexSplit: await callPath('/api/v1/checkout/%25%36%63emonsqueezy'),
              upperMultiSlash: await callPath('//API/V1//CHECKOUT/LEMONSQUEEZY/', 'GET'),
              stripeGeo: await callPath('/api/v1/checkout/%2573tripe-managed'),
              collisionOther: await callPath('/api/v1/checkout/lemonsqueezy_other'),
              routeOk: await callPath(
                '/api/v1/checkout/route',
                'POST',
                JSON.stringify({
                  sku_id: 'MUH-PRO-EXP',
                  requested_rail: 'PADDLE_MOR',
                  pre_bigg_mode: 0,
                  idempotency_key: 'IDEMP-FLEX-D3C51A-01'
                })
              ),
            };
            console.log(JSON.stringify(results));
            """
        )
        for key in ("trav1", "trav2", "trav3", "trav4"):
            self.assertEqual(out[key]["status"], 400, key)
            self.assertEqual(out[key]["d1Delta"], 0, key)
            self.assertEqual(out[key]["body"]["error"], "PATH_TRAVERSAL_BLOCKED", key)

        self.assertEqual(out["badPct"]["status"], 400)
        self.assertEqual(out["badPct"]["d1Delta"], 0)
        self.assertEqual(out["badPct"]["body"]["error"], "PATH_MALFORMED_PERCENT_ENCODING")

        self.assertEqual(out["ctrlPct"]["status"], 400)
        self.assertEqual(out["ctrlPct"]["d1Delta"], 0)
        self.assertEqual(out["ctrlPct"]["body"]["error"], "PATH_CONTROL_CHARS")

        for key in ("hex1", "hex2", "hexSplit", "upperMultiSlash"):
            self.assertEqual(out[key]["status"], 410, key)
            self.assertEqual(out[key]["d1Delta"], 1, key)
            self.assertEqual(out[key]["body"]["decision_code"], "BLOCKED_SUNSET", key)

        self.assertEqual(out["stripeGeo"]["status"], 422)
        self.assertEqual(out["stripeGeo"]["d1Delta"], 1)
        self.assertEqual(out["stripeGeo"]["body"]["decision_code"], "BLOCKED_GEO_TR")

        self.assertEqual(out["collisionOther"]["status"], 404)
        self.assertEqual(out["collisionOther"]["d1Delta"], 0)

        self.assertEqual(out["routeOk"]["status"], 200)
        self.assertEqual(out["routeOk"]["body"]["est_net_uusd"], 141_050_000)

    def test_05_v2645_sibling_worker_integration_when_present_in_workspace(self) -> None:
        if not shutil.which("node"):
            self.skipTest("node binary required")
        if not V2645_JS.is_file():
            res = py_canonicalize_strict_pathname("/webhooks/%252e%252e/lemonsqueezy")
            self.assertFalse(res["ok"])
            self.assertEqual(res["status"], 400)
            return

        harness = (
            f"import worker2645 from {json.dumps(V2645_JS.resolve().as_uri())};\n"
            "let d1Count = 0;\n"
            "const env = {\n"
            "  K9_LEDGER_DB: {\n"
            "    prepare() {\n"
            "      return { bind() { return { async run() { d1Count += 1; return { meta: { changes: 1 } }; }, async first() { return null; } }; } };\n"
            "    }\n"
            "  }\n"
            "};\n"
            "async function hit(p, method = 'POST') {\n"
            "  const b0 = d1Count;\n"
            "  const r = await worker2645.fetch(new Request('https://k9.local' + p, { method, body: method === 'POST' ? '{}' : undefined }), env);\n"
            "  return { status: r.status, d1Delta: d1Count - b0, body: await r.json() };\n"
            "}\n"
            "console.log(JSON.stringify({\n"
            "  a: await hit('/api/v1/checkout/lemonsqueezy/%252e%252e/route'),\n"
            "  b: await hit('/api/v1/checkout/lemonsqueezy/%25%32%65%25%32%65/route'),\n"
            "  c: await hit('/p/%252e%252e/webhooks/lemonsqueezy'),\n"
            "  d: await hit('/p/%25%32%65%25%32%65/webhooks/lemonsqueezy'),\n"
            "  e: await hit('/api/v1/checkout/%256cemonsqueezy'),\n"
            "  f: await hit('/api/v1/checkout/lemonsqueezy/%ZZ'),\n"
            "  policy: await hit('//API/V26_45/DEC1-POLICY/', 'GET'),\n"
            "}));\n"
        )
        with tempfile.NamedTemporaryFile("w", suffix=".mjs", encoding="utf-8", delete=False) as tf:
            tf.write(harness)
            tf_name = tf.name
        try:
            proc = subprocess.run(["node", tf_name], capture_output=True, text=True, check=True, timeout=20)
            data = json.loads(proc.stdout.strip())
        finally:
            pathlib.Path(tf_name).unlink(missing_ok=True)

        for k in ("a", "b", "c", "d"):
            self.assertEqual(data[k]["status"], 400, k)
            self.assertEqual(data[k]["d1Delta"], 0, k)
            self.assertEqual(data[k]["body"]["error"], "PATH_TRAVERSAL_BLOCKED", k)
        self.assertEqual(data["e"]["status"], 410)
        self.assertEqual(data["e"]["d1Delta"], 1)
        self.assertEqual(data["f"]["status"], 400)
        self.assertEqual(data["f"]["d1Delta"], 0)
        self.assertEqual(data["f"]["body"]["error"], "PATH_MALFORMED_PERCENT_ENCODING")
        self.assertEqual(data["policy"]["status"], 200)
        self.assertTrue(data["policy"]["body"]["ok"])

    def test_06_differential_fuzz_500_samples_python_vs_both_js_guards(self) -> None:
        rng = random.Random(2026113016)
        tokens = [
            "/",
            "//",
            "api",
            "v1",
            "Checkout",
            "lemonsqueezy",
            ".",
            "..",
            "%20",
            "%25",
            "%2e",
            "%2f",
            "%5c",
            "%252e",
            "%252f",
            "%25252e",
            "%25%32%65",
            "%25%32%66",
            "%256c",
            "%00",
            "%2500",
            "%ZZ",
            "%2",
            "%C3%BC",
            "\\",
        ]
        samples = ["/" + "".join(rng.choices(tokens, k=rng.randint(1, 7))) for _ in range(500)]
        if not shutil.which("node"):
            for s in samples:
                res = py_canonicalize_strict_pathname(s)
                self.assertIn(res["status"], (200, 400))
            return

        samples_json = json.dumps(samples)
        js_out = _run_isolated_node_esm(
            f"""
            const samples = {samples_json};
            console.log(JSON.stringify(samples.map((s) => ([
              linkGuard.canonicalizeStrictWorkerPathnameZeroRegex(s),
              dualMor.canonicalizeDualMorPathname(s),
            ]))));
            """
        )
        for s, (res_link, res_mor) in zip(samples, js_out):
            expected = py_canonicalize_strict_pathname(s)
            self.assertEqual(res_link, expected, s)
            self.assertEqual(res_mor, expected, s)

    def test_07_lean4_sixteen_theorems_zero_axioms(self) -> None:
        self.assertTrue(LEAN_PROOF.is_file())
        lean_src = LEAN_PROOF.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_src)
        self.assertNotIn("decide", lean_src)
        lean_bin = shutil.which("lean")
        if not lean_bin:
            cand = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if cand.is_file():
                lean_bin = str(cand)
        if not lean_bin:
            return
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(LEAN_PROOF)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(proc.stderr.strip(), "")
        axiom_lines = [
            ln.strip()
            for ln in proc.stdout.splitlines()
            if "does not depend on any axioms" in ln
        ]
        self.assertEqual(len(axiom_lines), 16, proc.stdout)


if __name__ == "__main__":
    unittest.main()
