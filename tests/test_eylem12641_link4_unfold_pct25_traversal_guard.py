#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and differential tests for EYLEM-12641-11301750 (unfold_pct25_once & hasTraversalToken).

Verifies tools/cf_konu9_link4_zero_regex_path_guard.js catches double-percent-encoded
traversal vectors (/%252e%252e/, /%252e%252e%252f) and split-nibble RFC 3986 payloads
(/%25%32%65%25%32%65/) with zero false positives, zero RegExp in active guards, and
zero ASCII-36 bytes (0.0000 USD).
"""

from __future__ import annotations

import json
import pathlib
import random
import shutil
import subprocess
import tempfile
import unittest
from typing import Any, Dict, List

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
GUARD_JS_PATH = REPO_ROOT / "tools" / "cf_konu9_link4_zero_regex_path_guard.js"
ROUTER_JS_PATH = REPO_ROOT / "tools" / "cf_konu9_link4_dec1obs_router_worker.js"
ASCII_FORBIDDEN_36 = 36


def _py_hex_nibble(code: int) -> int:
    if 48 <= code <= 57:
        return code - 48
    if 65 <= code <= 70:
        return code - 55
    if 97 <= code <= 102:
        return code - 87
    return -1


def py_unfold_pct25_once(raw: str) -> str:
    s = (raw or "").lower()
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


def py_unfold_ascii_hex_pct_once(raw: str) -> str:
    s = raw or ""
    out: List[str] = []
    i = 0
    n = len(s)
    while i < n:
        if i + 2 < n and ord(s[i]) == 37:
            hi = _py_hex_nibble(ord(s[i + 1]))
            lo = _py_hex_nibble(ord(s[i + 2]))
            if hi >= 0 and lo >= 0:
                val = hi * 16 + lo
                if val <= 127:
                    out.append(chr(val))
                    i += 3
                    continue
        out.append(s[i])
        i += 1
    return "".join(out)


def py_has_single_pass_traversal(candidate: str) -> bool:
    return (
        ".." in candidate
        or "%2e" in candidate
        or "%2f.." in candidate
        or "..%2f" in candidate
        or "%5c" in candidate
        or "\\" in candidate
    )


def py_has_traversal_token(raw: str) -> bool:
    lower = (raw or "").lower()
    if py_has_single_pass_traversal(lower):
        return True
    if py_has_single_pass_traversal(py_unfold_pct25_once(lower)):
        return True
    return py_has_single_pass_traversal(py_unfold_ascii_hex_pct_once(lower).lower())


def _run_node_esm(js_body: str, include_router: bool = False) -> Any:
    with tempfile.TemporaryDirectory() as tmpdir:
        td = pathlib.Path(tmpdir)
        (td / "package.json").write_text('{"type": "module"}\n', encoding="utf-8")
        shutil.copyfile(GUARD_JS_PATH, td / "cf_konu9_link4_zero_regex_path_guard.js")
        imports = [
            "import * as guard from './cf_konu9_link4_zero_regex_path_guard.js';",
        ]
        if include_router and ROUTER_JS_PATH.is_file():
            shutil.copyfile(ROUTER_JS_PATH, td / "cf_konu9_link4_dec1obs_router_worker.js")
            imports.append(
                "import * as routerMod from './cf_konu9_link4_dec1obs_router_worker.js';"
            )
        runner = td / "runner.mjs"
        runner.write_text("\n".join(imports) + "\n" + js_body + "\n", encoding="utf-8")
        proc = subprocess.run(
            ["node", str(runner)],
            capture_output=True,
            text=True,
            timeout=20,
            check=False,
        )
        if proc.returncode != 0:
            raise AssertionError(f"Node ESM runner failed ({proc.returncode}): {proc.stderr}")
        return json.loads(proc.stdout.strip())


class TestEylem12641Link4UnfoldPct25TraversalGuard(unittest.TestCase):
    def test_01_kural3_zero_ascii36_and_active_zero_regex(self) -> None:
        self.assertTrue(GUARD_JS_PATH.is_file(), f"Missing {GUARD_JS_PATH}")
        guard_bytes = GUARD_JS_PATH.read_bytes()
        test_bytes = pathlib.Path(__file__).read_bytes()
        self.assertEqual(guard_bytes.count(ASCII_FORBIDDEN_36), 0)
        self.assertEqual(test_bytes.count(ASCII_FORBIDDEN_36), 0)

        guard_src = guard_bytes.decode("utf-8")
        active_prefix = guard_src.split("export function legacyBrokenUsdRegexStrip", 1)[0]
        self.assertNotIn("RegExp", active_prefix)
        self.assertNotIn(".replace(/", active_prefix)
        self.assertIn("export function unfold_pct25_once", active_prefix)
        self.assertIn("export function hasTraversalToken", active_prefix)

    def test_02_unfold_pct25_once_direct_vectors_and_boundaries(self) -> None:
        data = _run_node_esm(
            """
            console.log(JSON.stringify({
              v1: guard.unfold_pct25_once('/%252e%252e/'),
              v2: guard.unfold_pct25_once('/%252e%252e%252f'),
              v3: guard.unfold_pct25_once('/%252E%252E%252F'),
              triple: guard.unfold_pct25_once('/%25252e%25252e/'),
              tail1: guard.unfold_pct25_once('/abc%'),
              tail2: guard.unfold_pct25_once('/abc%2'),
              tail3: guard.unfold_pct25_once('/abc%25'),
              empty: guard.unfold_pct25_once(''),
              nullish: guard.unfold_pct25_once(null),
            }));
            """
        )
        self.assertEqual(data["v1"], "/%2e%2e/")
        self.assertEqual(data["v2"], "/%2e%2e%2f")
        self.assertEqual(data["v3"], "/%2e%2e%2f")
        self.assertEqual(data["triple"], "/%252e%252e/")
        self.assertEqual(data["tail1"], "/abc%")
        self.assertEqual(data["tail2"], "/abc%2")
        self.assertEqual(data["tail3"], "/abc%")
        self.assertEqual(data["empty"], "")
        self.assertEqual(data["nullish"], "")

    def test_03_double_encoded_pct252e_and_pct252f_caught_as_traversal(self) -> None:
        vectors = [
            "/%252e%252e/",
            "/%252e%252e%252f",
            "/%252E%252E/",
            "/%252E%252e%252F",
            "/r/go.alplab.tr/%252e%252e/admin",
            "/r/go.alplab.tr/%252e%252e%252fsecret",
            "/.%252e/etc/passwd",
            "/%252e./etc/passwd",
            "/%252f..",
            "/..%252f",
            "/%255c..",
        ]
        payload_json = json.dumps(vectors)
        results: List[Dict[str, Any]] = _run_node_esm(
            f"""
            const vectors = {payload_json};
            console.log(JSON.stringify(vectors.map((v) => ({{
              input: v,
              tok: guard.hasTraversalToken(v),
              norm: guard.normalizePathnameZeroRegex(v),
            }}))));
            """
        )
        for item in results:
            inp = item["input"]
            self.assertTrue(item["tok"], f"hasTraversalToken missed {inp}")
            self.assertFalse(item["norm"]["ok"], f"normalizePathnameZeroRegex allowed {inp}")
            self.assertEqual(item["norm"]["reason"], "PATH_TRAVERSAL_BLOCKED", inp)
            self.assertEqual(item["norm"]["normalized"], "", inp)

    def test_04_split_nibble_rfc3986_double_encoding_caught(self) -> None:
        data = _run_node_esm(
            """
            const splitVecs = [
              '/%25%32%65%25%32%65/',
              '/%25%32%65%25%32%65%25%32%66',
              '/%252%65%252%65/',
              '/%25%32%45%25%32%45/',
            ];
            console.log(JSON.stringify({
              pct25OnlyOnSplit: guard.unfold_pct25_once(splitVecs[0]),
              hexOnceOnSplit: guard.unfold_ascii_hex_pct_once(splitVecs[0]),
              checks: splitVecs.map((v) => ({
                input: v,
                tok: guard.hasTraversalToken(v),
                norm: guard.normalizePathnameZeroRegex(v),
              })),
            }));
            """
        )
        self.assertEqual(data["pct25OnlyOnSplit"], "/%%32%65%%32%65/")
        self.assertEqual(data["hexOnceOnSplit"], "/%2e%2e/")
        for chk in data["checks"]:
            self.assertTrue(chk["tok"], chk["input"])
            self.assertFalse(chk["norm"]["ok"], chk["input"])
            self.assertEqual(chk["norm"]["reason"], "PATH_TRAVERSAL_BLOCKED", chk["input"])

    def test_05_benign_percent_and_utf8_paths_preserved_zero_false_positive(self) -> None:
        benign = [
            ("/", ""),
            ("/go/demo/", "go/demo"),
            ("///r//go.alplab.tr/muhur_demo/", "r/go.alplab.tr/muhur_demo"),
            ("/v1.0/docs", "v1.0/docs"),
            ("/go/100%25-indirim", "go/100%25-indirim"),
            ("/tr/fiyat%20listesi", "tr/fiyat%20listesi"),
            ("/tr/m%C3%BCh%C3%BCr", "tr/m%C3%BCh%C3%BCr"),
            ("/2026-11/rapor", "2026-11/rapor"),
        ]
        payload_json = json.dumps(benign)
        data = _run_node_esm(
            f"""
            const pairs = {payload_json};
            console.log(JSON.stringify({{
              benign: pairs.map(([p, exp]) => ({{
                p,
                exp,
                tok: guard.hasTraversalToken(p),
                norm: guard.normalizePathnameZeroRegex(p),
              }})),
              dotSeg: guard.normalizePathnameZeroRegex('/go/./dot'),
            }}));
            """
        )
        for row in data["benign"]:
            self.assertFalse(row["tok"], row["p"])
            self.assertTrue(row["norm"]["ok"], row["p"])
            self.assertEqual(row["norm"]["normalized"], row["exp"], row["p"])
        self.assertFalse(data["dotSeg"]["ok"])
        self.assertEqual(data["dotSeg"]["reason"], "PATH_DOT_SEGMENT_BLOCKED")

    def test_06_deterministic_differential_fuzz_js_vs_python_reference(self) -> None:
        rng = random.Random(12641)
        alphabet = [
            "/",
            "a",
            "b",
            ".",
            "..",
            "-",
            "_",
            "%20",
            "%25",
            "%2e",
            "%2E",
            "%2f",
            "%252e",
            "%252E",
            "%252f",
            "%25%32%65",
            "%5c",
            "%255c",
            "%C3%BC",
            "\\",
        ]
        samples = ["/" + "".join(rng.choices(alphabet, k=rng.randint(1, 8))) for _ in range(400)]
        samples_json = json.dumps(samples)
        js_out = _run_node_esm(
            f"""
            const samples = {samples_json};
            console.log(JSON.stringify(samples.map((s) => [
              guard.unfold_pct25_once(s),
              guard.unfold_ascii_hex_pct_once(s),
              guard.hasTraversalToken(s),
            ])));
            """
        )
        for s, (u25, uhex, tok) in zip(samples, js_out):
            self.assertEqual(u25, py_unfold_pct25_once(s), s)
            self.assertEqual(uhex, py_unfold_ascii_hex_pct_once(s), s)
            self.assertEqual(tok, py_has_traversal_token(s), s)

    def test_07_router_worker_end_to_end_http400_on_double_encoded_traversal(self) -> None:
        if not ROUTER_JS_PATH.is_file():
            return
        data = _run_node_esm(
            """
            const mockDb = {
              prepare: () => ({ bind: () => ({ first: async () => null }) }),
              batch: async () => [],
            };
            const env = { LINK4_DB: mockDb };
            const nowMs = 1764500000000;
            const urls = [
              'https://go.alplab.tr/%252e%252e/',
              'https://go.alplab.tr/%252e%252e%252f',
              'https://go.alplab.tr/r/go.alplab.tr/%25%32%65%25%32%65/secret',
            ];
            const out = [];
            for (const u of urls) {
              const req = new Request(u, { method: 'GET' });
              const res = await routerMod.handleLink4Request(req, env, nowMs);
              out.push({ url: u, pathname: new URL(req.url).pathname, status: res.status, body: await res.json() });
            }
            console.log(JSON.stringify(out));
            """,
            include_router=True,
        )
        for row in data:
            self.assertIn("%", row["pathname"], row["url"])
            self.assertEqual(row["status"], 400, row["url"])
            self.assertEqual(row["body"]["error"], "PATH_TRAVERSAL_BLOCKED", row["url"])


if __name__ == "__main__":
    unittest.main()
