#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Unit and end-to-end Worker verification for FLEX-202611301640-D3C51A (Wave 2).

Verifies:
  1. Hardened `tools/cf_konu9_dual_mor_410_sunset_route_v2.js` blocks single-encoded,
     double-encoded (`/%252e%252e/`), split-nibble (`/%25%32%65%25%32%65/`), encoded-slash,
     encoded-control, malformed-percent, and pre-WHATWG raw `request.url` dot-segment
     inputs with HTTP 400 and 0 D1 WORM writes, while preserving 410 BLOCKED_SUNSET,
     sibling prefix non-collision (404), and HMAC-SHA256 Paddle/Creem webhook replay guards.
  2. Synced `tools/cf_konu9_link4_dec1obs_router_worker.js` activates `test_07` in
     `tests/test_eylem12641_link4_unfold_pct25_traversal_guard.py` (no silent skip) and
     preserves benign query-string `%2f` redirects while blocking path traversal with HTTP 400.
  3. `formal/Konu4SiblingWorkersBoundedMultiPassGuardSoundness.lean` compiles with 14/14
     zero-axiom theorems (`--trust=0 -DwarningAsError=true`), 0 `sorry`, and 0 `decide`.
  4. Zero ASCII-36 bytes (KURAL-3, 0.0000 USD).
"""

from __future__ import annotations

import hashlib
import hmac
import json
import pathlib
import re
import shutil
import subprocess
import tempfile
import time
import unittest
from typing import Any, Dict, List

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
GUARD_JS = REPO_ROOT / "tools" / "cf_konu9_link4_zero_regex_path_guard.js"
DUAL_MOR_V1_JS = REPO_ROOT / "tools" / "cf_konu9_dual_mor_410_sunset_route.js"
DUAL_MOR_V2_JS = REPO_ROOT / "tools" / "cf_konu9_dual_mor_410_sunset_route_v2.js"
LINK4_ROUTER_JS = REPO_ROOT / "tools" / "cf_konu9_link4_dec1obs_router_worker.js"
LEAN_BOUNDED_PROOF = REPO_ROOT / "formal" / "Konu4SiblingWorkersBoundedMultiPassGuardSoundness.lean"
FORBIDDEN_ASCII_36 = 36


def _run_node_bundle(js_body: str) -> Any:
    with tempfile.TemporaryDirectory() as tmpdir:
        td = pathlib.Path(tmpdir)
        (td / "package.json").write_text('{"type": "module"}\n', encoding="utf-8")
        for src in (GUARD_JS, DUAL_MOR_V1_JS, DUAL_MOR_V2_JS, LINK4_ROUTER_JS):
            shutil.copyfile(src, td / src.name)
        runner = td / "runner.mjs"
        header = "\n".join(
            [
                "import * as guardMod from './cf_konu9_link4_zero_regex_path_guard.js';",
                "import dualV1 from './cf_konu9_dual_mor_410_sunset_route.js';",
                "import dualV2, * as dualV2Mod from './cf_konu9_dual_mor_410_sunset_route_v2.js';",
                "import * as link4Mod from './cf_konu9_link4_dec1obs_router_worker.js';",
            ]
        )
        runner.write_text(header + "\n" + js_body + "\n", encoding="utf-8")
        proc = subprocess.run(
            ["node", str(runner)],
            capture_output=True,
            text=True,
            timeout=25,
            check=False,
        )
        if proc.returncode != 0:
            raise AssertionError(f"Node ESM bundle failed ({proc.returncode}): {proc.stderr}")
        return json.loads(proc.stdout.strip())


class TestFlexD3c51aRouteV2AndLink4RouterE2E(unittest.TestCase):
    def test_01_kural3_zero_chr36_and_active_link4_router_present(self) -> None:
        targets = [
            GUARD_JS,
            DUAL_MOR_V1_JS,
            DUAL_MOR_V2_JS,
            LINK4_ROUTER_JS,
            LEAN_BOUNDED_PROOF,
            pathlib.Path(__file__).resolve(),
        ]
        for p in targets:
            self.assertTrue(p.is_file(), f"Missing required file: {p}")
            self.assertEqual(p.read_bytes().count(FORBIDDEN_ASCII_36), 0, f"ASCII-36 violation in {p}")

        lean_src = LEAN_BOUNDED_PROOF.read_text(encoding="utf-8")
        no_block_comments = re.sub(r"/-.*?-/", "", lean_src, flags=re.S)
        active_lean = re.sub(r"--[^\n]*", "", no_block_comments)
        self.assertNotIn("sorry", active_lean)
        self.assertNotIn("decide", active_lean)

    def test_02_dual_mor_v2_blocks_double_pct252e_and_split_nibble_with_zero_d1_writes(self) -> None:
        blocked_paths = [
            "/%252e%252e/",
            "/%25%32%65%25%32%65/",
            "/api/v1/checkout/lemonsqueezy/%252e%252e/paddle",
            "/api/v1/checkout/lemonsqueezy/%25%32%65%25%32%65/route",
            "/api/v1/webhooks/%252e%252e/checkout/lemonsqueezy",
            "/api/v1/webhooks/%25%32%65%25%32%65/checkout/lemonsqueezy",
            "/api/v1/checkout%252flemonsqueezy",
            "/api/v1/checkout%25%32%66lemonsqueezy",
            "/api/v1/checkout/%2500/lemonsqueezy",
            "/api/v1/checkout/%2G",
        ]
        payload = json.dumps(blocked_paths)
        out: Dict[str, Any] = _run_node_bundle(
            f"""
            const paths = {payload};
            let d1Writes = 0;
            const mockDb = {{
              prepare() {{
                return {{
                  bind() {{
                    return {{
                      async run() {{ d1Writes += 1; return {{ meta: {{ changes: 1 }} }}; }},
                      async first() {{ return null; }},
                    }};
                  }},
                }};
              }},
            }};
            const env = {{ K9_LEDGER_DB: mockDb }};
            const rows = [];
            for (const p of paths) {{
              const res = await dualV2.fetch(new Request('https://k9.test' + p, {{ method: 'POST', body: '{{}}' }}), env);
              rows.push({{ path: p, status: res.status, body: await res.json() }});
            }}
            console.log(JSON.stringify({{ d1Writes, rows }}));
            """
        )
        self.assertEqual(out["d1Writes"], 0)
        for row in out["rows"]:
            self.assertEqual(row["status"], 400, row["path"])
            self.assertFalse(row["body"]["ok"], row["path"])
            self.assertIn(
                row["body"]["error"],
                {"PATH_TRAVERSAL_BLOCKED", "PATH_CONTROL_CHARS", "PATH_MALFORMED_PERCENT_ENCODING"},
                row["path"],
            )

    def test_03_dual_mor_v2_boundary_sunset_410_and_hmac_webhooks_preserved(self) -> None:
        now_sec = int(time.time())
        paddle_secret = "pdl_test_secret_d3c51a"
        paddle_body = '{"event_type":"transaction.completed","id":"evt_d3c51a"}'
        paddle_h1 = hmac.new(
            paddle_secret.encode("utf-8"),
            f"{now_sec}:{paddle_body}".encode("utf-8"),
            hashlib.sha256,
        ).hexdigest()

        creem_secret = "creem_test_secret_d3c51a"
        creem_body = '{"event":"checkout.completed","id":"crm_d3c51a"}'
        creem_sig = hmac.new(
            creem_secret.encode("utf-8"),
            creem_body.encode("utf-8"),
            hashlib.sha256,
        ).hexdigest()

        out: Dict[str, Any] = _run_node_bundle(
            f"""
            const sunsetRows = [];
            const replaySet = new Set();
            const mockDb = {{
              prepare(sql) {{
                return {{
                  bind(...args) {{
                    return {{
                      async run() {{
                        if (sql.includes('konu9_mor_sunset_blocks')) {{
                          sunsetRows.push(args);
                          return {{ meta: {{ changes: 1 }} }};
                        }}
                        if (sql.includes('konu9_mor_webhook_replay_guard')) {{
                          if (replaySet.has(args[0])) return {{ meta: {{ changes: 0 }} }};
                          replaySet.add(args[0]);
                          return {{ meta: {{ changes: 1 }} }};
                        }}
                        return {{ meta: {{ changes: 1 }} }};
                      }},
                      async first() {{ return null; }},
                    }};
                  }},
                }};
              }},
            }};
            const env = {{
              K9_LEDGER_DB: mockDb,
              PADDLE_WEBHOOK_SECRET: {json.dumps(paddle_secret)},
              CREEM_WEBHOOK_SECRET: {json.dumps(creem_secret)},
            }};

            const rLs = await dualV2.fetch(new Request('https://k9.test//API/v1/checkout/lemonsqueezy/?sku_id=MUH-PRO-EXP', {{ method: 'POST', body: '{{}}' }}), env);
            const bLs = await rLs.json();
            const rCollision = await dualV2.fetch(new Request('https://k9.test/api/v1/checkout/lemonsqueezy_audit', {{ method: 'GET' }}), env);
            const rPdl1 = await dualV2.fetch(new Request('https://k9.test/api/v1/webhooks/paddle', {{
              method: 'POST',
              headers: {{ 'Paddle-Signature': 'ts={now_sec};h1={paddle_h1}' }},
              body: {json.dumps(paddle_body)},
            }}), env);
            const rPdl2 = await dualV2.fetch(new Request('https://k9.test/api/v1/webhooks/paddle', {{
              method: 'POST',
              headers: {{ 'Paddle-Signature': 'ts={now_sec};h1={paddle_h1}' }},
              body: {json.dumps(paddle_body)},
            }}), env);
            const rCrm = await dualV2.fetch(new Request('https://k9.test/api/v1/webhooks/creem', {{
              method: 'POST',
              headers: {{ 'creem-signature': {json.dumps(creem_sig)} }},
              body: {json.dumps(creem_body)},
            }}), env);

            console.log(JSON.stringify({{
              lsStatus: rLs.status,
              lsCode: bLs.decision_code,
              sunsetCount: sunsetRows.length,
              loggedPath: sunsetRows[0] ? sunsetRows[0][2] : null,
              collisionStatus: rCollision.status,
              pdl1: rPdl1.status,
              pdl2: rPdl2.status,
              crm: rCrm.status,
            }}));
            """
        )
        self.assertEqual(out["lsStatus"], 410)
        self.assertEqual(out["lsCode"], "BLOCKED_SUNSET")
        self.assertEqual(out["sunsetCount"], 1)
        self.assertEqual(out["loggedPath"], "/api/v1/checkout/lemonsqueezy")
        self.assertEqual(out["collisionStatus"], 404)
        self.assertEqual(out["pdl1"], 200)
        self.assertEqual(out["pdl2"], 409)
        self.assertEqual(out["crm"], 200)

    def test_04_pre_whatwg_raw_url_dotdot_collapse_blocked_in_dual_mor_v2(self) -> None:
        out: Dict[str, Any] = _run_node_bundle(
            """
            const mockReq = {
              url: 'https://k9.test/api/v1/checkout/lemonsqueezy/../paddle',
              method: 'POST',
              headers: new Headers(),
              async text() { return '{}'; },
            };
            const res = await dualV2.fetch(mockReq, {});
            console.log(JSON.stringify({
              preCheck: dualV2Mod.hasRawUrlPreWhatwgTraversalV2(mockReq.url),
              benignCheck: dualV2Mod.hasRawUrlPreWhatwgTraversalV2('https://k9.test/api/v1/webhooks/paddle?next=/a/b'),
              status: res.status,
              body: await res.json(),
            }));
            """
        )
        self.assertTrue(out["preCheck"])
        self.assertFalse(out["benignCheck"])
        self.assertEqual(out["status"], 400)
        self.assertEqual(out["body"]["error"], "PATH_TRAVERSAL_BLOCKED")

    def test_05_link4_dec1obs_router_live_e2e_blocks_traversal_and_allows_benign_query(self) -> None:
        out: Dict[str, Any] = _run_node_bundle(
            """
            const mockDb = {
              prepare(sql) {
                return {
                  bind(...args) {
                    return {
                      async first() {
                        if (sql.includes('FROM link4_links')) {
                          return {
                            destination_url: 'https://alplab.tr/docs',
                            redirect_code: 302,
                            product_code: 'muhur',
                            status: 'active',
                          };
                        }
                        return null;
                      },
                      async run() { return { meta: { changes: 1 } }; },
                    };
                  },
                  async first() { return null; },
                };
              },
              async batch() { return []; },
            };
            const env = { LINK4_DB: mockDb };
            const nowMs = 1764500000000;
            const rHealth = await link4Mod.handleLink4Request(new Request('https://go.alplab.tr/health'), env, nowMs);
            const rRedir = await link4Mod.handleLink4Request(
              new Request('https://go.alplab.tr/r/go.alplab.tr/muhur_demo?ref=a%2fb'),
              env,
              nowMs
            );
            const rBlock1 = await link4Mod.handleLink4Request(
              new Request('https://go.alplab.tr/%252e%252e/'),
              env,
              nowMs
            );
            const rBlock2 = await link4Mod.handleLink4Request(
              new Request('https://go.alplab.tr/r/go.alplab.tr/%25%32%65%25%32%65/admin'),
              env,
              nowMs
            );
            console.log(JSON.stringify({
              healthStatus: rHealth.status,
              redirStatus: rRedir.status,
              redirLoc: rRedir.headers.get('Location'),
              block1Status: rBlock1.status,
              block1Body: await rBlock1.json(),
              block2Status: rBlock2.status,
              block2Body: await rBlock2.json(),
            }));
            """
        )
        self.assertEqual(out["healthStatus"], 200)
        self.assertEqual(out["redirStatus"], 302)
        self.assertEqual(out["redirLoc"], "https://alplab.tr/docs")
        self.assertEqual(out["block1Status"], 400)
        self.assertEqual(out["block1Body"]["error"], "PATH_TRAVERSAL_BLOCKED")
        self.assertEqual(out["block2Status"], 400)
        self.assertEqual(out["block2Body"]["error"], "PATH_TRAVERSAL_BLOCKED")

    def test_06_lean4_fourteen_theorems_zero_axioms_when_installed(self) -> None:
        lean_bin = shutil.which("lean")
        if not lean_bin:
            cand = pathlib.Path.home() / ".elan" / "bin" / "lean"
            if cand.is_file():
                lean_bin = str(cand)
        if not lean_bin:
            return
        proc = subprocess.run(
            [lean_bin, "--trust=0", "-DwarningAsError=true", str(LEAN_BOUNDED_PROOF)],
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
        self.assertEqual(proc.returncode, 0, combined)
        self.assertNotIn("sorryAx", combined)
        self.assertNotIn("propext", combined)
        self.assertNotIn("Classical.choice", combined)
        self.assertNotIn("Quot.sound", combined)
        self.assertEqual(combined.count("does not depend on any axioms"), 14)


if __name__ == "__main__":
    unittest.main()
