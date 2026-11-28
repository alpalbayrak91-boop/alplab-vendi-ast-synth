#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit, OPSEC, Exact-Rational Idempotence, Dual-Tier AST Clone Seal, and
AWS-OSS-NOV30-2026 Lock-80 test suite for IS-K4-GITHUB-PUBLISH-V32.
"""
from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

_ROOT = pathlib.Path(__file__).resolve().parents[1]
_SRC = _ROOT / "src"
if str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))

from alplab_vendi_ast_synth._evomem_vas_core_v32 import ExactRatEqSatSplicerV32
from alplab_vendi_ast_synth._v320_aws_oss_singleton_gate import (
    konu4_v320_github_publish_aws_oss_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v320_pub,
)
from alplab_vendi_ast_synth.v320_aws_oss_publish_bridge import (
    canonicalize_ast_exactrat_idempotent_v32,
    compute_dual_tier_ast_seal_v32,
    is_hub_publish_safe_relpath,
    main_cli_v32,
    reconcile_aws_oss_nov30_lock80_v32,
    scan_opsec_and_kural3_hygiene,
    verify_v320_publish_and_aws_oss_suite,
)


class TestV320AwsOssPublishBridge(unittest.TestCase):
    def test_01_singleton_zero_dunder_gate_and_hessian(self) -> None:
        rep = verify_pure_ast_and_zero_dunder_gate_v320_pub(pbt_trials=2500)
        self.assertEqual(rep["dunders_invoked"], 0)
        self.assertEqual(rep["is_op_identity_guards"], 555)
        self.assertEqual(rep["hostile_probes_minus30000"], 175)
        self.assertEqual(rep["min_pass_bps"], 4800)
        self.assertEqual(rep["lock80_witness_bps"], 17240)
        self.assertEqual(rep["max_pass_bps"], 34480)
        self.assertEqual(rep["separation_gap_bps"], 30800)
        self.assertEqual(konu4_v320_github_publish_aws_oss_gate_bps(0, 1, 100, 100, 100), -26000)
        self.assertEqual(konu4_v320_github_publish_aws_oss_gate_bps(1, 0, 100, 100, 100), -26000)

    def test_02_exact_rational_reifier_idempotence(self) -> None:
        for raw, expected in (
            ("(x / 7.0) + (x / 7.0)", "(2 * x) / 7"),
            ("(x / 3.0) + (x / 3.0)", "(2 * x) / 3"),
            ("(x / 13.0) * 6.0 + (x / 13.0) * 7.0", "x"),
            ("min(x, y) + max(x, y) - y", "x"),
        ):
            canon = canonicalize_ast_exactrat_idempotent_v32(raw)
            self.assertEqual(
                ExactRatEqSatSplicerV32.eclass_hash(canon),
                ExactRatEqSatSplicerV32.eclass_hash(expected),
            )

    def test_03_dual_tier_ast_seal_catches_alpha_deadstore_branchflip_clones(self) -> None:
        fn_a = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    span = ceiling_cap_usd - reserve_floor_usd\n"
            "    return reserve_floor_usd + (0.20 * span if not (d_km > 88.0) else 0.05 * span)\n"
        )
        fn_b = (
            "def veron_dispatch_quote(a0, a1, a2, a3, a4, a5):\n"
            "    unused_noise = a1 + a2 + a3\n"
            "    w = a5 - a4\n"
            "    return (w * 0.05 if a0 > 88.0 else w * 0.20) + a4\n"
        )
        fn_noncomm = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    span = reserve_floor_usd - ceiling_cap_usd\n"
            "    return reserve_floor_usd + (0.20 * span if not (d_km > 88.0) else 0.05 * span)\n"
        )
        sa = compute_dual_tier_ast_seal_v32(fn_a)
        sb = compute_dual_tier_ast_seal_v32(fn_b)
        sc = compute_dual_tier_ast_seal_v32(fn_noncomm)
        self.assertNotEqual(sa["tier1_raw_unparse_sha256"], sb["tier1_raw_unparse_sha256"])
        self.assertEqual(sa["tier2_debruijn_exactrat_sha256"], sb["tier2_debruijn_exactrat_sha256"])
        self.assertNotEqual(sa["tier2_debruijn_exactrat_sha256"], sc["tier2_debruijn_exactrat_sha256"])

    def test_04_hub_publish_dotpath_and_opsec_guards(self) -> None:
        ok1, _ = is_hub_publish_safe_relpath("alplab-vendi-ast-synth/pyproject.toml")
        ok2, err2 = is_hub_publish_safe_relpath(".github/workflows/ci.yml")
        self.assertTrue(ok1)
        self.assertFalse(ok2)
        self.assertEqual(err2, "DOT_OR_UNSAFE_SEGMENT:.github")
        self.assertEqual(scan_opsec_and_kural3_hygiene("Clean MIT 1000.00 USD text"), [])
        self.assertTrue(len(scan_opsec_and_kural3_hygiene("Leak: /home/alp/secret")) > 0)

    def test_05_aws_oss_nov30_lock80_and_404_quarantine_reconciliation(self) -> None:
        pkt404 = reconcile_aws_oss_nov30_lock80_v32(vendi_repo_live_http_status=404, monorepo_commit_head="abc123def456")
        self.assertEqual(pkt404["lock80_budget"]["requested_credit_usd"], "1000.00 USD")
        self.assertEqual(pkt404["lock80_budget"]["lock80_hard_ceiling_usd"], "800.00 USD")
        self.assertEqual(pkt404["lock80_budget"]["planned_annual_active_usd"], "798.00 USD")
        self.assertEqual(pkt404["lock80_budget"]["guaranteed_personal_card_overage_usd"], "0.00 USD")
        self.assertEqual(len(pkt404["admitted_public_mit_repositories"]), 5)
        self.assertEqual(len(pkt404["quarantined_non200_repositories"]), 1)

        pkt200 = reconcile_aws_oss_nov30_lock80_v32(vendi_repo_live_http_status=200)
        self.assertEqual(len(pkt200["admitted_public_mit_repositories"]), 6)
        self.assertEqual(len(pkt200["quarantined_non200_repositories"]), 0)

    def test_06_cli_json_sarif_and_aws_packet_emission(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            td = pathlib.Path(tmp)
            j_out = td / "receipt-v32.json"
            s_out = td / "report-v32.sarif"
            a_out = td / "aws-nov30-v32.json"
            rc = main_cli_v32([
                "--pbt-trials", "500",
                "--json-out", str(j_out),
                "--sarif-out", str(s_out),
                "--aws-packet-out", str(a_out),
            ])
            self.assertEqual(rc, 0)
            self.assertTrue(j_out.is_file() and s_out.is_file() and a_out.is_file())
            for fp in (j_out, s_out, a_out):
                raw = fp.read_bytes()
                self.assertEqual(raw.count(36), 0)
            sarif_doc = json.loads(s_out.read_text(encoding="utf-8"))
            self.assertEqual(sarif_doc["version"], "2.1.0")

    def test_07_full_suite_and_zero_chr36(self) -> None:
        rep = verify_v320_publish_and_aws_oss_suite(pbt_trials=1000)
        self.assertEqual(rep["kural3_chr36_count"], 0)
        self.assertEqual(rep["live_gate_score_bps"], 34480)


if __name__ == "__main__":
    unittest.main()
