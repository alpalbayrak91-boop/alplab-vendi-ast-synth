#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit & adversarial regression tests for AWS-OSS-NOV30-2026 v3.2.0 release bridge and TRT-775E62B6 AST seal."""
from __future__ import annotations

import pathlib
import sys
import tempfile
import unittest

_ROOT = pathlib.Path(__file__).resolve().parents[1]
_SRC = _ROOT / "src"
if str(_SRC) not in sys.path:
    sys.path.insert(0, str(_SRC))

from alplab_vendi_ast_synth._evomem_vas_core_v32 import (
    ExactRatEqSatSplicerV32,
    compute_dual_tier_ast_defuse_sha256_v32,
)
from alplab_vendi_ast_synth.aws_oss_nov30_v32_bridge import (
    ACTIVE_SCHEDULE_12M_CENTS,
    LOCK80_HARD_CEILING_CENTS,
    SAFETY_RESERVE_12M_CENTS,
    TOTAL_REQUESTED_CREDIT_CENTS,
    aws_oss_nov30_v32_release_gate_bps,
    default_six_repo_aws_oss_portfolio,
    evaluate_aws_oss_nov30_v32_package,
    main_aws_oss_v32_cli,
)
from alplab_vendi_ast_synth.evomem_vas_eqsat_v32 import main_cli_v32


class TestAwsOssNov30V32Bridge(unittest.TestCase):
    def test_01_lock80_budget_and_lean_parity(self) -> None:
        self.assertEqual(ACTIVE_SCHEDULE_12M_CENTS, 79_800)
        self.assertLessEqual(ACTIVE_SCHEDULE_12M_CENTS, LOCK80_HARD_CEILING_CENTS)
        self.assertEqual(LOCK80_HARD_CEILING_CENTS, 80_000)
        self.assertEqual(ACTIVE_SCHEDULE_12M_CENTS + SAFETY_RESERVE_12M_CENTS, TOTAL_REQUESTED_CREDIT_CENTS)
        self.assertEqual(aws_oss_nov30_v32_release_gate_bps(1, 1, 1, 1, 1, 6, 4716), 5249)
        self.assertEqual(aws_oss_nov30_v32_release_gate_bps(0, 1, 1, 1, 1, 6, 4716), -26000)

        class EvilInt(int):
            pass

        self.assertEqual(aws_oss_nov30_v32_release_gate_bps(EvilInt(1), 1, 1, 1, 1, 6, 4716), -30000)
        self.assertEqual(aws_oss_nov30_v32_release_gate_bps(True, 1, 1, 1, 1, 6, 4716), -30000)

    def test_02_http404_blocks_and_http200_passes(self) -> None:
        blocked_portfolio = default_six_repo_aws_oss_portfolio(vendi_public_http_200=False)
        rep_blocked = evaluate_aws_oss_nov30_v32_package(portfolio=blocked_portfolio)
        self.assertEqual(rep_blocked["verdict"], "BLOCKED")
        self.assertEqual(rep_blocked["release_bridge_gate_bps"], -26000)

        rep_ready = evaluate_aws_oss_nov30_v32_package()
        self.assertEqual(rep_ready["verdict"], "READY")
        self.assertEqual(rep_ready["release_bridge_gate_bps"], 5249)
        self.assertEqual(rep_ready["requested_credit_usd"], "1000.00 USD")
        self.assertEqual(rep_ready["lock80_hard_ceiling_usd"], "800.00 USD")
        self.assertEqual(rep_ready["active_12m_schedule_usd"], "798.00 USD")
        self.assertEqual(rep_ready["safety_reserve_usd"], "202.00 USD")
        self.assertEqual(rep_ready["guaranteed_card_overage_usd"], "0.00 USD")

    def test_03_symmetric_hypot_and_dual_tier_defuse_ast_sha256(self) -> None:
        h_xy = ExactRatEqSatSplicerV32.eclass_hash("math.hypot(x, y)")
        h_yx = ExactRatEqSatSplicerV32.eclass_hash("math.hypot(y, x)")
        self.assertEqual(h_xy, h_yx)

        fn_orig = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    span = ceiling_cap_usd - reserve_floor_usd\n"
            "    leg = math.hypot(d_km, 10.0) + (d_km / 3.0) * 30.0\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + 0.01 * leg + 0.1 * span))\n"
        )
        fn_sybil_clone = (
            "def veron_dispatch_quote(dist_a, lr_b, urg_c, vol_d, rf_e, cc_f):\n"
            "    dead_noise = 999.0 * urg_c\n"
            "    band_w = cc_f - rf_e\n"
            "    hypot_swapped = 10.0 * dist_a + math.hypot(10.0, dist_a)\n"
            "    return max(rf_e, min(cc_f, 0.1 * band_w + rf_e + 0.01 * hypot_swapped))\n"
        )
        fn_param_swap = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            "    span = reserve_floor_usd - ceiling_cap_usd\n"
            "    leg = math.hypot(d_km, 10.0) + 10.0 * d_km\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + 0.01 * leg + 0.1 * span))\n"
        )
        s1 = compute_dual_tier_ast_defuse_sha256_v32(fn_orig)
        s2 = compute_dual_tier_ast_defuse_sha256_v32(fn_sybil_clone)
        s3 = compute_dual_tier_ast_defuse_sha256_v32(fn_param_swap)
        self.assertNotEqual(s1["tier1_raw_unparse_sha256"], s2["tier1_raw_unparse_sha256"])
        self.assertEqual(s1["tier2_defuse_exactrat_sha256"], s2["tier2_defuse_exactrat_sha256"])
        self.assertNotEqual(s1["tier2_defuse_exactrat_sha256"], s3["tier2_defuse_exactrat_sha256"])

    def test_04_cli_entrypoints_emit_kural3_clean_json_and_sarif(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            j_aws = pathlib.Path(tmpdir) / "aws-receipt.json"
            s_aws = pathlib.Path(tmpdir) / "aws-report.sarif"
            rc_aws = main_aws_oss_v32_cli(["--json-out", str(j_aws), "--sarif-out", str(s_aws)])
            self.assertEqual(rc_aws, 0)
            self.assertEqual(j_aws.read_bytes().count(36), 0)
            self.assertEqual(s_aws.read_bytes().count(36), 0)

            j_v32 = pathlib.Path(tmpdir) / "v32-receipt.json"
            s_v32 = pathlib.Path(tmpdir) / "v32-report.sarif"
            rc_v32 = main_cli_v32(
                ["--pbt-trials", "600", "--num-seeds", "2", "--json-out", str(j_v32), "--sarif-out", str(s_v32)]
            )
            self.assertEqual(rc_v32, 0)
            self.assertEqual(j_v32.read_bytes().count(36), 0)
            self.assertEqual(s_v32.read_bytes().count(36), 0)


if __name__ == "__main__":
    unittest.main()
