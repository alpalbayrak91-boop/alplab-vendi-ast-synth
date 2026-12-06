#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and adversarial regression tests for zarankiewicz_deg10gap_vendi_gate."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

SRC_DIR = pathlib.Path(__file__).resolve().parents[1] / "src"
if SRC_DIR.exists() and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

try:
    from alplab_vendi_ast_synth.zarankiewicz_deg10gap_vendi_gate import (
        CERTS_10_9_5,
        CERTS_9_9_9,
        audit_pure_ast_gate_contract,
        bareiss_det_int,
        enumerate_w_funnel_with_2n10_n9_law,
        run_full_verification_bundle,
        select_schur_vendi_profile_cohort,
        verify_all_38_high_degree_farkas_certificates,
        verify_w137_profile_7_17_6_3_elimination,
        zarankiewicz_deg10gap_vendi_gate_bps,
    )
except ImportError:
    from zarankiewicz_deg10gap_vendi_gate import (  # type: ignore[no-redef]
        CERTS_10_9_5,
        CERTS_9_9_9,
        audit_pure_ast_gate_contract,
        bareiss_det_int,
        enumerate_w_funnel_with_2n10_n9_law,
        run_full_verification_bundle,
        select_schur_vendi_profile_cohort,
        verify_all_38_high_degree_farkas_certificates,
        verify_w137_profile_7_17_6_3_elimination,
        zarankiewicz_deg10gap_vendi_gate_bps,
    )


class TestZarankiewiczDeg10GapVendiGate(unittest.TestCase):
    def test_pure_ast_contract_and_zero_chr36(self) -> None:
        contract = audit_pure_ast_gate_contract()
        self.assertEqual(contract["co_names"], [])
        self.assertEqual(contract["ast_calls"], 0)
        self.assertEqual(contract["ast_tries"], 0)
        self.assertEqual(contract["ast_asserts"], 0)
        self.assertEqual(contract["chr36_bytes"], 0)

    def test_bool_type_and_domain_guards(self) -> None:
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(True, 14, 0, 0, 5000, 5000, 4000),
            -35000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, False, 0, 5000, 5000, 4000),
            -35000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 0, None, 5000, 4000),  # type: ignore[arg-type]
            -31000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 0, 5000, 5000.0, 4000),  # type: ignore[arg-type]
            -31000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 0, 5000, "5000", 4000),  # type: ignore[arg-type]
            -31000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(2, 2, 0, 0, 5000, 5000, 4000),
            -31000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 0, 10001, 5000, 4000),
            -31000,
        )

    def test_mathematical_and_vendi_invariant_rejections(self) -> None:
        # Fisher-Gram violation: k_equi7 = 17 > 14 = m_rows
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 17, 0, 0, 5335, 7965, 7929),
            0,
        )
        # (10, 10) violation: 2*2 + 0 = 4 > 2
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 2, 0, 5335, 7965, 7929),
            0,
        )
        # (10, 9) violation: 2*1 + 1 = 3 > 2
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 1, 1, 5335, 7965, 7929),
            0,
        )
        # (9, 9, 9) violation: 2*0 + 3 = 3 > 2
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 3, 5335, 7965, 7929),
            0,
        )
        # Renyi-Vendi order inversion VS_1 < VS_2
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 2, 5335, 4200, 4500),
            0,
        )

    def test_monotonicity_saturation_and_supermodular_synergy(self) -> None:
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 14, 0, 0, 10000, 20000, 20000),
            75000,
        )
        self.assertEqual(
            zarankiewicz_deg10gap_vendi_gate_bps(14, 0, 0, 0, 2500, 3000, 2500),
            61000,
        )
        g_hh = zarankiewicz_deg10gap_vendi_gate_bps(14, 12, 1, 0, 5335, 4500, 3000)
        g_hl = zarankiewicz_deg10gap_vendi_gate_bps(14, 12, 1, 0, 5335, 3500, 3000)
        g_lh = zarankiewicz_deg10gap_vendi_gate_bps(14, 12, 1, 0, 4000, 4500, 3000)
        g_ll = zarankiewicz_deg10gap_vendi_gate_bps(14, 12, 1, 0, 4000, 3500, 3000)
        self.assertEqual(g_hh - g_hl - g_lh + g_ll, 2000)
        self.assertGreater(g_hh, g_hl)

    def test_all_38_exact_rational_farkas_certificates(self) -> None:
        self.assertEqual(len(CERTS_10_9_5), 27)
        self.assertEqual(len(CERTS_9_9_9), 11)
        res = verify_all_38_high_degree_farkas_certificates()
        self.assertEqual(res["certs_10_9_5_verified"], 27)
        self.assertEqual(res["certs_9_9_9_verified"], 11)
        self.assertEqual(Fraction(res["max_10_9_5_exact_ub"]), Fraction(41221, 314))
        self.assertEqual(res["max_10_9_5_floor_ub"], 131)
        self.assertEqual(Fraction(res["max_9_9_9_exact_ub"]), Fraction(523, 4))
        self.assertEqual(res["max_9_9_9_floor_ub"], 130)

    def test_w137_fisher_gram_and_subseed_repairing_elimination(self) -> None:
        w137 = verify_w137_profile_7_17_6_3_elimination()
        self.assertTrue(w137["fisher_rank_contradiction"])
        self.assertEqual(w137["gram_det_exact"], (3 ** 16) * 71)
        self.assertEqual(w137["remaining_w137_profiles_count"], 2)
        self.assertEqual(len(w137["subseed_repairing_eliminations"]), 3)
        # Negative check: singular matrix has Bareiss determinant 0
        self.assertEqual(bareiss_det_int([[1, 2], [2, 4]]), 0)

    def test_funnel_shrinkage_and_schur_vendi_cohort(self) -> None:
        f132 = enumerate_w_funnel_with_2n10_n9_law(132)
        self.assertEqual(f132["uncond_dmax10_before"], 4117)
        self.assertEqual(f132["uncond_2n10_n9_after"], 2448)
        self.assertEqual(f132["del_chain_before"], 1132)
        self.assertEqual(f132["del_chain_after"], 528)
        self.assertEqual(f132["del_chain_gain_bps"], 5335)

        vendi = select_schur_vendi_profile_cohort(f132["surviving_del_profiles"], cohort_k=8)
        self.assertLess(vendi["naive_top_slack_vs1"], 3.0)
        self.assertGreaterEqual(vendi["vendi_vs1"], 3.0)
        self.assertGreaterEqual(vendi["vendi_vs1"], vendi["vendi_vs2"])
        self.assertGreater(vendi["vendi_min_eig"], 0.0)

        bundle = run_full_verification_bundle()
        self.assertGreaterEqual(bundle["gate_scores"]["certified_cohort_bps"], 60000)
        self.assertEqual(bundle["gate_scores"]["naive_top_slack_bps"], 0)
        self.assertEqual(bundle["gate_scores"]["w137_fisher_17gt14_bps"], 0)


if __name__ == "__main__":
    unittest.main()
