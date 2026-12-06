# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.k4_setcover_roth_sylvester_vendi_ast import (
    EXPECTED_R5_H5_14,
    OEIS_A182542_PREFIX,
    audit_pure_ast_gate,
    compute_operator_family_vendi,
    evaluate_setcover_roth_sylvester_vendi_gate,
    lemma_6_5_bound,
    poset_gf2_rank,
    run_full_verification,
    sharpened_even_gap_bound,
    verify_master_roth_sylvester_and_diagonalization,
)


class TestSetCoverRothSylvesterVendiAst(unittest.TestCase):
    def test_pure_ast_zero_names_and_chr36(self) -> None:
        audit = audit_pure_ast_gate()
        self.assertTrue(audit["is_pure_ast"], audit)
        self.assertEqual(audit["co_names"], [])
        self.assertEqual(audit["call_count"], 0)
        self.assertEqual(audit["try_count"], 0)
        self.assertEqual(audit["assert_count"], 0)
        self.assertEqual(Path(__file__).read_bytes().count(36), 0)

    def test_gate_type_domain_and_invariant_guards(self) -> None:
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(True, 5, 10, 20, 0, 3500),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(6, None, 10, 20, 0, 3500),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(6, 5, 10.5, 21, 0, 3500),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(6, 5, float("nan"), 20, 0, 3500),
            -35000,
        )
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(4, 5, 1, 2, 0, 3500),
            -31000,
        )
        # Odd gap h=6, R=5 requires rank_curr == 2 * rank_prev
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(6, 5, 1, 3, 0, 3500),
            0,
        )
        # Nonzero Sylvester residual rejected
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(6, 5, 1, 2, 1, 3500),
            0,
        )
        # Vendi below 3.000 rejected
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(6, 5, 1, 2, 0, 2999),
            0,
        )
        # Valid saturated configuration
        self.assertEqual(
            evaluate_setcover_roth_sylvester_vendi_gate(12, 5, 232, 464, 0, 8000),
            72000,
        )

    def test_master_roth_sylvester_and_diagonalization(self) -> None:
        res = verify_master_roth_sylvester_and_diagonalization(max_m=5)
        self.assertEqual(res["total_residual"], 0)
        self.assertGreaterEqual(res["sylvester_pairs_checked"], 30)
        self.assertGreaterEqual(res["diag_pairs_checked"], 9)

    def test_sharpened_even_gap_bound_and_doubling(self) -> None:
        for r_thresh in range(1, 6):
            for h_dim in range(r_thresh, 11):
                rk = poset_gf2_rank(h_dim, r_thresh, use_doubling=False)
                if (h_dim - r_thresh) % 2 == 1:
                    rk_prev = poset_gf2_rank(h_dim - 1, r_thresh, use_doubling=False)
                    self.assertEqual(rk, 2 * rk_prev)
                else:
                    sh = sharpened_even_gap_bound(h_dim, r_thresh)
                    l65 = lemma_6_5_bound(h_dim, r_thresh)
                    self.assertLess(sh, l65)
                    self.assertLessEqual(rk, sh)

    def test_r5_sequence_and_three_way_split_and_vendi(self) -> None:
        summary = run_full_verification(run_cpp17=False)
        self.assertEqual(tuple(summary["r5_h5_14_python"]), EXPECTED_R5_H5_14)
        self.assertEqual(
            summary["three_way_split_d8"],
            {"R4_h12": 1092, "OEIS_A182542_k4": OEIS_A182542_PREFIX[4], "R5_h13": 1094},
        )
        vendi = compute_operator_family_vendi()
        self.assertGreaterEqual(vendi["vs1"], 3.0)
        self.assertGreaterEqual(summary["gate_score_bps"], 60000)


if __name__ == "__main__":
    unittest.main()
