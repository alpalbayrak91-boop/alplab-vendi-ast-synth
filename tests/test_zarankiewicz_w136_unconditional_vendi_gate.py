#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit & adversarial tests for Unconditional z(14, 20; 3, 3) <= 136 Farkas + Vendi Gate."""
from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import unittest

try:
    from alplab_vendi_ast_synth.zarankiewicz_w136_unconditional_vendi_gate import (
        audit_pure_ast_gate_contract,
        benchmark_mechanism_vendi_diversity,
        run_full_w136_verification_bundle,
        verify_unconditional_z14x20_le_136,
        zarankiewicz_w136_unconditional_vendi_gate_bps,
    )
except ImportError:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
    try:
        from alplab_vendi_ast_synth.zarankiewicz_w136_unconditional_vendi_gate import (
            audit_pure_ast_gate_contract,
            benchmark_mechanism_vendi_diversity,
            run_full_w136_verification_bundle,
            verify_unconditional_z14x20_le_136,
            zarankiewicz_w136_unconditional_vendi_gate_bps,
        )
    except ImportError:
        from zarankiewicz_w136_unconditional_vendi_gate import (
            audit_pure_ast_gate_contract,
            benchmark_mechanism_vendi_diversity,
            run_full_w136_verification_bundle,
            verify_unconditional_z14x20_le_136,
            zarankiewicz_w136_unconditional_vendi_gate_bps,
        )


class TestZarankiewiczW136UnconditionalVendiGate(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.bundle = run_full_w136_verification_bundle()

    def test_01_pure_ast_zero_call_contract(self) -> None:
        contract = audit_pure_ast_gate_contract()
        self.assertEqual(contract["co_names"], [])
        self.assertEqual(contract["ast_calls"], 0)
        self.assertEqual(contract["ast_tries"], 0)
        self.assertEqual(contract["ast_asserts"], 0)
        self.assertEqual(contract["chr36_bytes"], 0)

    def test_02_bool_and_type_smuggling_guards(self) -> None:
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(True, 179, 2, 4, 4, 7872, 7746),
            -35000,
        )
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 4, False, 7872, 7746),
            -35000,
        )
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(None, 179, 2, 4, 4, 7872, 7746),  # type: ignore[arg-type]
            -31000,
        )
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136.0, 179, 2, 4, 4, 7872, 7746),  # type: ignore[arg-type]
            -31000,
        )
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 4, 4, float("nan"), 7746),  # type: ignore[arg-type]
            -31000,
        )

    def test_03_domain_and_invariant_rejections(self) -> None:
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(130, 179, 2, 4, 4, 7872, 7746),
            -31000,
        )
        # w_target = 137 rejected
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(137, 179, 2, 4, 4, 7872, 7746),
            0,
        )
        # incomplete certificate count < 179 rejected
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 178, 2, 4, 4, 7872, 7746),
            0,
        )
        # insufficient residual pigeonhole excess rejected
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 1, 4, 4, 7872, 7746),
            0,
        )
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 3, 4, 7872, 7746),
            0,
        )
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 4, 3, 7872, 7746),
            0,
        )
        # VS_1 < VS_2 rejected
        self.assertEqual(
            zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 4, 4, 4000, 4500),
            0,
        )

    def test_04_all_179_farkas_certificates_verified(self) -> None:
        proof = self.bundle["unconditional_w136_proof"]
        self.assertTrue(proof["unconditional"])
        self.assertEqual(proof["total_farkas_certificates_verified"], 179)
        self.assertEqual(proof["five_dgh_profiles_at_w137"], 5)
        for lname, summary in proof["layers"].items():
            self.assertLessEqual(
                summary["max_floor_ub"],
                136,
                msg=f"Layer {lname} failed < 137 bound",
            )
            self.assertLess(Fraction(summary["max_exact_ub"]), Fraction(137, 1))

    def test_05_p1_soundness_repair_and_residual_excesses(self) -> None:
        proof = self.bundle["unconditional_w136_proof"]
        exc = proof["residual_excesses"]
        self.assertEqual(exc["p1_v11_deg7_pair_excess"], 2)
        self.assertEqual(exc["p4_supp_c1_triple_excess"], 4)
        self.assertEqual(exc["p5_v00_incidence_excess"], 4)
        # Verify P1 {7:17, 6:3} has 33 non-{A,B,C,D} subseeds eliminated without canonical_max_overlap
        self.assertEqual(proof["layers"]["p1_3col_7747"]["count"], 33)
        self.assertEqual(proof["layers"]["p1_2col_gt4"]["count"], 3)
        # Verify Kissat + drat-trim LRAT records for all 3 cores
        cores = {c["core_id"]: c for c in proof["kissat_lrat_cores"]}
        self.assertEqual(set(cores.keys()), {"Core_P1_4x14", "Core_P4_8x15", "Core_P5_8x5"})
        for cid, rec in cores.items():
            self.assertTrue(rec["drat_trim_verified"], msg=cid)
            self.assertEqual(len(rec["lrat_sha256"]), 64)

    def test_06_schur_vendi_beats_scalar_cone_collapse(self) -> None:
        vendi = self.bundle["vendi_diversity_benchmark"]
        self.assertLess(vendi["naive_scalar_vs1"], 2.0)
        self.assertGreaterEqual(vendi["schur_cutbag_vs1"], 7.5)
        self.assertGreaterEqual(vendi["schur_cutbag_vs2"], 7.5)
        self.assertGreater(vendi["schur_cutbag_min_eig"], 0.70)
        scores = self.bundle["gate_scores"]
        self.assertEqual(scores["naive_scalar_collapse_bps"], 0)
        self.assertEqual(scores["w137_rejected_bps"], 0)
        self.assertGreaterEqual(scores["certified_w136_bps"], 66000)
        self.assertLessEqual(scores["certified_w136_bps"], 75000)

    def test_07_monotone_and_supermodular_synergy_parity_with_lean(self) -> None:
        low = zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 4, 4, 4400, 3000)
        high = zarankiewicz_w136_unconditional_vendi_gate_bps(136, 179, 2, 4, 4, 4500, 3000)
        # Crossing vs1_milli = 4500 activates the 2000-bps synergy bonus
        self.assertGreaterEqual(high - low, 2000)
        saturated = zarankiewicz_w136_unconditional_vendi_gate_bps(131, 179, 2, 4, 4, 20000, 20000)
        self.assertEqual(saturated, 75000)


if __name__ == "__main__":
    unittest.main()
