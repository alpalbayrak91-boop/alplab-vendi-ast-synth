# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 OQP23 Hesse SIC-POVM, Erdos #210 f(7)=3, Erdos #21 |V|=15..20, and Extraction-Gym v7.1.0 auditor."""
from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src" / "alplab_vendi_ast_synth") not in sys.path:
    sys.path.insert(0, str(ROOT / "src" / "alplab_vendi_ast_synth"))

import konu4_oqp23_e210_e21_extraction_gym_auditor as m


class TestKonu4Oqp23E210E21ExtractionGymAuditor(unittest.TestCase):
    def test_01_oqp23_hesse_sic_povm_invariants(self) -> None:
        res = m.audit_oqp23_hesse_sic_povm()
        self.assertEqual(res["dimension"], 3)
        self.assertEqual(res["num_vectors"], 9)
        self.assertEqual(res["ordered_distinct_pairs"], 72)
        self.assertTrue(res["all_normalized_eq_1"])
        self.assertTrue(res["all_pairwise_overlap_eq_one_fourth"])
        self.assertEqual(res["tight_frame_total_scaled4"], 108)
        self.assertTrue(res["tight_frame_identity_holds"])

    def test_02_erdos210_seven_kelly_moser_and_lower_bounds(self) -> None:
        res = m.audit_erdos210_seven()
        self.assertEqual(res["n"], 7)
        self.assertEqual(res["f_7"], 3)
        self.assertEqual(res["collinear_triples_count"], 6)
        self.assertEqual(res["ordinary_pairs_count"], 3)
        self.assertEqual(res["pair_partition_21"], 21)
        self.assertEqual(res["ordinary_pairs"], [(3, 4), (3, 5), (4, 5)])
        self.assertEqual(res["heavy_line_lower_bounds"], {4: 6, 5: 8, 6: 6})
        self.assertTrue(res["all_lower_bounds_ge_3"])

    def test_03_erdos21_twelve_five_v20_elimination_and_v19_bounds(self) -> None:
        res = m.audit_erdos21_twelve_five_profiles()
        self.assertEqual(res["total_handshake_profiles_v15_to_21"], 46)
        self.assertEqual(res["analytically_eliminated_profiles"], 24)
        self.assertEqual(res["surviving_profiles_count"], 22)
        self.assertEqual(res["v20_surviving"], 0)
        self.assertEqual(res["v21_surviving"], 0)
        self.assertEqual(res["v19_n4_range"], [4, 9])

    def test_04_extraction_gym_v710_10_dataset_zero_gap(self) -> None:
        res = m.audit_extraction_gym_v710()
        self.assertEqual(res["datasets_count"], 10)
        self.assertEqual(res["faster_greedy_dag_total"], 32318)
        self.assertEqual(res["tw4_dp_coupled_dag_total"], 31005)
        self.assertEqual(res["dual_lb_total"], 31005)
        self.assertEqual(res["aggregate_gain_vs_greedy"], 1313)
        self.assertEqual(res["max_dual_gap"], 0)
        self.assertEqual(res["box4_lagrangian_sum"], 1635)

    def test_05_pure_ast_6ring_gate_and_vendi_and_kural3_hygiene(self) -> None:
        g = m.pure_ast_konu4_oqp23_e210_6ring_gate
        self.assertEqual(g.__code__.co_names, ())
        self.assertEqual(g(True, 80, 80, 80, 80, 80), -38000)
        self.assertEqual(g(80.0, 80, 80, 80, 80, 80), -36000)  # type: ignore[arg-type]
        self.assertEqual(g(101, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(g(58, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(g(80, 80, 80, 80, 80, 80), 171600)
        self.assertEqual(g(59, 59, 59, 59, 59, 59), 111687)
        hessian = g(81, 81, 80, 80, 80, 80) - g(81, 80, 80, 80, 80, 80) - g(80, 81, 80, 80, 80, 80) + g(80, 80, 80, 80, 80, 80)
        self.assertEqual(hessian, 2)

        vendi = m.compute_pillar_vendi_scores()
        self.assertGreaterEqual(vendi["VS_1"], 3.4)
        self.assertGreaterEqual(vendi["qVS_2"], 3.1)

        for rel in (
            "formal/Konu4Oqp23HesseErdos210AndExtractionGymSoundness.lean",
            "tools/konu4_oqp23_e210_e21_extraction_gym_auditor.py",
            "tests/test_konu4_oqp23_e210_e21_extraction_gym_auditor.py",
        ):
            p = ROOT / rel
            if p.is_file():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
