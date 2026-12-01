#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 Erdos #97 Radial-Support & Vendi-AST synthesizer."""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from alplab_vendi_ast_synth.k4_erdos97_vendi_radial_support_synth import (  # noqa: E402
    QSqrt3,
    certify_danzer_nine_gon,
    compute_centered_ast_vendi_scores,
    default_erdos97_ast_operator_portfolio,
    k4_erdos97_radial_vendi_gate_bps,
    run_full_k4_erdos97_suite,
    verify_middle_levels_digit_margin,
)


class TestK4Erdos97VendiRadialSupportSynth(unittest.TestCase):
    def test_qsqrt3_exact_sign_discrimination(self) -> None:
        near_pos = QSqrt3(Fraction(26503, 15299), Fraction(-1, 1))
        self.assertTrue(near_pos.is_strictly_positive())
        self.assertFalse(near_pos.is_strictly_negative())
        self.assertFalse(QSqrt3.of(0, 0).is_strictly_positive())

    def test_danzer_nine_gon_convex_and_equidistant(self) -> None:
        cert = certify_danzer_nine_gon()
        self.assertEqual(cert["vertex_count"], 9)
        self.assertTrue(cert["all_deg_at_least_3"])
        self.assertEqual(cert["strict_support_pairs"], 72)
        self.assertTrue(cert["convex_indep_certified"])

    def test_middle_levels_digit_margin_d2_to_d5(self) -> None:
        expected = [
            (2, 6, 6, 19, 599, 433),
            (3, 20, 30, 471, 374351, 97209),
            (4, 70, 140, 11731, 233968151, 13212529),
            (5, 252, 630, 293031, 146230063151, 1677975129),
        ]
        for d, exp_v, exp_e, exp_dx, exp_dt, exp_slack in expected:
            res = verify_middle_levels_digit_margin(d)
            self.assertTrue(res["ok"])
            self.assertEqual(res["vertex_count"], exp_v)
            self.assertEqual(res["edge_count"], exp_e)
            self.assertEqual(res["closed_dx"], exp_dx)
            self.assertEqual(res["closed_dt"], exp_dt)
            self.assertEqual(res["sharp_slack_46x2_minus_27t"], exp_slack)

    def test_centered_vendi_rescues_context_cone_collapse(self) -> None:
        scores = compute_centered_ast_vendi_scores(default_erdos97_ast_operator_portfolio())
        self.assertLess(scores["uncentered_vs1"], 2.0)
        self.assertGreaterEqual(scores["centered_vs1"], 4.5)
        self.assertGreaterEqual(scores["centered_vs2"], 3.4)

    def test_pure_ast_gate_zero_conames_and_bounds(self) -> None:
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps.__code__.co_names, ())
        suite = run_full_k4_erdos97_suite()
        self.assertTrue(suite["co_names_empty"])
        self.assertGreaterEqual(suite["gate_bps"], 52000)
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps(71, 1, 55000, 48000, 1), 0)
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps(72, 0, 55000, 48000, 1), 0)
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps(72, 1, 29999, 48000, 1), 0)
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps(72, 1, 55000, 24999, 1), 0)
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps(72, 1, 55000, 48000, 0), 0)
        self.assertEqual(k4_erdos97_radial_vendi_gate_bps(True, 1, 55000, 48000, 1), 0)

    def test_kural3_zero_chr36(self) -> None:
        mod_file = SRC / "alplab_vendi_ast_synth" / "k4_erdos97_vendi_radial_support_synth.py"
        self.assertNotIn(chr(36), mod_file.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), pathlib.Path(__file__).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
