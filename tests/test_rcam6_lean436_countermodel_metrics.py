# SPDX-License-Identifier: MIT
"""Pytest suite for RCAM-6 Lean 4.36.0 Reproducible Countermodel Audit Metrics."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import random
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(ROOT / "src" / "alplab_vendi_ast_synth") not in sys.path:
    sys.path.insert(0, str(ROOT / "src" / "alplab_vendi_ast_synth"))

from rcam6_lean436_countermodel_metrics import (
    CountermodelAuditCase,
    audit_kernel_and_prefix_soundness,
    audit_lean436_vacuity_v25_hardened,
    build_benchmark_26_cases,
    evaluate_rcam6_suite,
    exact_clopper_pearson_upper_bps,
    gate_rcam_bps,
    run_ablation_comparison,
    witness_minimality_bps,
)


class TestRcam6CountermodelMetrics(unittest.TestCase):
    def test_01_zero_chr36_and_usd_compliance(self) -> None:
        for rel in (
            "src/alplab_vendi_ast_synth/rcam6_lean436_countermodel_metrics.py",
            "tests/test_rcam6_lean436_countermodel_metrics.py",
            "formal/ProofGateLean436CountermodelAuditMetrics.lean",
        ):
            p = ROOT / rel
            if p.is_file():
                self.assertEqual(p.read_bytes().count(36), 0, f"Found chr(36) in {rel}")

    def test_02_sybil_inflation_exposed_on_v24_baseline(self) -> None:
        ablation = run_ablation_comparison()
        v24 = ablation["v24_baseline_26"]
        self.assertEqual(v24["m1_exact_confusion"]["recall_q"], "3/4")
        self.assertEqual(v24["m1_exact_confusion"]["recall_bps"], 7500)
        self.assertEqual(v24["m2_structural_diversity"]["distinct_positive_classes"], 6)
        self.assertEqual(v24["m2_structural_diversity"]["r_eff_q"], "1/6")
        self.assertEqual(v24["m2_structural_diversity"]["r_eff_bps"], 1666)
        self.assertEqual(v24["m2_structural_diversity"]["sybil_inflation_bps"], 5834)
        self.assertEqual(v24["m2_structural_diversity"]["vendi_q2_q"], "40/23")
        self.assertEqual(v24["m6_reproducibility_and_gate"]["gate_rcam_bps"], -26000)

    def test_03_v25_closes_all_five_vacuity_escapes_zero_fpr(self) -> None:
        suite = build_benchmark_26_cases()
        for c in suite:
            flagged = audit_lean436_vacuity_v25_hardened(c.lean_source) is not None
            self.assertEqual(flagged, c.has_escape, f"Mismatch on {c.case_id}")

        ablation = run_ablation_comparison()
        v25_k6 = ablation["v25_hardened_26_k6"]
        self.assertEqual(v25_k6["m1_exact_confusion"]["precision_bps"], 10000)
        self.assertEqual(v25_k6["m1_exact_confusion"]["recall_bps"], 10000)
        self.assertEqual(v25_k6["m1_exact_confusion"]["mcc2_bps"], 10000)
        self.assertEqual(v25_k6["m2_structural_diversity"]["r_eff_bps"], 10000)
        self.assertEqual(v25_k6["m2_structural_diversity"]["sybil_inflation_bps"], 0)
        self.assertEqual(v25_k6["m3_clopper_pearson_95"]["p_max_95_bps"], 3931)
        self.assertFalse(v25_k6["m3_clopper_pearson_95"]["meets_5pct_n59_gate"])

    def test_04_clopper_pearson_sharp_threshold_n5_and_n59(self) -> None:
        self.assertEqual(exact_clopper_pearson_upper_bps(5, Fraction(1, 20)), 4508)
        self.assertEqual(exact_clopper_pearson_upper_bps(58, Fraction(1, 20)), 504)
        self.assertEqual(exact_clopper_pearson_upper_bps(59, Fraction(1, 20)), 496)

        ablation = run_ablation_comparison()
        s60 = ablation["v25_stress_60_families"]
        self.assertEqual(s60["m2_structural_diversity"]["distinct_positive_classes"], 60)
        self.assertEqual(s60["m3_clopper_pearson_95"]["p_max_95_bps"], 488)
        self.assertTrue(s60["m3_clopper_pearson_95"]["meets_5pct_n59_gate"])

        v25_cert = ablation["v25_hardened_26_with_k60_cert"]
        self.assertEqual(v25_cert["m6_reproducibility_and_gate"]["gate_rcam_bps"], 35075)

    def test_05_prefix_freeze_and_axiom_tampering_blocked(self) -> None:
        orig = "set_option autoImplicit false\ntheorem t (n : Nat) : n + 0 = n := by omega\n#print axioms t\n"
        tampered = "set_option autoImplicit false\ntheorem t (n : Nat) : n + 0 = n ∧ True := by omega\n#print axioms t\n"
        c_tampered = CountermodelAuditCase(
            case_id="TAMPER_01",
            lean_source=tampered,
            has_escape=True,
            frozen_prefix_source=orig,
            printed_axioms=("Lean.ofReduceBool",),
        )
        res = audit_kernel_and_prefix_soundness(c_tampered)
        self.assertFalse(res["sound"])
        self.assertIn("STATEMENT_PREFIX_TAMPERED", res["reasons"])
        self.assertIn("FORBIDDEN_AXIOM:Lean.ofReduceBool", res["reasons"])

    def test_06_plausible_shrinking_witness_minimality_euler41(self) -> None:
        self.assertEqual(witness_minimality_bps(40, 40), 10000)
        self.assertEqual(witness_minimality_bps(40, 41040), 9)
        self.assertEqual(witness_minimality_bps(40, 39), 0)

    def test_07_permutation_invariant_deterministic_receipt(self) -> None:
        suite = build_benchmark_26_cases()
        flags = {c.case_id: (audit_lean436_vacuity_v25_hardened(c.lean_source) is not None) for c in suite}
        r1 = evaluate_rcam6_suite(suite, flags)
        shuffled = list(suite)
        rng = random.Random(20261128)
        rng.shuffle(shuffled)
        r2 = evaluate_rcam6_suite(shuffled, flags)
        self.assertEqual(
            r1["m6_reproducibility_and_gate"]["receipt_sha256"],
            r2["m6_reproducibility_and_gate"]["receipt_sha256"],
        )

    def test_08_supermodular_gate_monotonicity_and_hessian_two(self) -> None:
        self.assertEqual(gate_rcam_bps(0, 1, 90, 90, 90), -29000)
        self.assertEqual(gate_rcam_bps(1, 1, 59, 90, 90), -26000)
        self.assertEqual(gate_rcam_bps(True, 1, 90, 90, 90), -29000)
        self.assertEqual(gate_rcam_bps(1, 1, 60, 60, 60), 5600)
        self.assertEqual(gate_rcam_bps(1, 1, 100, 100, 100), 36800)
        for r in (60, 75, 98):
            for w in (60, 80, 98):
                c = 95
                g00 = gate_rcam_bps(1, 1, r, w, c)
                g10 = gate_rcam_bps(1, 1, r + 1, w, c)
                g01 = gate_rcam_bps(1, 1, r, w + 1, c)
                g11 = gate_rcam_bps(1, 1, r + 1, w + 1, c)
                self.assertGreater(g10, g00)
                self.assertGreater(g01, g00)
                self.assertEqual(g11 - g10 - g01 + g00, 2)


if __name__ == "__main__":
    unittest.main()
