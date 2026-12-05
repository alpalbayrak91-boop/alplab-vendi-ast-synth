# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit test suite for dold_gauss_attractor_vendi_ast_v75 (KONU-4 + IS-GUNDEM-02).

Currency hygiene: 0.00 USD (zero ASCII-36 symbols).
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if SRC_DIR.is_dir() and str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

try:
    from alplab_vendi_ast_synth import dold_gauss_attractor_vendi_ast_v75 as mod
except ImportError:
    import dold_gauss_attractor_vendi_ast_v75 as mod  # type: ignore[no-redef]


class TestDoldGaussAttractorVendiAstV75(unittest.TestCase):
    def test_pure_core_gate_zero_co_names(self) -> None:
        self.assertEqual(mod.dold_necklace_residue_gate.__code__.co_names, ())
        self.assertFalse(mod.dold_necklace_residue_gate(10, 0))
        self.assertFalse(mod.dold_necklace_residue_gate(10, -2))
        self.assertTrue(mod.dold_necklace_residue_gate(254, 2))
        self.assertFalse(mod.dold_necklace_residue_gate(255, 2))

    def test_mobius_and_divisors(self) -> None:
        self.assertEqual(mod.mobius_int(1), 1)
        self.assertEqual(mod.mobius_int(2), -1)
        self.assertEqual(mod.mobius_int(6), 1)
        self.assertEqual(mod.mobius_int(12), 0)
        self.assertEqual(mod.mobius_int(30), -1)
        self.assertEqual(mod.divisors_of(12), (1, 2, 3, 4, 6, 12))
        with self.assertRaises(ValueError):
            mod.mobius_int(0)
        with self.assertRaises(ValueError):
            mod.divisors_of(0)

    def test_oeis_a158110_exact_integrality_and_terms(self) -> None:
        cert = mod.certify_dold_gauss_ast(
            "OEIS_A158110_q2_m3",
            "def seq_a158110(n):\n    return 2 ** (n ** 3)\n",
            max_order=4,
        )
        self.assertTrue(cert.is_integral)
        self.assertIsNone(cert.first_defect_order)
        self.assertEqual(cert.defect_primes, ())
        self.assertEqual(
            tuple(int(x) for x in cert.necklace_exponents),
            (2, 127, 44739242, 4611686018427387840),
        )
        self.assertEqual(
            tuple(int(x) for x in cert.exp_series_coeffs),
            (1, 2, 130, 44739500, 4611686018516874838),
        )

    def test_oeis_a158110_degenerate_regimes_q0_and_m0(self) -> None:
        cert_q0 = mod.certify_dold_gauss_ast(
            "OEIS_A158110_q0_m3",
            "def seq_q0(n):\n    return 0 ** (n ** 3)\n",
            max_order=6,
        )
        self.assertTrue(cert_q0.is_integral)
        self.assertEqual(tuple(int(x) for x in cert_q0.exp_series_coeffs), (1, 0, 0, 0, 0, 0, 0))

        cert_m0 = mod.certify_dold_gauss_ast(
            "OEIS_A158110_q3_m0",
            "def seq_m0(n):\n    return 3 ** (n ** 0)\n",
            max_order=5,
        )
        self.assertTrue(cert_m0.is_integral)
        self.assertEqual(tuple(int(x) for x in cert_m0.exp_series_coeffs), (1, 3, 6, 10, 15, 21))

    def test_counterfeit_sequence_detects_exact_prime_defect(self) -> None:
        cert_bad = mod.certify_dold_gauss_ast(
            "COUNTERFEIT_QUAD_PLUS_ONE",
            "def seq_bad(n):\n    return n * n + 1\n",
            max_order=6,
        )
        self.assertFalse(cert_bad.is_integral)
        self.assertEqual(cert_bad.first_defect_order, 2)
        self.assertEqual(cert_bad.defect_primes, (2,))
        self.assertEqual(cert_bad.exp_series_coeffs[2], Fraction(9, 2))

    def test_ast_whitelist_blocks_impure_calls(self) -> None:
        with self.assertRaises(ValueError):
            mod.certify_dold_gauss_ast(
                "IMPURE_IMPORT",
                "def bad(n):\n    return __import__('os').getpid()\n",
                max_order=3,
            )

    def test_a100434_coupled_parity_identities(self) -> None:
        rep = mod.verify_coupled_parity_a100434(horizon=250)
        self.assertTrue(rep["conjecture1_holds"])
        self.assertTrue(rep["conjecture2_holds"])
        self.assertTrue(rep["conjecture3_holds"])
        self.assertTrue(rep["d_all_even"])
        self.assertEqual(rep["initial_b"], (3, 1, -17, -7, 99, 41, -577, -239))

    def test_a103311_period5_signed_fibonacci(self) -> None:
        rep = mod.verify_period5_fib_a103311(horizon=250)
        self.assertTrue(rep["closed_form_exact"])
        self.assertEqual(rep["zero_residue_class_mod5"], 3)
        self.assertEqual(rep["sample_witness_fib_indices"][:6], (0, 1, 1, 0, 3, 5))

    def test_a100478_pentanacci_pi_basin_and_primorial_30030(self) -> None:
        basin = mod.analyze_pentanacci_pi_basin()
        self.assertEqual(basin.delay_order, 5)
        self.assertEqual(basin.trapping_interval, (66, 72))
        self.assertEqual(basin.initial_box_cardinality, 16807)
        self.assertEqual(len(basin.lower_escalation_chain) - 1, 18)
        self.assertEqual(len(basin.contraction_profile) - 1, 14)
        self.assertEqual(basin.fixed_points, (66, 67, 68, 70, 71, 72))
        self.assertEqual(basin.excluded_window_values, (69,))
        self.assertEqual(basin.primorial_modulus, 30030)
        self.assertEqual(basin.primorial_totient_density, Fraction(192, 1001))
        self.assertLess(basin.primorial_totient_density, Fraction(1, 5))

    def test_upstream_signature_parity_auditor(self) -> None:
        up_hdr = "theorem conjecture (q m n : ℕ) : ∃ z : ℤ, coeff n (subst (logSeries q m) (exp ℚ)) = z"
        good_src = f"-- clean proof\n{up_hdr} := by\n  exact ⟨0, rfl⟩\n"
        bad_src = "theorem conjecture_Proxy (q : ℕ) : True := by\n  sorry\n"

        ok_audit = mod.audit_upstream_fc_signature_parity("OeisA158110.conjecture", up_hdr, good_src)
        self.assertTrue(ok_audit.exact_header_match)
        self.assertFalse(ok_audit.uses_proxy_def)
        self.assertEqual(ok_audit.forbidden_tokens_found, ())

        bad_audit = mod.audit_upstream_fc_signature_parity("OeisA158110.conjecture", up_hdr, bad_src)
        self.assertFalse(bad_audit.exact_header_match)
        self.assertTrue(bad_audit.uses_proxy_def)
        self.assertIn("sorry", bad_audit.forbidden_tokens_found)

    def test_vendi_pareto_cohort_gates_and_sybil_rejection(self) -> None:
        pool = mod.build_canonical_dold_attractor_operator_pool()
        cohort = mod.select_vendi_pareto_cohort(pool, cohort_size=6)
        self.assertGreaterEqual(cohort.vs1_subtree_diversity, 3.0)
        self.assertGreaterEqual(cohort.vs2_centered_residual_diversity, 3.0)
        self.assertNotIn("OP_DOLD_POWER_TOWER_SYBIL", cohort.selected_ids)
        self.assertTrue(cohort.pure_gate_zero_co_names)
        self.assertEqual(cohort.ascii36_count, 0)

    def test_zero_ascii36_across_module_and_test_file(self) -> None:
        with open(mod.__file__, "r", encoding="utf-8") as fh:
            self.assertEqual(fh.read().count(chr(36)), 0)
        with open(__file__, "r", encoding="utf-8") as fh:
            self.assertEqual(fh.read().count(chr(36)), 0)

    def test_full_benchmark_suite_entrypoint(self) -> None:
        res = mod.run_v75_benchmark_suite()
        self.assertTrue(res["a158110_integral"])
        self.assertFalse(res["counterfeit_integral"])
        self.assertGreaterEqual(float(res["vendi_vs1"]), 3.0)
        self.assertGreaterEqual(float(res["vendi_vs2"]), 3.0)


if __name__ == "__main__":
    unittest.main()
