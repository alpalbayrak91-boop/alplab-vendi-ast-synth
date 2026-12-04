# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and formal-parity tests for `bragg_chebyshev_tmm_vendi_gate` and
`formal/AcousticBraggTmmUnimodularProof.lean`.
"""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth.bragg_chebyshev_tmm_vendi_gate import (
    LosslessTMM,
    PolyZ,
    audit_acoustic_bragg_lean_certificate,
    bilayer_quarter_scaled,
    cassini_poly,
    cheb_poly_s,
    cheb_s_int,
    defect_cavity_general_scaled,
    select_diverse_bragg_vendi_candidates,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestBraggChebyshevTmmVendiGate(unittest.TestCase):
    def test_01_polyz_ring_homomorphism_and_exact_cassini_identity(self) -> None:
        p = PolyZ((3, -2, 5))
        q = PolyZ((-1, 4, 0, 2))
        for x in range(-6, 7):
            self.assertEqual(p.add(q).eval(x), p.eval(x) + q.eval(x))
            self.assertEqual(p.sub(q).eval(x), p.eval(x) - q.eval(x))
            self.assertEqual(p.mul(q).eval(x), p.eval(x) * q.eval(x))
            self.assertEqual(p.shift().eval(x), x * p.eval(x))
            self.assertEqual(p.scale(-3).eval(x), -3 * p.eval(x))

        for n in range(0, 12):
            # Coefficient-level polynomial Cassini identity in Z[X]: S_n^2 + S_{n+1}^2 - X S_n S_{n+1} == 1
            self.assertEqual(cassini_poly(n), PolyZ.const(1))
            sn = cheb_poly_s(n)
            for t in (-5, -2, -1, 0, 1, 2, 5):
                self.assertEqual(sn.eval(t), cheb_s_int(t, n))

    def test_02_unimodular_abeles_stopband_and_defect_cavity_invariants(self) -> None:
        z0 = 3
        for trace_val in (-4, -3, -2, 2, 3, 5):
            mat = LosslessTMM.from_unimodular_trace(trace_val=trace_val, d_asym=2)
            self.assertEqual(mat.det, 1)
            self.assertEqual(mat.tr, trace_val)
            base_refl = mat.num_sq_scaled(z0, z0)
            self.assertGreater(base_refl, 0)
            prev = 0
            for n in range(1, 7):
                mn = mat.pow(n)
                self.assertEqual(mn.det, 1)
                self.assertEqual(mn.num_sq_scaled(z0, z0) + 4 * z0 * z0, mn.denom_sq_scaled(z0, z0))
                sn_val = cheb_poly_s(n).eval(trace_val)
                cur = mn.num_sq_scaled(z0, z0)
                self.assertEqual(cur, (sn_val * sn_val) * base_refl)
                self.assertGreater(cur, prev)
                prev = cur

        # Defect-cavity zd and harmonic k invariance: exact zero reflection vs strictly positive plain mirror
        for m in (1, 2, 3):
            for zd in (1, 4, 9):
                for k_harm in (0, 1, 2, 3):
                    cav = defect_cavity_general_scaled(z1=2, z2=5, zd=zd, m=m, k=k_harm)
                    self.assertEqual(cav.num_sq_scaled(z0, z0), 0)
            plain = bilayer_quarter_scaled(2, 5).pow(2 * m)
            self.assertGreater(plain.num_sq_scaled(z0, z0), 0)

    def test_03_konu4_vendi_ast_diversity_beats_clone_cluster(self) -> None:
        pool = {
            "cand_00_incumbent": "def f(x):\n    return x + 1 if x > 0 else x - 1\n",
            "cand_01_clone_a": "def f(y):\n    return y + 1 if y > 0 else y - 1\n",
            "cand_02_clone_b": "def g(z):\n    return z + 1 if z > 0 else z - 1\n",
            "cand_03_loop_acc": (
                "def f(xs):\n"
                "    acc = 0\n"
                "    for v in xs:\n"
                "        acc = acc * 3 + (v % 5)\n"
                "    return acc\n"
            ),
            "cand_04_bit_guard": (
                "def f(a, b):\n"
                "    if a >= b and (a ^ b) > 1:\n"
                "        return (a << 2) | (b & 3)\n"
                "    return max(a, b)\n"
            ),
        }
        res = select_diverse_bragg_vendi_candidates(
            pool,
            k=3,
            incumbent_id="cand_00_incumbent",
            z0=2,
        )
        self.assertEqual(len(res["selected_ids"]), 3)
        self.assertEqual(res["selected_ids"][0], "cand_00_incumbent")
        self.assertIn("cand_03_loop_acc", res["selected_ids"])
        self.assertIn("cand_04_bit_guard", res["selected_ids"])
        self.assertGreater(res["vendi_vs1"], res["naive_vendi_vs1"])
        self.assertGreater(res["vendi_vs2"], res["naive_vendi_vs2"])

    def test_04_lean_zero_classical_choice_and_zero_decide_certificate(self) -> None:
        cert = audit_acoustic_bragg_lean_certificate(REPO_ROOT, run_compiler=True, timeout_sec=60)
        self.assertTrue(cert["spdx_mit"])
        self.assertEqual(cert["chr36_count"], 0)
        self.assertEqual(cert["public_theorem_count"], 56)
        self.assertEqual(cert["print_axioms_count"], 56)
        self.assertTrue(cert["public_equals_printed"])
        self.assertEqual(cert["decide_tactic_count"], 0)
        self.assertEqual(cert["sorry_token_count"], 0)
        self.assertEqual(cert["custom_axiom_decl_count"], 0)
        if cert["compiler_checked"]:
            self.assertEqual(cert["axiom_lines_parsed"], 56)
            self.assertEqual(cert["classical_choice_count"], 0)
            self.assertEqual(cert["quot_sound_count"], 0)
            self.assertEqual(cert["sorry_ax_count"], 0)
            self.assertEqual(cert["of_reduce_bool_count"], 0)


if __name__ == "__main__":
    unittest.main()
