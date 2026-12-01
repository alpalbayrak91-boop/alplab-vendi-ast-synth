#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit test suite for FormalConjectures AST-Parity & Transitive Vendi Gate v2.0.0."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import fc_upstream_ast_parity_vendi_gate_v2 as g2  # noqa: E402


class TestFcUpstreamAstParityVendiGateV2(unittest.TestCase):
    def test_d3_guillemet_namespace_splitter_and_parser(self) -> None:
        parts = g2.split_lean_namespace_guillemet_safe("Arxiv.«2604.08040».Sub")
        self.assertEqual(parts, ["Arxiv", "«2604.08040»", "Sub"])

        src = (
            "namespace Arxiv.«2604.08040»\n"
            "noncomputable def cyc : ℕ := Nat.card {H : Subgroup G // IsCyclic H}\n"
            "theorem cyc_alternatingGroup_five : cyc (alternatingGroup (Fin 5)) = 32 := by sorry\n"
            "end Arxiv.«2604.08040»\n"
        )
        decls, saw_taslak = g2.parse_lean_declarations_v2(src)
        self.assertFalse(saw_taslak)
        names = [d.full_name for d in decls]
        self.assertIn("Arxiv.«2604.08040».cyc", names)
        self.assertIn("Arxiv.«2604.08040».cyc_alternatingGroup_five", names)

    def test_d1_private_and_transitive_sorry_and_decide_closure(self) -> None:
        upstream = {
            "OEIS/368630.lean": (
                "namespace OeisA368630\n"
                "lemma exists_unique_sequence : ∃! f : ℕ → ℕ, f 1 = 2 := by sorry\n"
                "noncomputable def a : ℕ → ℕ := Classical.choose exists_unique_sequence.exists\n"
                "lemma a_spec : a 1 = 2 := (Classical.choose_spec exists_unique_sequence.exists).1\n"
                "theorem a_1 : a 1 = 2 := by sorry\n"
                "end OeisA368630\n"
            )
        }
        cand_transitive_sorry = (
            "namespace OeisA368630\n"
            "theorem a_1 : a 1 = 2 := a_spec\n"
            "end OeisA368630\n"
        )
        ax_out = "'OeisA368630.a_1' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        rep = g2.verify_upstream_declaration_parity_v2(
            upstream_sources=upstream,
            candidate_source=cand_transitive_sorry,
            target_theorems=["OeisA368630.a_1"],
            print_axioms_stdout=ax_out,
        )
        self.assertFalse(rep["all_allowed"])
        v0 = rep["verdicts"][0]
        self.assertFalse(v0["sorry_free"])
        self.assertTrue(any(d.startswith("TRANSITIVE_SORRY_TAINT:") for d in v0["defects"]))

        # Private helper decide must also be caught
        upstream_clean = {
            "Demo.lean": (
                "namespace Demo\n"
                "theorem t1 : 1 + 1 = 2 := by sorry\n"
                "end Demo\n"
            )
        }
        cand_priv_decide = (
            "namespace Demo\n"
            "private lemma h_priv : 1 + 1 = 2 := by decide\n"
            "theorem t1 : 1 + 1 = 2 := h_priv\n"
            "end Demo\n"
        )
        rep_priv = g2.verify_upstream_declaration_parity_v2(
            upstream_sources=upstream_clean,
            candidate_source=cand_priv_decide,
            target_theorems=["Demo.t1"],
            print_axioms_stdout="'Demo.t1' does not depend on any axioms\n",
        )
        self.assertFalse(rep_priv["all_allowed"])
        self.assertEqual(rep_priv["verdicts"][0]["decide_mode"], "UNDISCLOSED_DECIDE")

    def test_d2_inductive_constructor_mutation_rejected(self) -> None:
        upstream = {
            "Mathoverflow/75792.lean": (
                "namespace Mathoverflow75792\n"
                "inductive Reachable : ℕ → ℕ → Prop\n"
                "  | one : Reachable 1 1\n"
                "theorem complexity_three_pow : ∀ n : ℕ, 0 < n → Reachable n n := by sorry\n"
                "end Mathoverflow75792\n"
            )
        }
        cand_mutated = (
            "namespace Mathoverflow75792\n"
            "inductive Reachable : ℕ → ℕ → Prop\n"
            "  | one : Reachable 1 1\n"
            "  | cheat (m n : ℕ) : Reachable m n\n"
            "theorem complexity_three_pow : ∀ n : ℕ, 0 < n → Reachable n n := fun n _ => Reachable.cheat n n\n"
            "end Mathoverflow75792\n"
        )
        rep = g2.verify_upstream_declaration_parity_v2(
            upstream_sources=upstream,
            candidate_source=cand_mutated,
            target_theorems=["Mathoverflow75792.complexity_three_pow"],
            print_axioms_stdout="'Mathoverflow75792.complexity_three_pow' does not depend on any axioms\n",
        )
        self.assertFalse(rep["all_allowed"])
        self.assertIn("Mathoverflow75792.Reachable", rep["decl_mismatches"])

    def test_d4_macro_decide_smuggling_and_token_boundary(self) -> None:
        upstream = {
            "M.lean": "namespace M\ntheorem thm : 2 + 2 = 4 := by sorry\nend M\n"
        }
        cand = (
            "namespace M\n"
            'macro "sneak_tac" : tactic => `(tactic| decide)\n'
            "theorem thm : 2 + 2 = 4 := by sneak_tac\n"
            "end M\n"
        )
        rep = g2.verify_upstream_declaration_parity_v2(
            upstream_sources=upstream,
            candidate_source=cand,
            target_theorems=["M.thm"],
            print_axioms_stdout="'M.thm' does not depend on any axioms\n",
        )
        self.assertFalse(rep["all_allowed"])
        self.assertEqual(rep["verdicts"][0]["decide_mode"], "UNDISCLOSED_DECIDE")
        self.assertFalse(g2._token_matches_marker("coloring", "ring"))
        self.assertTrue(g2._token_matches_marker("ring", "ring"))

    def test_six_orthogonal_targets_vendi_and_clone_collapse(self) -> None:
        clone_src = (
            "namespace C\n"
            "theorem a : 1 = 1 := by ring\n"
            "theorem b : 2 = 2 := by ring\n"
            "end C\n"
        )
        clone_div = g2.compute_tactic_schur_vendi_diversity_v2(
            clone_src, ["C.a", "C.b"], {"C.a": "C.lean", "C.b": "C.lean"}
        )
        self.assertAlmostEqual(clone_div["schur_vs1"], 1.0, places=5)
        self.assertAlmostEqual(clone_div["schur_vs2"], 1.0, places=5)

        six_src = (
            "namespace Mathoverflow75792\n"
            "private lemma h1 : True := by induction n; ring; nlinarith; omega\n"
            "theorem complexity_three_pow : True := by exact Reachable.complexity_eq h1 cube_bound\n"
            "end Mathoverflow75792\n"
            "namespace Mathoverflow17560\n"
            "theorem mathoverflow_17560.variants.all_nats : True := by exact exists_hasDerivAt_eq_slope HasDerivAt fwdDiff Nat.floor\n"
            "end Mathoverflow17560\n"
            "namespace Erdos999\n"
            "theorem erdos_999.variants.easy_direction : True := by exact measure_limsup_atTop_eq_zero volume_Ioo totient Summable\n"
            "end Erdos999\n"
            "namespace Erdos1032\n"
            "theorem erdos_1032.variants.dirac_six : True := by exact SimpleGraph Colorable IsCriticalEdge deleteEdges frequently_atTop\n"
            "end Erdos1032\n"
            "namespace OeisA358684\n"
            "theorem a_7 : True := by exact ZMod Units.mk0 orderOf_dvd_card fermatNumber minFac log2\n"
            "end OeisA358684\n"
            "namespace Arxiv.«2604.08040»\n"
            "theorem cyc_alternatingGroup_five : True := by exact alternatingGroup Subgroup IsCyclic zpowers Equiv Function.Bijective decide\n"
            "end Arxiv.«2604.08040»\n"
        )
        targets = [
            "Mathoverflow75792.complexity_three_pow",
            "Mathoverflow17560.mathoverflow_17560.variants.all_nats",
            "Erdos999.erdos_999.variants.easy_direction",
            "Erdos1032.erdos_1032.variants.dirac_six",
            "OeisA358684.a_7",
            "Arxiv.«2604.08040».cyc_alternatingGroup_five",
        ]
        fmap = {
            targets[0]: "FormalConjectures/Mathoverflow/75792.lean",
            targets[1]: "FormalConjectures/Mathoverflow/17560.lean",
            targets[2]: "FormalConjectures/ErdosProblems/999.lean",
            targets[3]: "FormalConjectures/ErdosProblems/1032.lean",
            targets[4]: "FormalConjectures/OEIS/358684.lean",
            targets[5]: "FormalConjectures/Arxiv/2604.08040/Conjecture5_5.lean",
        }
        div6 = g2.compute_tactic_schur_vendi_diversity_v2(six_src, targets, fmap)
        self.assertTrue(div6["meets_konu4_vendi_3_0"])
        self.assertGreaterEqual(div6["schur_vs1"], 4.5)
        self.assertGreaterEqual(div6["schur_vs2"], 4.0)

    def test_gate6_pure_ast_and_math_auditors_and_kural3_hygiene(self) -> None:
        contract = g2.verify_pure_ast_gate_v2_contract()
        self.assertTrue(contract["co_names_empty"])
        self.assertTrue(contract["zero_calls_loops_imports"])
        self.assertEqual(contract["min_valid_bps"], 40800)
        self.assertEqual(contract["max_valid_bps"], 120000)
        self.assertEqual(contract["bool_penalty_bps"], -38000)
        self.assertEqual(contract["float_penalty_bps"], -38000)
        self.assertEqual(contract["adjacent_hessian_bps"], 2)
        self.assertEqual(contract["nonadjacent_hessian_bps"], 0)

        mo75792 = g2.audit_mo75792_mahler_popken_dp(81)
        self.assertEqual(mo75792["a005245_prefix_12"], [1, 2, 3, 4, 5, 5, 6, 6, 6, 7, 8, 7])
        self.assertEqual(mo75792["three_pow_1_to_4"], [3, 6, 9, 12])
        self.assertTrue(mo75792["three_powers_exact_3n"])
        self.assertEqual(mo75792["five_pow_six_witness_value"], 15625)
        self.assertEqual(mo75792["five_pow_six_upper_complexity"], 29)

        oeis = g2.audit_oeis_a358684_and_pocklington_chain()
        self.assertEqual(oeis["a358684_0_to_7"], [0, 0, 0, 0, 0, 23, 46, 73])
        self.assertTrue(oeis["f7_exact_product"])
        self.assertTrue(oeis["pocklington_6_links_valid"])

        a5 = g2.audit_arxiv2604_a5_cyclic_subgroups()
        self.assertEqual(a5["card_a5"], 60)
        self.assertEqual(a5["cyc_a5"], 32)
        self.assertEqual(a5["counts_by_order"], {"1": 1, "2": 15, "3": 10, "5": 6})

        e1038 = g2.audit_erdos1038_two_root_endpoint_barrier(400)
        self.assertTrue(e1038["strictly_above_1_835_target"])
        self.assertAlmostEqual(e1038["min_sublevel_measure_two_root_family"], 1.871565, places=4)

        # KURAL-3 chr(36) == 0 hygiene check across our created files
        for rel in (
            "src/alplab_vendi_ast_synth/fc_upstream_ast_parity_vendi_gate_v2.py",
            "tests/test_fc_upstream_ast_parity_vendi_gate_v2.py",
            "formal/FcUpstreamVendiGateV2TransitiveParitySoundness.lean",
        ):
            p = REPO_ROOT / rel
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"), f"chr(36) found in {rel}")


if __name__ == "__main__":
    unittest.main()
