#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""Unit and adversarial red-team test suite for fc_upstream_ast_parity_vendi_gate."""

from __future__ import annotations

import pathlib
import sys
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
for _cand in (_HERE, _HERE.parent, _HERE.parent / "src" / "alplab_vendi_ast_synth", _HERE.parent / "tools"):
    if _cand.is_dir() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

try:
    from alplab_vendi_ast_synth.fc_upstream_ast_parity_vendi_gate import (
        compute_erdos359_a002048_prefix,
        compute_tactic_schur_vendi_diversity,
        gate6_fc_vendi_bps,
        parse_lean_declarations,
        verify_firstproof4_n2_identity_and_n3_obstruction,
        verify_pure_ast_gate_contract,
        verify_upstream_declaration_parity,
    )
except ImportError:
    from fc_upstream_ast_parity_vendi_gate import (  # type: ignore[no-redef]
        compute_erdos359_a002048_prefix,
        compute_tactic_schur_vendi_diversity,
        gate6_fc_vendi_bps,
        parse_lean_declarations,
        verify_firstproof4_n2_identity_and_n3_obstruction,
        verify_pure_ast_gate_contract,
        verify_upstream_declaration_parity,
    )


UPSTREAM_FIRSTPROOF4_SNIPPET = """
namespace Arxiv.«2602.05192»
variable {F : Type} [Field F]
noncomputable def finiteAdditiveConvolution (n : ℕ) (p q : F[X]) : F[X] :=
  let c := fun k => ∑ ij ∈ antidiagonal (k : ℕ),
      ((n - ij.1)! * (n - ij.2)! : F) / (n ! * (n - k)! : F) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2)
  ∑ k ∈ range (n + 1), c k • X^(n - k)
local notation p " (⊞_"n ")" q:65  => finiteAdditiveConvolution n p q
@[category test, AMS 26]
theorem finiteAdditiveConvolution_degree (n : ℕ) (p q : ℝ[X])
  (hp : p.degree = n) (hq : q.degree = n):
    (p (⊞_n) q).degree = n := by
  sorry
noncomputable def Φ (p : ℝ[X]) : ℝ≥0∞ :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤
def FourProp (p q : ℝ[X]) (n : ℕ) : Prop :=
    p.degree = n → p.roots.card = n → q.degree = n  → q.roots.card = n → p.Monic → q.Monic →
    1 / Φ p + 1 / Φ q ≤ 1 / Φ (p (⊞_n) q)
@[category research solved, question, AMS 26]
theorem four_2 : ∀ (p q : ℝ[X]), FourProp p q 2 := by
  sorry
end Arxiv.«2602.05192»
"""

UPSTREAM_GOWERS_LONG_SNIPPET = """
namespace Arxiv.«1609.08688»
def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j
local infix:50 " <₂ " => lt₂
def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂
noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }
local notation "F" => maximalLength
@[category test, AMS 5]
theorem maximalLength_four : maximalLength 4 = 8 := by
  sorry
def tripleProduct {α : Type*} (a b : Fin 3 → α) : Fin 3 → α ×ₗ α :=
  fun i => toLex (a i, b i)
def sequenceProduct {α : Type*} (s t : List (Fin 3 → α)) : List (Fin 3 → α ×ₗ α) :=
  s.flatMap (fun a => List.map (tripleProduct a) t)
@[category research solved, AMS 5]
theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ F m := by
  sorry
@[category research solved, AMS 5]
theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  sorry
end Arxiv.«1609.08688»
"""

UPSTREAM_ERDOS359_SNIPPET = """
namespace Erdos359
def IsGoodFor (A : ℕ → ℕ) (n : ℕ) : Prop := A 0 = n ∧ StrictMono A ∧
  ∀ j, IsLeast
    {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m ≠ ∑ i ∈ Finset.Icc a b, A i}
    (A <| j + 1)
@[category test, AMS 11]
theorem erdos_359.variants.isGoodFor_1_low_values (A : ℕ → ℕ) (hA : IsGoodFor A 1) :
    A '' (Set.Iic 7) = {1, 2, 4, 5, 8, 10, 14, 15} := by
  sorry
end Erdos359
"""

PRINT_AXIOMS_CLEAN_6 = """
'Arxiv.«2602.05192».finiteAdditiveConvolution_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«2602.05192».four_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«1609.08688».maximalLength_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«1609.08688».maximalLength_pow_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
'Arxiv.«1609.08688».maximalLength_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos359.erdos_359.variants.isGoodFor_1_low_values' depends on axioms: [propext, Classical.choice, Quot.sound]
"""

TARGET_6 = (
    "Arxiv.«2602.05192».finiteAdditiveConvolution_degree",
    "Arxiv.«2602.05192».four_2",
    "Arxiv.«1609.08688».maximalLength_pow",
    "Arxiv.«1609.08688».maximalLength_pow_eventually",
    "Arxiv.«1609.08688».maximalLength_four",
    "Erdos359.erdos_359.variants.isGoodFor_1_low_values",
)


def _load_proved_lean() -> str:
    for candidate_path in (
        _HERE / "FcUpstreamSixSorriesZeroProxy20261130.lean",
        _HERE.parent / "formal" / "FcUpstreamSixSorriesZeroProxy20261130.lean",
    ):
        if candidate_path.is_file():
            return candidate_path.read_text(encoding="utf-8")
    raise FileNotFoundError("FcUpstreamSixSorriesZeroProxy20261130.lean not found")


class TestFcUpstreamAstParityVendiGate(unittest.TestCase):
    def test_01_verbatim_six_sorries_parity_and_axiom_hygiene(self) -> None:
        cand = _load_proved_lean()
        self.assertEqual(cand.count(chr(36)), 0)
        res = verify_upstream_declaration_parity(
            upstream_sources={
                "FirstProof4.lean": UPSTREAM_FIRSTPROOF4_SNIPPET,
                "sIncreasingrTuples.lean": UPSTREAM_GOWERS_LONG_SNIPPET,
                "359.lean": UPSTREAM_ERDOS359_SNIPPET,
            },
            candidate_source=cand,
            target_theorems=TARGET_6,
            print_axioms_stdout=PRINT_AXIOMS_CLEAN_6,
            disclosed_finite_decide=("Arxiv.«1609.08688».maximalLength_four",),
        )
        self.assertTrue(res["all_allowed"], res)
        self.assertEqual(res["allowed_count"], 6)
        self.assertEqual(res["zero_decide_symbolic_count"], 5)

    def test_02_schur_vendi_diversity_exceeds_konu4_target_vs_clone_collapse(self) -> None:
        cand = _load_proved_lean()
        file_map = {
            "Arxiv.«2602.05192».finiteAdditiveConvolution_degree": "FirstProof4",
            "Arxiv.«2602.05192».four_2": "FirstProof4",
            "Arxiv.«1609.08688».maximalLength_pow": "GowersLong",
            "Arxiv.«1609.08688».maximalLength_pow_eventually": "GowersLong",
            "Arxiv.«1609.08688».maximalLength_four": "GowersLong",
            "Erdos359.erdos_359.variants.isGoodFor_1_low_values": "Erdos359",
        }
        vendi = compute_tactic_schur_vendi_diversity(cand, TARGET_6, file_map)
        self.assertTrue(vendi["meets_konu4_vendi_3_0"], vendi)
        self.assertGreaterEqual(float(vendi["schur_vs1"]), 3.5)
        self.assertGreaterEqual(float(vendi["schur_vs2"]), 3.0)

        cloned_src = "\n".join(
            f"theorem t{idx} : 1 + 1 = 2 := by decide" for idx in range(6)
        )
        cloned_vendi = compute_tactic_schur_vendi_diversity(
            cloned_src,
            tuple(f"t{idx}" for idx in range(6)),
            {f"t{idx}": "SameFile" for idx in range(6)},
        )
        self.assertAlmostEqual(float(cloned_vendi["schur_vs1"]), 1.0, places=5)
        self.assertFalse(cloned_vendi["meets_konu4_vendi_3_0"])

    def test_03_rejects_proxy_type_and_def_mutation(self) -> None:
        cand = _load_proved_lean().replace("(p q : ℝ[X])", "(p q : ℚ[X])", 1)
        res = verify_upstream_declaration_parity(
            upstream_sources={"FirstProof4.lean": UPSTREAM_FIRSTPROOF4_SNIPPET},
            candidate_source=cand,
            target_theorems=("Arxiv.«2602.05192».finiteAdditiveConvolution_degree",),
            print_axioms_stdout=PRINT_AXIOMS_CLEAN_6,
        )
        self.assertFalse(res["all_allowed"])
        self.assertIn("SIGNATURE_OR_NAMESPACE_MISMATCH", res["verdicts"][0]["defects"])

    def test_04_rejects_focusing_dot_sorry_admit_and_taslak_skeleton(self) -> None:
        spoof = """
namespace Erdos359
def IsGoodFor (A : ℕ → ℕ) (n : ℕ) : Prop := A 0 = n ∧ StrictMono A ∧
  ∀ j, IsLeast
    {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m ≠ ∑ i ∈ Finset.Icc a b, A i}
    (A <| j + 1)
-- TASLAK_ONERI skeleton
theorem erdos_359.variants.isGoodFor_1_low_values (A : ℕ → ℕ) (hA : IsGoodFor A 1) :
    A '' (Set.Iic 7) = {1, 2, 4, 5, 8, 10, 14, 15} := by .sorry
end Erdos359
"""
        res = verify_upstream_declaration_parity(
            upstream_sources={"359.lean": UPSTREAM_ERDOS359_SNIPPET},
            candidate_source=spoof,
            target_theorems=("Erdos359.erdos_359.variants.isGoodFor_1_low_values",),
            print_axioms_stdout="'Erdos359.erdos_359.variants.isGoodFor_1_low_values' depends on axioms: [propext, sorryAx]",
        )
        self.assertFalse(res["all_allowed"])
        defects = res["verdicts"][0]["defects"]
        self.assertIn("TASLAK_ONERI_SKELETON_PRESENT", defects)
        self.assertIn("CANDIDATE_CONTAINS_SORRY_OR_ADMIT", defects)
        self.assertIn("FORBIDDEN_AXIOM:sorryAx", defects)

    def test_05_identifier_prime_quote_immunity_and_nested_end_scope(self) -> None:
        tricky = """
namespace Outer
section Inner
theorem monic' (x : Nat) : x = x := by
  have c := (',', '"')
  have h' : x = x := rfl
  exact h'
end Outer
theorem outside_thm : 1 = 1 := rfl
"""
        decls, _ = parse_lean_declarations(tricky)
        names = [d.full_name for d in decls]
        self.assertEqual(names, ["Outer.monic'", "outside_thm"])

    def test_06_rejects_undisclosed_decide_when_not_declared(self) -> None:
        cand = _load_proved_lean()
        res = verify_upstream_declaration_parity(
            upstream_sources={"sIncreasingrTuples.lean": UPSTREAM_GOWERS_LONG_SNIPPET},
            candidate_source=cand,
            target_theorems=("Arxiv.«1609.08688».maximalLength_four",),
            print_axioms_stdout=PRINT_AXIOMS_CLEAN_6,
            disclosed_finite_decide=(),
        )
        self.assertFalse(res["all_allowed"])
        self.assertIn("UNDISCLOSED_DECIDE_TACTIC", res["verdicts"][0]["defects"])

    def test_07_pure_ast_6ring_gate_and_supermodular_hessian(self) -> None:
        contract = verify_pure_ast_gate_contract()
        self.assertTrue(contract["zero_calls_loops_imports"])
        self.assertEqual(contract["min_valid_bps"], 40800)
        self.assertEqual(contract["max_valid_bps"], 120000)
        self.assertEqual(contract["bool_penalty_bps"], -38000)
        self.assertEqual(contract["adjacent_hessian_bps"], 2)
        self.assertEqual(contract["nonadjacent_hessian_bps"], 0)
        self.assertEqual(gate6_fc_vendi_bps(59, 80, 80, 80, 80, 80), -26000)
        self.assertEqual(gate6_fc_vendi_bps(101, 80, 80, 80, 80, 80), -34000)

    def test_08_firstproof4_n2_identity_and_n3_obstruction_plus_a002048(self) -> None:
        fp4 = verify_firstproof4_n2_identity_and_n3_obstruction()
        self.assertTrue(fp4["n2_is_exact_identity"])
        self.assertAlmostEqual(float(fp4["n3_strict_stam_gap"]), 0.1608700109, places=7)
        a002048 = compute_erdos359_a002048_prefix(16)
        self.assertEqual(a002048[:8], [1, 2, 4, 5, 8, 10, 14, 15])
        self.assertEqual(a002048[8:16], [16, 21, 22, 25, 26, 28, 33, 34])


if __name__ == "__main__":
    unittest.main()
