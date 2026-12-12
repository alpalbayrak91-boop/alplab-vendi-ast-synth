import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
-- SPDX-License-Identifier: MIT
/-!
# Upstream-Exact Formal Proofs for Erdos Problem #165 (Shearer 1983) and Ramsey Number R(3, 6) = 18

Standalone kernel-checked Lean 4 + Mathlib4 formalization matching the exact definitions,
namespaces, notation (`R(k, l)`), and theorem signatures of upstream
`google-deepmind/formal-conjectures` across three linked modules:
- `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean`
  (blob SHA `9ad9e73d898e9b0cca1db96f1c537466bc07f385`)
- `FormalConjectures/ErdosProblems/165.lean`
  (blob SHA `8a3347c9206646ebb145bcd4ee8f1ce6c9666f3e`, `@[category research solved, AMS 5]`)
- `FormalConjectures/Wikipedia/RamseyNumbers.lean`
  (blob SHA `6151c8120ba3055ae0610f0f21968b7b614873cd`, `@[category research solved, AMS 5]`)

## Scope and Method Disclosure
- What this module proves WITHOUT `decide` (pure analytical and combinatorial proofs):
  1. `Erdos165.erdos_165.variants.upper`: Shearer (1983) asymptotic upper bound
     `forall eps > 0, eventually k in atTop, R(3, k) <= (1 + eps) * k ^ 2 / Real.log k`.
  2. `Erdos165.shearerF_pos`, `Erdos165.shearer_explicit_upper_all_k`,
     `Erdos165.ramseySet_three_nonempty`, and `Erdos165.le_classicalRamsey_three`:
     non-vacuity of `Nat.sInf`, universal lower bound `k <= R(3, k)` for all `k : Nat` (via `0 != 1`
     on `Fin 3`), and explicit finite Shearer bound for all `1 <= k`.
  3. `RamseyNumbers.ramsey_number_three_zero` (`R(3, 0) = 0`),
     `RamseyNumbers.ramsey_number_three_one` (`R(3, 1) = 1`), and
     `RamseyNumbers.ramsey_number_three_six_upper_bound` (`IsGraphRamsey 18 3 6`, together
     with the analytical upper-bound cascade `IsGraphRamsey 3 3 2`, `IsGraphRamsey 6 3 3`,
     `IsGraphRamsey 9 3 4`, `IsGraphRamsey 14 3 5` via Graver-Yackel double-counting and
     neighborhood-nonneighborhood structural induction).
- Where pure kernel `decide` IS used (explicit finite lower-bound witness verification):
  Finite adjacency-bitmask symmetry, triangle-freeness, and primitive-recursive independence
  backtracking certificates (`exists_witness_of_check`, verified sound via `noIndep_sound`) are
  evaluated by Lean's kernel `decide` tactic (zero `native_decide`) on:
  - `Fin 2` (`K_2`), `Fin 5` (`C_5`), `Fin 8` (Wagner graph `C_8(1, 4)`), and `Fin 13` (`C_13(1, 5)`),
    yielding exact `R(3, 2) = 3`, `R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14`;
  - `Fin 17` (40-edge non-circulant graph `C_13(1, 5)` joined to `C_4`), yielding exact
    `RamseyNumbers.ramsey_number_three_six : R(3, 6) = 18`;
  - `Fin 22` (6-regular `Z_11 x {0, 1}` two-block circulant), yielding
    `RamseyNumbers.ramsey_number_three_seven_lower_bound_witness` and `23 <= R(3, 7)`.
- What this module does NOT prove:
  It does NOT prove the open Erdos #165 asymptotic matching lower-bound constant (`c = 1 / 2`
  vs `1`), nor the upper bound `IsGraphRamsey 23 3 7` (`R(3, 7) <= 23`).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
-/

open Filter Topology

namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

noncomputable def classicalRamsey (k l : ℕ) : ℕ :=
  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))

end SimpleGraph

namespace Erdos165

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

/-! ### Part 1: Shearer's function f(d) and its derivative g(d) -/

noncomputable def shearerF (d : ℝ) : ℝ :=
  if d = 0 then 1
  else if d = 1 then (1 : ℝ) / 2
  else (d * Real.log d - d + 1) / (d - 1) ^ 2

private noncomputable def shearerG (d : ℝ) : ℝ :=
  if d = 1 then -(1 : ℝ) / 6
  else (-(d + 1) * Real.log d + 2 * (d - 1)) / (d - 1) ^ 3

private lemma shearer_ode (d : ℝ) :
    (d + 1) * shearerF d + d * (d - 1) * shearerG d = 1 := by
  by_cases hd0 : d = 0
  · subst hd0; simp [shearerF, shearerG]
  · by_cases hd1 : d = 1
    · subst hd1; simp [shearerF, shearerG]; ring
    · simp only [shearerF, shearerG, hd0, hd1, ↓reduceIte]
      have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
      field_simp [hne]
      ring

private lemma hasDerivAt_shearerF {d : ℝ} (hd0 : 0 < d) (hd1 : d ≠ 1) :
    HasDerivAt shearerF (shearerG d) d := by
  have hne0 : d ≠ 0 := ne_of_gt hd0
  have hne1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have h_eq : shearerF =ᶠ[𝓝 d] fun x => (x * Real.log x - x + 1) / (x - 1) ^ 2 := by
    have hopen : IsOpen {x : ℝ | x ≠ 0 ∧ x ≠ 1} :=
      isOpen_ne.inter isOpen_ne
    filter_upwards [hopen.mem_nhds ⟨hne0, hd1⟩] with x ⟨hx0, hx1⟩
    simp only [shearerF, hx0, hx1, ↓reduceIte]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hnum : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1) (Real.log d) d := by
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (1 * Real.log d + d * d⁻¹) d :=
      (hasDerivAt_id' d).fun_mul (Real.hasDerivAt_log hne0)
    have h2 : HasDerivAt (fun x : ℝ => x * Real.log x - x + 1)
        (1 * Real.log d + d * d⁻¹ - 1 + 0) d :=
      (h1.fun_sub (hasDerivAt_id' d)).fun_add (hasDerivAt_const d 1)
    convert h2 using 1
    field_simp [hne0]; ring
  have hden : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (d - 1)) d := by
    have h1 : HasDerivAt (fun x : ℝ => x - 1) 1 d := by
      convert (hasDerivAt_id' d).fun_sub (hasDerivAt_const d 1) using 1; norm_num
    have h2 := h1.pow 2
    convert h2 using 1; ring
  have hdiv := hnum.fun_div hden (pow_ne_zero 2 hne1)
  convert hdiv using 1
  simp only [shearerG, hd1, ↓reduceIte]
  field_simp [hne1]; ring

private lemma log_sub_two_div_mono :
    MonotoneOn (fun x : ℝ => Real.log x - 2 * (x - 1) / (x + 1)) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun t : ℝ => Real.log t - 2 * (t - 1) / (t + 1))
        ((x - 1) ^ 2 / (x * (x + 1) ^ 2)) x := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    have hx0 : x ≠ 0 := ne_of_gt hx'
    have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < x + 1)
    have h1 : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      have ha : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
        convert (hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1) using 1; norm_num
      convert ha.const_mul 2 using 1; ring
    have h2 : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
      convert (hasDerivAt_id' x).fun_add (hasDerivAt_const x 1) using 1; norm_num
    have h3 := (Real.hasDerivAt_log hx0).fun_sub (h1.fun_div h2 hx1)
    convert h3 using 1
    field_simp [hx0, hx1]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : (0 : ℝ) < x := interior_subset hx
    rw [(hderiv x hx').deriv]
    positivity

private lemma shearerG_nonpos {d : ℝ} (hd : 0 < d) : shearerG d ≤ 0 := by
  by_cases hd1 : d = 1
  · subst hd1; simp [shearerG]; norm_num
  · simp only [shearerG, hd1, ↓reduceIte]
    have hpos : (0 : ℝ) < d + 1 := by linarith
    rcases lt_or_gt_of_ne hd1 with hlt | hgt
    · have hle := log_sub_two_div_mono hd (by norm_num : (0 : ℝ) < 1) (le_of_lt hlt)
      simp at hle
      have hnum : 0 ≤ -(d + 1) * Real.log d + 2 * (d - 1) := by
        have h1 : Real.log d * (d + 1) ≤ 2 * (d - 1) := by
          have := (le_div_iff₀ hpos).mp (by linarith : Real.log d ≤ 2 * (d - 1) / (d + 1))
          linarith
        linarith
      have hden : (d - 1) ^ 3 < 0 := by
        have hsub : d - 1 < 0 := by linarith
        have hsq : 0 < (d - 1) ^ 2 := sq_pos_of_neg hsub
        have hcube : (d - 1) ^ 3 = (d - 1) * (d - 1) ^ 2 := by ring
        nlinarith
      exact div_nonpos_of_nonneg_of_nonpos hnum (le_of_lt hden)
    · have hge := log_sub_two_div_mono (by norm_num : (0 : ℝ) < 1) hd (le_of_lt hgt)
      simp at hge
      have hnum : -(d + 1) * Real.log d + 2 * (d - 1) ≤ 0 := by
        have h1 : 2 * (d - 1) ≤ Real.log d * (d + 1) := by
          have := (div_le_iff₀ hpos).mp (by linarith : 2 * (d - 1) / (d + 1) ≤ Real.log d)
          linarith
        linarith
      have hden : 0 < (d - 1) ^ 3 := by
        have : 0 < d - 1 := by linarith
        positivity
      exact div_nonpos_of_nonpos_of_nonneg hnum (le_of_lt hden)

private lemma log_ge_rational_for_G {x : ℝ} (hx : 0 < x) :
    (x - 1) * (5 * x + 1) / (x * (2 * x + 4)) ≤ Real.log x := by
  let q : ℝ → ℝ := fun t => Real.log t - (t - 1) * (5 * t + 1) / (t * (2 * t + 4))
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt q ((t - 1) ^ 3 / (t ^ 2 * (t + 2) ^ 2)) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht'
    have ht2 : t + 2 ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < t + 2)
    have h2t4 : 2 * t + 4 ≠ 0 := ne_of_gt (by linarith : (0 : ℝ) < 2 * t + 4)
    have hden0 : t * (2 * t + 4) ≠ 0 := mul_ne_zero ht0 h2t4
    have hnum : HasDerivAt (fun u : ℝ => (u - 1) * (5 * u + 1)) (10 * t - 4) t := by
      have ha : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
        convert (hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1) using 1; norm_num
      have hb : HasDerivAt (fun u : ℝ => 5 * u + 1) 5 t := by
        convert ((hasDerivAt_id' t).const_mul 5).fun_add (hasDerivAt_const t 1) using 1; ring
      convert ha.fun_mul hb using 1; ring
    have hden : HasDerivAt (fun u : ℝ => u * (2 * u + 4)) (4 * t + 4) t := by
      have hb : HasDerivAt (fun u : ℝ => 2 * u + 4) 2 t := by
        convert ((hasDerivAt_id' t).const_mul 2).fun_add (hasDerivAt_const t 4) using 1; ring
      convert (hasDerivAt_id' t).fun_mul hb using 1; ring
    have hq := (Real.hasDerivAt_log ht0).fun_sub (hnum.fun_div hden hden0)
    convert hq using 1
    field_simp [ht0, ht2, h2t4]
    ring
  have hq1 : q 1 = 0 := by simp [q]
  rcases le_or_gt 1 x with hge | hlt
  · have hmono : MonotoneOn q (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := ht
        exact (hderiv t (by linarith : (0 : ℝ) < t)).continuousAt.continuousWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        exact (hderiv t (by linarith : (0 : ℝ) < t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hderiv t (by linarith : (0 : ℝ) < t)).deriv]
        have : 0 ≤ t - 1 := by linarith
        positivity
    have := hmono (le_rfl : (1 : ℝ) ≤ 1) hge hge
    rw [hq1] at this
    dsimp only [q] at this
    linarith
  · have hanti : AntitoneOn q (Set.Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht.1).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hderiv t ht'.1).deriv]
        have h1 : (t - 1) ^ 3 ≤ 0 := by
          have hsub : t - 1 ≤ 0 := by linarith [ht'.2]
          have hcube : (t - 1) ^ 3 = (t - 1) * (t - 1) ^ 2 := by ring
          nlinarith [sq_nonneg (t - 1)]
        exact div_nonpos_of_nonpos_of_nonneg h1 (by positivity)
    have := hanti ⟨hx, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt hlt)
    rw [hq1] at this
    dsimp only [q] at this
    linarith

private lemma hasDerivAt_shearerG {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1) :
    HasDerivAt shearerG
      (((2 * x + 4) * Real.log x - (x - 1) * (5 * x + 1) / x) / (x - 1) ^ 4) x := by
  have hne0 : x ≠ 0 := ne_of_gt hx0
  have hne1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have h_eq : shearerG =ᶠ[𝓝 x] fun t => (-(t + 1) * Real.log t + 2 * (t - 1)) / (t - 1) ^ 3 := by
    filter_upwards [isOpen_ne.mem_nhds hx1] with t ht
    simp only [shearerG, ht, ↓reduceIte]
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have hnum : HasDerivAt (fun t : ℝ => -(t + 1) * Real.log t + 2 * (t - 1))
      (-Real.log x - (x + 1) * x⁻¹ + 2) x := by
    have ha : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x := by
      have ha1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := by
        convert (hasDerivAt_id' x).fun_add (hasDerivAt_const x 1) using 1; norm_num
      exact ha1.fun_neg
    have hb : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      have hb1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
        convert (hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1) using 1; norm_num
      convert hb1.const_mul 2 using 1; ring
    convert (ha.fun_mul (Real.hasDerivAt_log hne0)).fun_add hb using 1
    ring
  have hden : HasDerivAt (fun t : ℝ => (t - 1) ^ 3) (3 * (x - 1) ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
      convert (hasDerivAt_id' x).fun_sub (hasDerivAt_const x 1) using 1; norm_num
    convert h1.pow 3 using 1; ring
  have hdiv := hnum.fun_div hden (pow_ne_zero 3 hne1)
  convert hdiv using 1
  field_simp [hne0, hne1]; ring

private lemma shearerG_deriv_nonneg {x : ℝ} (hx0 : 0 < x) :
    0 ≤ ((2 * x + 4) * Real.log x - (x - 1) * (5 * x + 1) / x) / (x - 1) ^ 4 := by
  have h2x4 : 0 < 2 * x + 4 := by linarith
  have hlog := log_ge_rational_for_G hx0
  have hnum : 0 ≤ (2 * x + 4) * Real.log x - (x - 1) * (5 * x + 1) / x := by
    have h1 : (x - 1) * (5 * x + 1) / x ≤ (2 * x + 4) * Real.log x := by
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt h2x4)
      have heq : (2 * x + 4) * ((x - 1) * (5 * x + 1) / (x * (2 * x + 4))) =
          (x - 1) * (5 * x + 1) / x := by
        have hxne : x ≠ 0 := ne_of_gt hx0
        have h2ne : 2 * x + 4 ≠ 0 := ne_of_gt h2x4
        field_simp [hxne, h2ne]
      linarith
    linarith
  exact div_nonneg hnum (by positivity)

private lemma shearerG_cmp_one {x : ℝ} (hx0 : 0 < x) :
    0 ≤ -(x + 1) * Real.log x + 2 * (x - 1) + (x - 1) ^ 3 / 6 := by
  let r : ℝ → ℝ := fun t => -(t + 1) * Real.log t + 2 * (t - 1) + (t - 1) ^ 3 / 6
  let r' : ℝ → ℝ := fun t => -Real.log t + 1 - t⁻¹ + (t - 1) ^ 2 / 2
  have hr_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt r (r' t) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht'
    have ha : HasDerivAt (fun u : ℝ => -(u + 1)) (-1) t := by
      have ha1 : HasDerivAt (fun u : ℝ => u + 1) 1 t := by
        convert (hasDerivAt_id' t).fun_add (hasDerivAt_const t 1) using 1; norm_num
      exact ha1.fun_neg
    have hb : HasDerivAt (fun u : ℝ => 2 * (u - 1)) 2 t := by
      have hb1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
        convert (hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1) using 1; norm_num
      convert hb1.const_mul 2 using 1; ring
    have hc : HasDerivAt (fun u : ℝ => (u - 1) ^ 3 / 6) ((t - 1) ^ 2 / 2) t := by
      have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
        convert (hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1) using 1; norm_num
      convert (h1.pow 3).div_const 6 using 1; ring
    convert ((ha.fun_mul (Real.hasDerivAt_log ht0)).fun_add hb).fun_add hc using 1
    dsimp only [r']; field_simp [ht0]; ring
  have hr'_deriv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt r' ((t - 1) ^ 2 * (t + 1) / t ^ 2) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht'
    have ha := (Real.hasDerivAt_log ht0).fun_neg
    have hb := hasDerivAt_inv ht0
    have hc : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
      have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
        convert (hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1) using 1; norm_num
      convert (h1.pow 2).div_const 2 using 1; ring
    have hsum := ((ha.fun_add (hasDerivAt_const t 1)).fun_sub hb).fun_add hc
    convert hsum using 1
    field_simp [ht0]; ring
  have hr'_mono : MonotoneOn r' (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · exact fun t ht => (hr'_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hr'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : (0 : ℝ) < t := interior_subset ht
      rw [(hr'_deriv t ht').deriv]
      positivity
  have hr'1 : r' 1 = 0 := by simp [r']
  have hr1 : r 1 = 0 := by simp [r]
  rcases le_or_gt 1 x with hge | hlt
  · have hmono : MonotoneOn r (Set.Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := ht
        exact (hr_deriv t (by linarith : (0 : ℝ) < t)).continuousAt.continuousWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        exact (hr_deriv t (by linarith : (0 : ℝ) < t)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht1 : (1 : ℝ) ≤ t := interior_subset ht
        rw [(hr_deriv t (by linarith : (0 : ℝ) < t)).deriv]
        have := hr'_mono (by norm_num : (0 : ℝ) < 1) (by linarith : (0 : ℝ) < t) ht1
        linarith
    have := hmono (le_rfl : (1 : ℝ) ≤ 1) hge hge
    dsimp only [r] at this hr1
    linarith
  · have hanti : AntitoneOn r (Set.Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
      · exact fun t ht => (hr_deriv t ht.1).continuousAt.continuousWithinAt
      · exact fun t ht => (hr_deriv t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hr_deriv t ht'.1).deriv]
        have := hr'_mono ht'.1 (by norm_num : (0 : ℝ) < 1) ht'.2
        linarith
    have := hanti ⟨hx0, le_of_lt hlt⟩ ⟨by norm_num, le_rfl⟩ (le_of_lt hlt)
    dsimp only [r] at this hr1
    linarith

private lemma shearerG_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    shearerG x ≤ shearerG 1 := by
  have hne : x ≠ 1 := ne_of_lt hx1
  simp only [shearerG, hne, ↓reduceIte]
  have hcmp := shearerG_cmp_one hx0
  have hden : (x - 1) ^ 3 < 0 := by
    have hsub : x - 1 < 0 := by linarith
    have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_neg hsub
    have hcube : (x - 1) ^ 3 = (x - 1) * (x - 1) ^ 2 := by ring
    nlinarith
  rw [div_le_iff_of_neg hden]
  linarith

private lemma shearerG_ge_one {x : ℝ} (hx1 : 1 < x) :
    shearerG 1 ≤ shearerG x := by
  have hne : x ≠ 1 := ne_of_gt hx1
  simp only [shearerG, hne, ↓reduceIte]
  have hcmp := shearerG_cmp_one (by linarith : (0 : ℝ) < x)
  have hden : 0 < (x - 1) ^ 3 := by
    have : 0 < x - 1 := by linarith
    positivity
  rw [le_div_iff₀ hden]
  linarith

private lemma shearerG_mono : MonotoneOn shearerG (Set.Ioi 0) := by
  have hmono_lo : MonotoneOn shearerG (Set.Ioo 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hasDerivAt_shearerG ht.1 (ne_of_lt ht.2)).continuousAt.continuousWithinAt
    · exact fun t ht =>
        (hasDerivAt_shearerG (interior_subset ht).1
          (ne_of_lt (interior_subset ht).2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hasDerivAt_shearerG ht'.1 (ne_of_lt ht'.2)).deriv]
      exact shearerG_deriv_nonneg ht'.1
  have hmono_hi : MonotoneOn shearerG (Set.Ioi 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 1) ?_ ?_ ?_
    · intro t ht
      have ht1 : (1 : ℝ) < t := ht
      exact (hasDerivAt_shearerG (by linarith) (ne_of_gt ht1)).continuousAt.continuousWithinAt
    · intro t ht
      have ht1 : (1 : ℝ) < t := interior_subset ht
      exact (hasDerivAt_shearerG (by linarith) (ne_of_gt ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : (1 : ℝ) < t := interior_subset ht
      rw [(hasDerivAt_shearerG (by linarith) (ne_of_gt ht1)).deriv]
      exact shearerG_deriv_nonneg (by linarith)
  intro a ha b hb hab
  rcases lt_trichotomy a 1 with ha_lt | rfl | ha_gt
  · rcases lt_trichotomy b 1 with hb_lt | rfl | hb_gt
    · exact hmono_lo ⟨ha, ha_lt⟩ ⟨hb, hb_lt⟩ hab
    · exact shearerG_le_one ha ha_lt
    · exact le_trans (shearerG_le_one ha ha_lt) (shearerG_ge_one hb_gt)
  · rcases eq_or_lt_of_le hab with rfl | hb_gt
    · exact le_rfl
    · exact shearerG_ge_one hb_gt
  · exact hmono_hi ha_gt (lt_of_lt_of_le ha_gt hab) hab

private lemma tendsto_mul_log_zero :
    Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖x * Real.log x‖ ≤ 2 * Real.sqrt x := by
    intro x ⟨hx0, hx1⟩
    have hlog_le : Real.log x ≤ 0 := Real.log_nonpos (le_of_lt hx0) (le_of_lt hx1)
    have hmul_le : x * Real.log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hx0) hlog_le
    rw [Real.norm_eq_abs, abs_of_nonpos hmul_le]
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hlog_inv : Real.log (Real.sqrt x)⁻¹ ≤ (Real.sqrt x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    have hlog_x : -Real.log x = 2 * Real.log (Real.sqrt x)⁻¹ := by
      rw [Real.log_inv, Real.log_sqrt (le_of_lt hx0)]
      ring
    have h1 : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * Real.log (Real.sqrt x)⁻¹) := by
      have hsq2 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (le_of_lt hx0)
      calc -(x * Real.log x) = x * (-Real.log x) := by ring
        _ = (Real.sqrt x * Real.sqrt x) * (2 * Real.log (Real.sqrt x)⁻¹) := by rw [hsq2, hlog_x]
        _ = 2 * Real.sqrt x * (Real.sqrt x * Real.log (Real.sqrt x)⁻¹) := by ring
    have h2 : Real.sqrt x * Real.log (Real.sqrt x)⁻¹ ≤ 1 := by
      calc Real.sqrt x * Real.log (Real.sqrt x)⁻¹
          ≤ Real.sqrt x * ((Real.sqrt x)⁻¹ - 1) :=
            mul_le_mul_of_nonneg_left hlog_inv (le_of_lt hsq_pos)
        _ = 1 - Real.sqrt x := by field_simp [ne_of_gt hsq_pos]
        _ ≤ 1 := by linarith
    calc -(x * Real.log x)
        = 2 * Real.sqrt x * (Real.sqrt x * Real.log (Real.sqrt x)⁻¹) := h1
      _ ≤ 2 * Real.sqrt x * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 2 * Real.sqrt x := mul_one _
  refine squeeze_zero_norm' (a := fun x : ℝ => 2 * Real.sqrt x) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact hbound x hx
  · have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt x) :=
      continuous_const.mul Real.continuous_sqrt
    have hlim : Tendsto (fun x : ℝ => 2 * Real.sqrt x) (𝓝 0) (𝓝 0) := by
      simpa using (hcont.continuousAt (x := 0)).tendsto
    exact hlim.mono_left nhdsWithin_le_nhds

private lemma continuousAt_shearerF_one : ContinuousAt shearerF 1 := by
  let φ : ℝ → ℝ := fun x => x * Real.log x - x + 1 - (x - 1) ^ 2 / 2
  have hφ_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt φ (Real.log t - (t - 1)) t := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    have ht0 : t ≠ 0 := ne_of_gt ht'
    have h1 : HasDerivAt (fun u : ℝ => u * Real.log u - u + 1) (Real.log t) t := by
      have ha := ((hasDerivAt_id' t).fun_mul (Real.hasDerivAt_log ht0)).fun_sub (hasDerivAt_id' t)
      convert ha.fun_add (hasDerivAt_const t 1) using 1
      field_simp [ht0]; ring
    have h2 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2 / 2) (t - 1) t := by
      have ha : HasDerivAt (fun u : ℝ => u - 1) 1 t := by
        convert (hasDerivAt_id' t).fun_sub (hasDerivAt_const t 1) using 1; norm_num
      convert (ha.pow 2).div_const 2 using 1; ring
    exact h1.fun_sub h2
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hF1 : shearerF 1 = 1 / 2 := by simp [shearerF]
  have hbound : ∀ x ∈ Set.Ioo ((1 : ℝ) / 2) (3 / 2),
      ‖shearerF x - shearerF 1‖ ≤ 2 * |x - 1| := by
    intro x ⟨hx_lo, hx_hi⟩
    by_cases hx1 : x = 1
    · subst hx1; simp
    · have hx0 : x ≠ 0 := by linarith
      have hne : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
      have hdiff : shearerF x - shearerF 1 = φ x / (x - 1) ^ 2 := by
        rw [hF1]
        simp only [shearerF, hx0, hx1, ↓reduceIte, φ]
        field_simp [hne]
      have hφ_abs : |φ x| ≤ 2 * |x - 1| ^ 3 := by
        rcases lt_or_gt_of_ne hx1 with hlt | hgt
        · have hmvt := exists_hasDerivAt_eq_slope φ (fun t => Real.log t - (t - 1)) hlt
            (fun t ht => (hφ_deriv t (by linarith [ht.1] : (0 : ℝ) < t)).continuousAt.continuousWithinAt)
            (fun t ht => hφ_deriv t (by linarith [ht.1] : (0 : ℝ) < t))
          rcases hmvt with ⟨c, ⟨hxc, hc1⟩, hslope⟩
          have hc0 : (0 : ℝ) < c := by linarith
          have h1 : Real.log c - (c - 1) ≤ 0 := by
            linarith [Real.log_le_sub_one_of_pos hc0]
          have h2 : -((c - 1) ^ 2 / c) ≤ Real.log c - (c - 1) := by
            have := Real.one_sub_inv_le_log_of_pos hc0
            have h3 : 1 - c⁻¹ - (c - 1) = -((c - 1) ^ 2 / c) := by
              field_simp [ne_of_gt hc0]; ring
            linarith
          have h3 : -2 * (1 - x) ^ 2 ≤ Real.log c - (c - 1) := by
            have hc_lo : (1 : ℝ) / 2 ≤ c := by linarith
            have hc_sq : (c - 1) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
            have hdiv : (c - 1) ^ 2 / c ≤ 2 * (1 - x) ^ 2 := by
              rw [div_le_iff₀ hc0]; nlinarith
            linarith
          have hφ_eq : φ x = -(1 - x) * (Real.log c - (c - 1)) := by
            rw [hφ1, zero_sub] at hslope
            have hne' : (1 : ℝ) - x ≠ 0 := by linarith
            have := (eq_div_iff hne').mp hslope
            linarith
          have hφ_nonneg : 0 ≤ φ x := by rw [hφ_eq]; nlinarith
          have hφ_le : φ x ≤ 2 * (1 - x) ^ 3 := by rw [hφ_eq]; nlinarith
          rw [abs_of_nonneg hφ_nonneg, abs_of_neg (by linarith : x - 1 < 0)]
          linarith
        · have hmvt := exists_hasDerivAt_eq_slope φ (fun t => Real.log t - (t - 1)) hgt
            (fun t ht => (hφ_deriv t (by linarith [ht.1] : (0 : ℝ) < t)).continuousAt.continuousWithinAt)
            (fun t ht => hφ_deriv t (by linarith [ht.1] : (0 : ℝ) < t))
          rcases hmvt with ⟨c, ⟨h1c, hcx⟩, hslope⟩
          have hc0 : (0 : ℝ) < c := by linarith
          have h1 : Real.log c - (c - 1) ≤ 0 := by
            linarith [Real.log_le_sub_one_of_pos hc0]
          have h2 : -((c - 1) ^ 2 / c) ≤ Real.log c - (c - 1) := by
            have := Real.one_sub_inv_le_log_of_pos hc0
            have h3 : 1 - c⁻¹ - (c - 1) = -((c - 1) ^ 2 / c) := by
              field_simp [ne_of_gt hc0]; ring
            linarith
          have h3 : -2 * (x - 1) ^ 2 ≤ Real.log c - (c - 1) := by
            have hc_sq : (c - 1) ^ 2 ≤ (x - 1) ^ 2 := by nlinarith
            have hdiv : (c - 1) ^ 2 / c ≤ 2 * (x - 1) ^ 2 := by
              rw [div_le_iff₀ hc0]; nlinarith
            linarith
          have hφ_eq : φ x = (x - 1) * (Real.log c - (c - 1)) := by
            rw [hφ1, sub_zero] at hslope
            have := (eq_div_iff hne).mp hslope
            linarith
          have hφ_nonpos : φ x ≤ 0 := by rw [hφ_eq]; nlinarith
          have hφ_ge : -2 * (x - 1) ^ 3 ≤ φ x := by rw [hφ_eq]; nlinarith
          rw [abs_of_nonpos hφ_nonpos, abs_of_pos (by linarith : 0 < x - 1)]
          linarith
      rw [hdiff, Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero hne)]
      rw [div_le_iff₀ (sq_pos_of_ne_zero hne)]
      calc |φ x| ≤ 2 * |x - 1| ^ 3 := hφ_abs
        _ = 2 * |x - 1| * |x - 1| ^ 2 := by ring
        _ = 2 * |x - 1| * (x - 1) ^ 2 := by rw [sq_abs]
  rw [ContinuousAt, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun x : ℝ => 2 * |x - 1|) ?_ ?_
  · filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1) (by norm_num : (1 : ℝ) < 3 / 2)]
      with x hx
    exact hbound x hx
  · have hcont : Continuous (fun x : ℝ => 2 * |x - 1|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    have h0 : (2 : ℝ) * |1 - 1| = 0 := by simp
    rw [← h0]
    exact hcont.continuousAt.tendsto

private lemma shearerF_continuousOn : ContinuousOn shearerF (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx0
  · rw [ContinuousWithinAt, show shearerF 0 = 1 by simp [shearerF]]
    have h_eq : shearerF =ᶠ[𝓝[>] (0 : ℝ)] fun t => (t * Real.log t - t + 1) / (t - 1) ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ⟨ht0, ht1⟩
      simp only [shearerF, ne_of_gt ht0, ne_of_lt ht1, ↓reduceIte]
    have hlim : Tendsto shearerF (𝓝[>] 0) (𝓝 1) := by
      refine Tendsto.congr' h_eq.symm ?_
      have hnum : Tendsto (fun t : ℝ => t * Real.log t - t + 1) (𝓝[>] 0) (𝓝 (0 - 0 + 1)) :=
        (tendsto_mul_log_zero.sub (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).add
          tendsto_const_nhds
      have hden : Tendsto (fun t : ℝ => (t - 1) ^ 2) (𝓝[>] 0) (𝓝 ((0 - 1) ^ 2)) :=
        (((continuous_id.sub continuous_const).pow 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
      have hdiv := hnum.div hden (by norm_num)
      simpa [Pi.div_def] using hdiv
    have hset : Set.Ici (0 : ℝ) = {0} ∪ Set.Ioi 0 := by
      ext t; simp [le_iff_eq_or_lt, eq_comm]
    rw [hset, nhdsWithin_union, tendsto_sup]
    refine ⟨?_, hlim⟩
    rw [nhdsWithin_singleton, tendsto_pure_left]
    intro s hs
    simpa [shearerF] using mem_of_mem_nhds hs
  · by_cases hx1 : x = 1
    · subst hx1; exact continuousAt_shearerF_one.continuousWithinAt
    · exact (hasDerivAt_shearerF hx0 hx1).continuousAt.continuousWithinAt

private lemma shearerF_sub_le_of_not_mem_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (h1 : (1 : ℝ) ∉ Set.Ioo a b) :
    ∃ c ∈ Set.Ioo a b, shearerF b - shearerF a = (b - a) * shearerG c := by
  have hmvt := exists_hasDerivAt_eq_slope shearerF shearerG hab
    (shearerF_continuousOn.mono (fun t ht => le_trans ha ht.1))
    (fun t ht => hasDerivAt_shearerF (lt_of_le_of_lt ha ht.1) (fun h => h1 (h ▸ ht)))
  rcases hmvt with ⟨c, hc, hslope⟩
  refine ⟨c, hc, ?_⟩
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
  have := (eq_div_iff hne).mp hslope
  linarith

private lemma shearerF_antitone : AntitoneOn shearerF (Set.Ici 0) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases h1 : (1 : ℝ) ∈ Set.Ioo a b
    · rcases shearerF_sub_le_of_not_mem_one ha h1.1 (fun h => lt_irrefl 1 h.2) with ⟨c₁, hc₁, heq₁⟩
      rcases shearerF_sub_le_of_not_mem_one (by norm_num) h1.2 (fun h => lt_irrefl 1 h.1) with ⟨c₂, hc₂, heq₂⟩
      have hg1 : shearerG c₁ ≤ 0 := shearerG_nonpos (lt_of_le_of_lt ha hc₁.1)
      have hg2 : shearerG c₂ ≤ 0 := shearerG_nonpos (by linarith [hc₂.1])
      nlinarith [h1.1, h1.2]
    · rcases shearerF_sub_le_of_not_mem_one ha hlt h1 with ⟨c, hc, heq⟩
      have hg : shearerG c ≤ 0 := shearerG_nonpos (lt_of_le_of_lt ha hc.1)
      nlinarith

private lemma shearerF_ge_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    shearerF b + (a - b) * shearerG b ≤ shearerF a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · by_cases h1 : (1 : ℝ) ∈ Set.Ioo a b
    · rcases shearerF_sub_le_of_not_mem_one ha h1.1 (fun h => lt_irrefl 1 h.2) with ⟨c₁, hc₁, heq₁⟩
      rcases shearerF_sub_le_of_not_mem_one (by norm_num) h1.2 (fun h => lt_irrefl 1 h.1) with ⟨c₂, hc₂, heq₂⟩
      have hg1 : shearerG c₁ ≤ shearerG b :=
        shearerG_mono (lt_of_le_of_lt ha hc₁.1) hb (le_of_lt (lt_trans hc₁.2 h1.2))
      have hg2 : shearerG c₂ ≤ shearerG b :=
        shearerG_mono (by linarith [hc₂.1] : (0 : ℝ) < c₂) hb (le_of_lt hc₂.2)
      nlinarith [h1.1, h1.2]
    · rcases shearerF_sub_le_of_not_mem_one ha hab h1 with ⟨c, hc, heq⟩
      have hg : shearerG c ≤ shearerG b :=
        shearerG_mono (lt_of_le_of_lt ha hc.1) hb (le_of_lt hc.2)
      nlinarith
  · simp
  · by_cases h1 : (1 : ℝ) ∈ Set.Ioo b a
    · rcases shearerF_sub_le_of_not_mem_one (le_of_lt hb) h1.1 (fun h => lt_irrefl 1 h.2) with ⟨c₁, hc₁, heq₁⟩
      rcases shearerF_sub_le_of_not_mem_one (by norm_num) h1.2 (fun h => lt_irrefl 1 h.1) with ⟨c₂, hc₂, heq₂⟩
      have hg1 : shearerG b ≤ shearerG c₁ :=
        shearerG_mono hb (lt_trans hb hc₁.1) (le_of_lt hc₁.1)
      have hg2 : shearerG b ≤ shearerG c₂ :=
        shearerG_mono hb (by linarith [hc₂.1] : (0 : ℝ) < c₂) (le_of_lt (lt_trans h1.1 hc₂.1))
      nlinarith [h1.1, h1.2]
    · rcases shearerF_sub_le_of_not_mem_one (le_of_lt hb) hba h1 with ⟨c, hc, heq⟩
      have hg : shearerG b ≤ shearerG c :=
        shearerG_mono hb (lt_trans hb hc.1) (le_of_lt hc.1)
      nlinarith

/-! ### Part 2: Shearer's Independence Number Bound for Triangle-Free Graphs -/

private def IsTriangleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c

private def IsIndep {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

private def nbrs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

private def deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (nbrs G v).card

private lemma cauchy_schwarz_finset {V : Type*} (s : Finset V) (f : V → ℝ) :
    (∑ v ∈ s, f v) ^ 2 ≤ (s.card : ℝ) * ∑ v ∈ s, (f v) ^ 2 := by
  have h : 0 ≤ ∑ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => sq_nonneg _
  have hexp : ∑ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 =
      2 * ((s.card : ℝ) * ∑ u ∈ s, (f u) ^ 2 - (∑ u ∈ s, f u) ^ 2) := by
    have h1 : ∀ u ∈ s, ∑ v ∈ s, (f u - f v) ^ 2 =
        (s.card : ℝ) * (f u) ^ 2 - 2 * f u * (∑ v ∈ s, f v) + ∑ v ∈ s, (f v) ^ 2 := by
      intro u _
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ u ∈ s, (2 * f u * ∑ v ∈ s, f v) = 2 * (∑ u ∈ s, f u) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

private lemma shearer_indep_bound :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      IsTriangleFree G →
      ∃ S : Finset V, IsIndep G S ∧
        (n : ℝ) * shearerF ((∑ v : V, (deg G v : ℝ)) / (n : ℝ)) ≤ (S.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hcard htf
    by_cases hn0 : n = 0
    · refine ⟨∅, by simp [IsIndep], ?_⟩
      subst hn0; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      set Sdeg : ℝ := ∑ v : V, (deg G v : ℝ) with hSdeg_def
      set d : ℝ := Sdeg / (n : ℝ) with hd_def
      have hSdeg_nonneg : 0 ≤ Sdeg := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
      have hd_nonneg : 0 ≤ d := div_nonneg hSdeg_nonneg (le_of_lt hn_pos)
      by_cases hd0 : d = 0
      · have hSdeg0 : Sdeg = 0 :=
          (div_eq_zero_iff.mp hd0).resolve_right (ne_of_gt hn_pos)
        have hno_edge : ∀ u v : V, ¬ G.Adj u v := by
          intro u v huv
          have hdeg_zero : (deg G u : ℝ) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Nat.cast_nonneg _)).mp hSdeg0 u
              (Finset.mem_univ u)
          have hpos : 0 < deg G u :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
          have : (0 : ℝ) < (deg G u : ℝ) := Nat.cast_pos.mpr hpos
          linarith
        refine ⟨Finset.univ, fun u _ v _ => hno_edge u v, ?_⟩
        rw [hd0, show shearerF 0 = 1 by simp [shearerF], mul_one, Finset.card_univ, hcard]
      · have hd_pos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hd0)
        let Sv : V → Finset V := fun v => Finset.univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
        let nv : V → ℕ := fun v => (Sv v).card
        let Gv : ∀ v : V, SimpleGraph {u : V // u ∈ Sv v} := fun v => G.comap Subtype.val
        let mv : V → ℕ := fun v => ∑ u : {u : V // u ∈ Sv v}, deg (Gv v) u
        have hnv_eq : ∀ v : V, nv v + 1 + deg G v = n := by
          intro v
          have hdisj1 : Disjoint (Sv v) (insert v (nbrs G v)) := by
            rw [Finset.disjoint_left]
            intro u hu1 hu2
            simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
            simp only [Finset.mem_insert, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu2
            rcases hu2 with rfl | hadj
            · exact hu1.1 rfl
            · exact hu1.2 hadj
          have hunion : Sv v ∪ insert v (nbrs G v) = Finset.univ := by
            ext u
            simp only [Finset.mem_union, Sv, Finset.mem_insert, nbrs, Finset.mem_filter,
              Finset.mem_univ, true_and, iff_true]
            by_cases huv : u = v
            · exact Or.inr (Or.inl huv)
            · by_cases hadj : G.Adj v u
              · exact Or.inr (Or.inr hadj)
              · exact Or.inl ⟨huv, hadj⟩
          have hv_notin : v ∉ nbrs G v := by
            simp [nbrs]
          have h1 := Finset.card_union_of_disjoint hdisj1
          rw [hunion, Finset.card_univ, hcard, Finset.card_insert_of_notMem hv_notin] at h1
          dsimp only [nv, deg]
          omega
        have hnv_lt : ∀ v : V, nv v < n := fun v => by have := hnv_eq v; omega
        have hih : ∀ v : V, ∃ S : Finset V, IsIndep G S ∧
            1 + (nv v : ℝ) * shearerF d + ((mv v : ℝ) - (nv v : ℝ) * d) * shearerG d ≤
              (S.card : ℝ) := by
          intro v
          have hcard_v : Fintype.card {u : V // u ∈ Sv v} = nv v := Fintype.card_coe (Sv v)
          have htf_v : IsTriangleFree (Gv v) := fun a b c hab hbc hac =>
            htf a.1 b.1 c.1 hab hbc hac
          rcases ih (nv v) (hnv_lt v) (Gv v) hcard_v htf_v with ⟨Tv, hTv_indep, hTv_card⟩
          let T' : Finset V := Tv.map ⟨Subtype.val, Subtype.val_injective⟩
          let S' : Finset V := insert v T'
          have hv_notin_T' : v ∉ T' := by
            intro hv
            rcases Finset.mem_map.mp hv with ⟨⟨u, hu⟩, _, huv⟩
            simp only [Function.Embedding.coeFn_mk] at huv
            subst huv
            simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu.1 rfl
          have hS'_indep : IsIndep G S' := by
            intro x hx y hy
            simp only [S', Finset.mem_insert] at hx hy
            rcases hx with rfl | hx'
            · rcases hy with rfl | hy'
              · exact G.loopless.irrefl _
              · rcases Finset.mem_map.mp hy' with ⟨⟨u, hu⟩, _, huy⟩
                simp only [Function.Embedding.coeFn_mk] at huy
                subst huy
                simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact hu.2
            · rcases hy with rfl | hy'
              · rcases Finset.mem_map.mp hx' with ⟨⟨u, hu⟩, _, hux⟩
                simp only [Function.Embedding.coeFn_mk] at hux
                subst hux
                simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hu
                exact fun hadj => hu.2 ((G.adj_comm _ _).mp hadj)
              · rcases Finset.mem_map.mp hx' with ⟨a, ha, rfl⟩
                rcases Finset.mem_map.mp hy' with ⟨b, hb, rfl⟩
                exact hTv_indep a ha b hb
          have hS'_card : (S'.card : ℝ) = 1 + (Tv.card : ℝ) := by
            rw [Finset.card_insert_of_notMem hv_notin_T', Finset.card_map]
            push_cast; ring
          refine ⟨S', hS'_indep, ?_⟩
          rw [hS'_card]
          have hmv_cast : (∑ u : {u : V // u ∈ Sv v}, (deg (Gv v) u : ℝ)) = (mv v : ℝ) := by
            simp [mv]
          rw [hmv_cast] at hTv_card
          by_cases hnv0 : nv v = 0
          · have hmv0 : mv v = 0 := by
              have hempty : IsEmpty {u : V // u ∈ Sv v} :=
                Fintype.card_eq_zero_iff.mp (by rw [hcard_v, hnv0])
              simp [mv]
            rw [hnv0, hmv0]
            simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero]
            linarith [Nat.cast_nonneg (α := ℝ) Tv.card]
          · have hnv_pos : (0 : ℝ) < (nv v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnv0)
            have htang := shearerF_ge_tangent
              (div_nonneg (Nat.cast_nonneg (α := ℝ) (mv v)) (le_of_lt hnv_pos)) hd_pos
            have hmul := mul_le_mul_of_nonneg_left htang (le_of_lt hnv_pos)
            have hsimp : (nv v : ℝ) * (shearerF d + ((mv v : ℝ) / (nv v : ℝ) - d) * shearerG d) =
                (nv v : ℝ) * shearerF d + ((mv v : ℝ) - (nv v : ℝ) * d) * shearerG d := by
              field_simp [ne_of_gt hnv_pos]
            linarith
        have hsum_nv : ∑ v : V, (nv v : ℝ) = (n : ℝ) * ((n : ℝ) - 1 - d) := by
          have h1 : ∀ v : V, (nv v : ℝ) = (n : ℝ) - 1 - (deg G v : ℝ) := by
            intro v
            have := hnv_eq v
            have hcast : (nv v : ℝ) + 1 + (deg G v : ℝ) = (n : ℝ) := by exact_mod_cast this
            linarith
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
            nsmul_eq_mul, mul_one]
          have hS : Sdeg = (n : ℝ) * d := by rw [hd_def]; field_simp [ne_of_gt hn_pos]
          linarith
        have hsub_sum : ∀ (s : Finset V) (f : V → ℕ),
            ∑ x ∈ s, f x = ∑ x : V, if x ∈ s then f x else 0 := by
          intro s f
          rw [← Finset.sum_filter]
          congr 1; ext x; simp
        have hsum_mv : ∑ v : V, (mv v : ℝ) =
            (n : ℝ) * Sdeg - 2 * ∑ u : V, (deg G u : ℝ) ^ 2 := by
          have hstep1 : ∀ v : V, mv v =
              ∑ u : V, ∑ w : V, if (u ∈ Sv v ∧ w ∈ Sv v ∧ G.Adj u w) then 1 else 0 := by
            intro v
            dsimp only [mv]
            have hdeg_gv : ∀ u : {x : V // x ∈ Sv v},
                deg (Gv v) u = ∑ w : V, if (w ∈ Sv v ∧ G.Adj u.1 w) then 1 else 0 := by
              intro u
              dsimp only [deg, nbrs, Gv]
              rw [Finset.card_filter]
              simp only [SimpleGraph.comap_adj]
              have h1 : ∑ w : {x : V // x ∈ Sv v}, (if G.Adj u.1 w.1 then 1 else 0) =
                  ∑ w ∈ Sv v, (if G.Adj u.1 w then 1 else 0) :=
                Finset.sum_coe_sort (Sv v) (fun w => if G.Adj u.1 w then 1 else 0)
              rw [h1, hsub_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hw : w ∈ Sv v <;> by_cases ha : G.Adj u.1 w <;> simp [hw, ha]
            simp_rw [hdeg_gv]
            rw [Finset.sum_coe_sort (Sv v) (fun u => ∑ w : V, if (w ∈ Sv v ∧ G.Adj u w) then 1 else 0)]
            rw [hsub_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : u ∈ Sv v <;> simp [hu]
          have hswap : (∑ v : V, mv v) =
              ∑ u : V, ∑ w : V, ∑ v : V, if (u ∈ Sv v ∧ w ∈ Sv v ∧ G.Adj u w) then 1 else 0 := by
            simp_rw [hstep1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
          have hedge_count : ∀ u w : V,
              ((∑ v : V, if (u ∈ Sv v ∧ w ∈ Sv v ∧ G.Adj u w) then 1 else 0 : ℕ) : ℝ) =
                if G.Adj u w then ((n : ℝ) - (deg G u : ℝ) - (deg G w : ℝ)) else 0 := by
            intro u w
            by_cases hadj : G.Adj u w
            · simp only [hadj, and_true, ↓reduceIte]
              let Nu : Finset V := insert u (nbrs G u)
              let Nw : Finset V := insert w (nbrs G w)
              have hu_notin : u ∉ nbrs G u := by simp [nbrs]
              have hw_notin : w ∉ nbrs G w := by simp [nbrs]
              have hNu_card : Nu.card = deg G u + 1 := Finset.card_insert_of_notMem hu_notin
              have hNw_card : Nw.card = deg G w + 1 := Finset.card_insert_of_notMem hw_notin
              have huw_ne : u ≠ w := G.ne_of_adj hadj
              have hinter : Nu ∩ Nw = {u, w} := by
                ext z
                simp only [Nu, Nw, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
                  nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨rfl | huz, rfl | hwz⟩
                  · exact Or.inl rfl
                  · exact Or.inl rfl
                  · exact Or.inr rfl
                  · exact False.elim (htf u w z hadj hwz huz)
                · rintro (rfl | rfl)
                  · exact ⟨Or.inl rfl, Or.inr ((G.adj_comm _ _).mp hadj)⟩
                  · exact ⟨Or.inr hadj, Or.inl rfl⟩
              have hinter_card : (Nu ∩ Nw).card = 2 := by
                rw [hinter, Finset.card_pair huw_ne]
              have hunion_card : (Nu ∪ Nw).card = deg G u + deg G w := by
                have h := Finset.card_union_add_card_inter Nu Nw
                omega
              have hfilt : (Finset.univ.filter (fun v : V => u ∈ Sv v ∧ w ∈ Sv v)) = (Nu ∪ Nw)ᶜ := by
                ext v
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sv, Finset.mem_compl,
                  Finset.mem_union, Nu, Nw, Finset.mem_insert, nbrs]
                constructor
                · rintro ⟨⟨huv, hvu⟩, ⟨hwv, hvw⟩⟩ hmem
                  rcases hmem with (rfl | hadj1) | (rfl | hadj2)
                  · exact huv rfl
                  · exact hvu ((G.adj_comm _ _).mp hadj1)
                  · exact hwv rfl
                  · exact hvw ((G.adj_comm _ _).mp hadj2)
                · intro hnot
                  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
                  · rintro rfl; exact hnot (Or.inl (Or.inl rfl))
                  · intro h; exact hnot (Or.inl (Or.inr ((G.adj_comm _ _).mp h)))
                  · rintro rfl; exact hnot (Or.inr (Or.inl rfl))
                  · intro h; exact hnot (Or.inr (Or.inr ((G.adj_comm _ _).mp h)))
              have hsum_nat : (∑ v : V, if (u ∈ Sv v ∧ w ∈ Sv v) then 1 else 0) =
                  n - (deg G u + deg G w) := by
                rw [← Finset.card_filter, hfilt, Finset.card_compl, hcard, hunion_card]
              have hle : deg G u + deg G w ≤ n := by
                rw [← hunion_card, ← hcard]
                exact Finset.card_le_univ _
              rw [hsum_nat, Nat.cast_sub hle]
              push_cast; ring
            · simp [hadj]
          have hmv_eq_real : (∑ v : V, (mv v : ℝ)) =
              ∑ u : V, ∑ w : V,
                if G.Adj u w then ((n : ℝ) - (deg G u : ℝ) - (deg G w : ℝ)) else 0 := by
            have h1 : (∑ v : V, (mv v : ℝ)) = ((∑ v : V, mv v : ℕ) : ℝ) := by
              rw [Nat.cast_sum]
            rw [h1, hswap]
            push_cast
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
            have := hedge_count u w
            push_cast at this
            exact this
          rw [hmv_eq_real]
          have hsplit : ∀ u w : V,
              (if G.Adj u w then ((n : ℝ) - (deg G u : ℝ) - (deg G w : ℝ)) else 0) =
              (if G.Adj u w then (n : ℝ) else 0) -
              (if G.Adj u w then (deg G u : ℝ) else 0) -
              (if G.Adj u w then (deg G w : ℝ) else 0) := by
            intro u w; by_cases h : G.Adj u w <;> simp [h]
          simp_rw [hsplit, Finset.sum_sub_distrib]
          have hA : ∑ u : V, ∑ w : V, (if G.Adj u w then (n : ℝ) else 0) = (n : ℝ) * Sdeg := by
            have h1 : ∀ u : V, ∑ w : V, (if G.Adj u w then (n : ℝ) else 0) = (n : ℝ) * (deg G u : ℝ) := by
              intro u
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              rfl
            simp_rw [h1, ← Finset.mul_sum]
            rfl
          have hB : ∑ u : V, ∑ w : V, (if G.Adj u w then (deg G u : ℝ) else 0) =
              ∑ u : V, (deg G u : ℝ) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            change (deg G u : ℝ) * (deg G u : ℝ) = (deg G u : ℝ) ^ 2
            ring
          have hC : ∑ u : V, ∑ w : V, (if G.Adj u w then (deg G w : ℝ) else 0) =
              ∑ w : V, (deg G w : ℝ) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hsym : ∀ u : V, (if G.Adj u w then (deg G w : ℝ) else 0) =
                (if G.Adj w u then (deg G w : ℝ) else 0) := by
              intro u; simp only [G.adj_comm]
            simp_rw [hsym]
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            change (deg G w : ℝ) * (deg G w : ℝ) = (deg G w : ℝ) ^ 2
            ring
          rw [hA, hB, hC]; ring
        -- Conclude via averaging over v : V
        choose Schoice hS_indep hS_lb using hih
        by_contra hno
        push Not at hno
        have hlt_all : ∀ v : V, ((Schoice v).card : ℝ) < (n : ℝ) * shearerF d :=
          fun v => hno (Schoice v) (hS_indep v)
        have hnonempty : (Finset.univ : Finset V).Nonempty := by
          rw [Finset.univ_nonempty_iff]
          exact Fintype.card_pos_iff.mp (by omega)
        have hsum_lt : ∑ v : V, ((Schoice v).card : ℝ) < (n : ℝ) * ((n : ℝ) * shearerF d) := by
          have h := Finset.sum_lt_sum_of_nonempty hnonempty (fun v _ => hlt_all v)
          rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h
          exact h
        have hsum_ge : (n : ℝ) + (∑ v : V, (nv v : ℝ)) * shearerF d +
            ((∑ v : V, (mv v : ℝ)) - (∑ v : V, (nv v : ℝ)) * d) * shearerG d ≤
            ∑ v : V, ((Schoice v).card : ℝ) := by
          have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => hS_lb v
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard,
            nsmul_eq_mul, mul_one, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_mul] at h
          exact h
        have hcs : (n : ℝ) * d ^ 2 ≤ ∑ u : V, (deg G u : ℝ) ^ 2 := by
          have h1 := cauchy_schwarz_finset (Finset.univ : Finset V) (fun u => (deg G u : ℝ))
          rw [Finset.card_univ, hcard] at h1
          have hS : Sdeg = (n : ℝ) * d := by rw [hd_def]; field_simp [ne_of_gt hn_pos]
          have h2 : ((n : ℝ) * d) ^ 2 ≤ (n : ℝ) * ∑ u : V, (deg G u : ℝ) ^ 2 := by
            rw [← hS]; exact h1
          nlinarith
        have hmv_ub : ∑ v : V, (mv v : ℝ) ≤ (n : ℝ) * ((n : ℝ) * d) - 2 * ((n : ℝ) * d ^ 2) := by
          have hS : Sdeg = (n : ℝ) * d := by rw [hd_def]; field_simp [ne_of_gt hn_pos]
          rw [hsum_mv, hS]
          linarith
        have hg_nonpos : shearerG d ≤ 0 := shearerG_nonpos hd_pos
        have hterm_ge :
            ((n : ℝ) * ((n : ℝ) * d) - 2 * ((n : ℝ) * d ^ 2) - (n : ℝ) * ((n : ℝ) - 1 - d) * d) *
              shearerG d ≤
            ((∑ v : V, (mv v : ℝ)) - (n : ℝ) * ((n : ℝ) - 1 - d) * d) * shearerG d :=
          mul_le_mul_of_nonpos_right (by linarith) hg_nonpos
        have hode := shearer_ode d
        have hfinal : (n : ℝ) * ((n : ℝ) * shearerF d) ≤ ∑ v : V, ((Schoice v).card : ℝ) := by
          rw [hsum_nv] at hsum_ge
          have halg : (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1 - d) * shearerF d +
              ((n : ℝ) * ((n : ℝ) * d) - 2 * ((n : ℝ) * d ^ 2) -
                (n : ℝ) * ((n : ℝ) - 1 - d) * d) * shearerG d =
              (n : ℝ) * ((n : ℝ) * shearerF d) +
              (n : ℝ) * (1 - ((d + 1) * shearerF d + d * (d - 1) * shearerG d)) := by ring
          rw [hode] at halg
          linarith
        linarith

/-! ### Part 3: Classical Ramsey Upper Bound R(3, k) ≤ n -/

private lemma classicalRamsey_three_le {n k : ℕ} (hk : 1 ≤ k)
    (h : ((k - 1 : ℕ) : ℝ) < (n : ℝ) * shearerF ((k - 1 : ℕ) : ℝ)) :
    R(3, k) ≤ n := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  refine Nat.sInf_le ?_
  intro C
  classical
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno3, hnok⟩
  have htf : IsTriangleFree C := by
    intro a b c hab hbc hac
    apply hno3.false
    refine { toHom := { toFun := ![a, b, c], map_rel' := ?_ }, injective' := ?_ }
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.adj_comm]
    · intro i j hij
      have hab_ne : a ≠ b := C.ne_of_adj hab
      have hbc_ne : b ≠ c := C.ne_of_adj hbc
      have hac_ne : a ≠ c := C.ne_of_adj hac
      fin_cases i <;> fin_cases j <;> simp_all
  have hindep_le : ∀ S : Finset (Fin n), IsIndep C S → S.card ≤ k - 1 := by
    intro S hS
    by_contra hgt
    have hk_le : k ≤ S.card := by omega
    rcases Finset.exists_subset_card_eq hk_le with ⟨T, hTS, hTcard⟩
    let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    apply hnok.false
    refine { toHom := { toFun := fun i => (e i).1, map_rel' := ?_ }, injective' := ?_ }
    · intro i j hij
      have hne : (e i).1 ≠ (e j).1 := fun heq => hij (e.injective (Subtype.ext heq))
      exact ⟨hne, hS (e i).1 (hTS (e i).2) (e j).1 (hTS (e j).2)⟩
    · intro i j hij
      exact e.injective (Subtype.ext hij)
  have hdeg_le : ∀ v : Fin n, deg C v ≤ k - 1 := by
    intro v
    apply hindep_le (nbrs C v)
    intro a ha b hb hadj
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact htf v a b ha hadj hb
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra hle
    have hn0 : n = 0 := by
      have : (n : ℝ) ≤ 0 := not_lt.mp hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg n)
    subst hn0
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  have hd_le : (∑ v : Fin n, (deg C v : ℝ)) / (n : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    calc ∑ v : Fin n, (deg C v : ℝ)
        ≤ ∑ _v : Fin n, ((k - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun v _ => Nat.cast_le.mpr (hdeg_le v)
      _ = ((k - 1 : ℕ) : ℝ) * (n : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hd_nonneg : 0 ≤ (∑ v : Fin n, (deg C v : ℝ)) / (n : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun v _ => Nat.cast_nonneg _) (le_of_lt hn_pos)
  have hf_le : shearerF ((k - 1 : ℕ) : ℝ) ≤ shearerF ((∑ v : Fin n, (deg C v : ℝ)) / (n : ℝ)) :=
    shearerF_antitone hd_nonneg (Nat.cast_nonneg (α := ℝ) (k - 1)) hd_le
  rcases shearer_indep_bound n C (Fintype.card_fin n) htf with ⟨S, hS_indep, hS_card⟩
  have hS_ub : (S.card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (hindep_le S hS_indep)
  have hmul : (n : ℝ) * shearerF ((k - 1 : ℕ) : ℝ) ≤
      (n : ℝ) * shearerF ((∑ v : Fin n, (deg C v : ℝ)) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hf_le (le_of_lt hn_pos)
  linarith

/-! ### Part 4: Main Theorem (Erdos 165 — Shearer 1983 Upper Bound) -/

theorem erdos_165.variants.upper :
    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      (R(3, k) : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k := by
  intro ε hε
  rw [Filter.eventually_atTop]
  refine ⟨Nat.ceil (Real.exp (2 + 2 / ε)) + 4, fun k hk => ?_⟩
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    have : 4 ≤ k := by omega
    exact_mod_cast this
  have hlog_gt : 2 + 2 / ε < Real.log (k : ℝ) := by
    have hexp_lt : Real.exp (2 + 2 / ε) < (k : ℝ) := by
      have h1 : Real.exp (2 + 2 / ε) ≤ (Nat.ceil (Real.exp (2 + 2 / ε)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp (2 + 2 / ε)) : ℝ) + 4 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    rw [← Real.log_exp (2 + 2 / ε)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hlog_pos : 0 < Real.log (k : ℝ) := by
    have : 0 < 2 / ε := div_pos (by norm_num) hε
    linarith
  set M : ℝ := (1 + ε) * (k : ℝ) ^ 2 / Real.log (k : ℝ) with hM_def
  have hM_nonneg : 0 ≤ M := by positivity
  set n : ℕ := Nat.floor M with hn_def
  have hn_le_M : (n : ℝ) ≤ M := Nat.floor_le hM_nonneg
  have hM_lt_n1 : M - 1 < (n : ℝ) := by
    have := Nat.lt_floor_add_one M
    linarith
  have hR_le_n : R(3, k) ≤ n := by
    apply classicalRamsey_three_le (by omega)
    set d : ℝ := ((k - 1 : ℕ) : ℝ) with hd_def
    have hd_eq : d = (k : ℝ) - 1 := by
      rw [hd_def, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hd3 : (3 : ℝ) ≤ d := by linarith
    have hd_ne0 : d ≠ 0 := by linarith
    have hd_ne1 : d ≠ 1 := by linarith
    have hd_pos : 0 < d := by linarith
    have hlog_d_ge : Real.log (k : ℝ) - 1 / d ≤ Real.log d := by
      have hdiv_pos : 0 < (k : ℝ) / d := div_pos (by linarith) hd_pos
      have hlog_diff : Real.log (k : ℝ) - Real.log d = Real.log ((k : ℝ) / d) :=
        (Real.log_div (by linarith) hd_ne0).symm
      have hle : Real.log ((k : ℝ) / d) ≤ (k : ℝ) / d - 1 := Real.log_le_sub_one_of_pos hdiv_pos
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      have heq : (k : ℝ) / d - 1 = 1 / d := by
        rw [hd_eq]; field_simp [hk1_ne]; ring
      linarith
    have hF_ge : (Real.log (k : ℝ) - 2) / d ≤ shearerF d := by
      simp only [shearerF, hd_ne0, hd_ne1, ↓reduceIte]
      have hd1_pos : 0 < d - 1 := by linarith
      have hnum_ge : d * (Real.log (k : ℝ) - 2) ≤ d * Real.log d - d + 1 := by
        have h1 : d * (Real.log (k : ℝ) - 1 / d) ≤ d * Real.log d :=
          mul_le_mul_of_nonneg_left hlog_d_ge (le_of_lt hd_pos)
        have h2 : d * (Real.log (k : ℝ) - 1 / d) = d * Real.log (k : ℝ) - 1 := by
          field_simp [hd_ne0]
        nlinarith
      have hnum_pos : 0 < d * (Real.log (k : ℝ) - 2) := by
        have : 0 < 2 / ε := div_pos (by norm_num) hε
        nlinarith
      calc (Real.log (k : ℝ) - 2) / d
          = d * (Real.log (k : ℝ) - 2) / d ^ 2 := by field_simp [hd_ne0]
        _ ≤ (d * Real.log d - d + 1) / d ^ 2 :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ ≤ (d * Real.log d - d + 1) / (d - 1) ^ 2 :=
            div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hd1_pos) (by nlinarith)
    have hlog_sub_pos : 0 < Real.log (k : ℝ) - 2 := by
      have : 0 < 2 / ε := div_pos (by norm_num) hε
      linarith
    have hprod_gt : d ^ 2 < (n : ℝ) * (Real.log (k : ℝ) - 2) := by
      have hM_mul : (k : ℝ) ^ 2 < M * (Real.log (k : ℝ) - 2) := by
        rw [hM_def]
        have h1 : 1 < (1 + ε) * (Real.log (k : ℝ) - 2) / Real.log (k : ℝ) := by
          rw [one_lt_div hlog_pos]
          have h2 : 2 < ε * (Real.log (k : ℝ) - 2) := by
            have := (div_lt_iff₀ hε).mp (by linarith : 2 / ε < Real.log (k : ℝ) - 2)
            linarith
          nlinarith
        have h2 : (1 + ε) * (k : ℝ) ^ 2 / Real.log (k : ℝ) * (Real.log (k : ℝ) - 2) =
            (k : ℝ) ^ 2 * ((1 + ε) * (Real.log (k : ℝ) - 2) / Real.log (k : ℝ)) := by ring
        rw [h2]
        nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < (k : ℝ))]
      have hlog_le_k : Real.log (k : ℝ) ≤ (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (by linarith)
      have h1 : (M - 1) * (Real.log (k : ℝ) - 2) < (n : ℝ) * (Real.log (k : ℝ) - 2) :=
        mul_lt_mul_of_pos_right hM_lt_n1 hlog_sub_pos
      nlinarith [hd_eq]
    calc d = d ^ 2 / d := by field_simp [hd_ne0]
      _ < (n : ℝ) * (Real.log (k : ℝ) - 2) / d :=
          div_lt_div_of_pos_right hprod_gt hd_pos
      _ = (n : ℝ) * ((Real.log (k : ℝ) - 2) / d) := by ring
      _ ≤ (n : ℝ) * shearerF d :=
          mul_le_mul_of_nonneg_left hF_ge (Nat.cast_nonneg n)
  exact le_trans (Nat.cast_le.mpr hR_le_n) hn_le_M


/-! ### Part 5: Non-Vacuity, Universal Lower Bound, and All-k Quantitative Shearer Bound -/

theorem shearerF_pos {d : ℝ} (hd : 0 ≤ d) : 0 < shearerF d := by
  rcases le_or_gt d 1 with hd1 | hd1
  · have hge : shearerF 1 ≤ shearerF d :=
      shearerF_antitone hd (by norm_num : (0 : ℝ) ≤ 1) hd1
    have hF1 : shearerF 1 = (1 : ℝ) / 2 := by simp [shearerF]
    linarith
  · have hd0 : 0 < d := by linarith
    have hg : shearerG d ≤ 0 := shearerG_nonpos hd0
    have hdd1 : 0 ≤ d * (d - 1) := mul_nonneg (le_of_lt hd0) (by linarith)
    have hprod : d * (d - 1) * shearerG d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdd1 hg
    have hode := shearer_ode d
    have h1 : 1 ≤ (d + 1) * shearerF d := by linarith
    by_contra hle
    have hnp : (d + 1) * shearerF d ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hle)
    linarith

theorem shearer_explicit_upper_all_k {k : ℕ} (hk : 1 ≤ k) :
    R(3, k) ≤ Nat.floor (((k - 1 : ℕ) : ℝ) / shearerF ((k - 1 : ℕ) : ℝ)) + 1 := by
  apply classicalRamsey_three_le hk
  set d : ℝ := ((k - 1 : ℕ) : ℝ)
  have hF_pos : 0 < shearerF d := shearerF_pos (Nat.cast_nonneg _)
  have hlt : d / shearerF d < (Nat.floor (d / shearerF d) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmul : d < ((Nat.floor (d / shearerF d) : ℝ) + 1) * shearerF d :=
    (div_lt_iff₀ hF_pos).mp hlt
  simpa [Nat.cast_add, Nat.cast_one] using hmul

theorem ramseySet_three_nonempty (k : ℕ) :
    { n : ℕ | ∀ (C : SimpleGraph (Fin n)),
      (SimpleGraph.completeGraph (Fin 3)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ }.Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨0, fun C => Or.inr ?_⟩
    exact ⟨{ toHom := { toFun := id, map_rel' := fun {a} => a.elim0 },
             injective' := Function.injective_id }⟩
  · set d : ℝ := ((k - 1 : ℕ) : ℝ)
    set N : ℕ := Nat.floor (d / shearerF d) + 1
    refine ⟨N, ?_⟩
    -- Reuse classicalRamsey_three_le's membership argument via sInf_mem or direct witness:
    -- Actually, show N is in the set directly!
    intro C
    classical
    by_contra hneither
    rcases not_or.mp hneither with ⟨hno3, hnok⟩
    have htf : IsTriangleFree C := by
      intro a b c hab hbc hac
      apply hno3
      refine ⟨{ toHom := { toFun := ![a, b, c], map_rel' := ?_ }, injective' := ?_ }⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.adj_comm]
      · intro i j hij
        have hab_ne : a ≠ b := C.ne_of_adj hab
        have hbc_ne : b ≠ c := C.ne_of_adj hbc
        have hac_ne : a ≠ c := C.ne_of_adj hac
        fin_cases i <;> fin_cases j <;> simp_all
    have hindep_le : ∀ S : Finset (Fin N), IsIndep C S → S.card ≤ k - 1 := by
      intro S hS
      by_contra hgt
      have hk_le : k ≤ S.card := by omega
      rcases Finset.exists_subset_card_eq hk_le with ⟨T, hTS, hTcard⟩
      let e : Fin k ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
      apply hnok
      refine ⟨{ toHom := { toFun := fun i => (e i).1, map_rel' := ?_ }, injective' := ?_ }⟩
      · intro i j hij
        have hne : (e i).1 ≠ (e j).1 := fun heq => hij (e.injective (Subtype.ext heq))
        exact ⟨hne, hS (e i).1 (hTS (e i).2) (e j).1 (hTS (e j).2)⟩
      · intro i j hij
        exact e.injective (Subtype.ext hij)
    have hdeg_le : ∀ v : Fin N, deg C v ≤ k - 1 := by
      intro v
      apply hindep_le (nbrs C v)
      intro a ha b hb hadj
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact htf v a b ha hadj hb
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := Nat.succ_pos _
      exact Nat.cast_pos.mpr this
    have hd_le : (∑ v : Fin N, (deg C v : ℝ)) / (N : ℝ) ≤ d := by
      rw [div_le_iff₀ hN_pos]
      calc ∑ v : Fin N, (deg C v : ℝ)
          ≤ ∑ _v : Fin N, d := Finset.sum_le_sum fun v _ => Nat.cast_le.mpr (hdeg_le v)
        _ = d * (N : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    have hd_nonneg : 0 ≤ (∑ v : Fin N, (deg C v : ℝ)) / (N : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (le_of_lt hN_pos)
    have hf_le : shearerF d ≤ shearerF ((∑ v : Fin N, (deg C v : ℝ)) / (N : ℝ)) :=
      shearerF_antitone hd_nonneg (Nat.cast_nonneg (α := ℝ) (k - 1)) hd_le
    rcases shearer_indep_bound N C (Fintype.card_fin N) htf with ⟨S, hS_indep, hS_card⟩
    have hS_ub : (S.card : ℝ) ≤ d := Nat.cast_le.mpr (hindep_le S hS_indep)
    have hmul : (N : ℝ) * shearerF d ≤
        (N : ℝ) * shearerF ((∑ v : Fin N, (deg C v : ℝ)) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hf_le (le_of_lt hN_pos)
    have hF_pos : 0 < shearerF d := shearerF_pos (Nat.cast_nonneg _)
    have hlt_fl : d / shearerF d < (N : ℝ) := by
      dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
    have hgt : d < (N : ℝ) * shearerF d := (div_lt_iff₀ hF_pos).mp hlt_fl
    linarith

theorem le_classicalRamsey_three (k : ℕ) : k ≤ R(3, k) := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  have hmem := Nat.sInf_mem (ramseySet_three_nonempty k)
  set n := sInf { m : ℕ | ∀ (C : SimpleGraph (Fin m)),
    (SimpleGraph.completeGraph (Fin 3)).IsContained C ∨
    (SimpleGraph.completeGraph (Fin k)).IsContained Cᶜ }
  rcases hmem (⊥ : SimpleGraph (Fin n)) with hc3 | hck
  · exact False.elim (hc3.elim fun f3 => f3.toHom.map_rel (fun h : (0 : Fin 3) = (1 : Fin 3) => Nat.zero_ne_one (congrArg Fin.val h)))
  · exact hck.elim fun fk => by
      have hcard := Fintype.card_le_of_injective fk fk.injective
      simpa using hcard

end Erdos165

namespace RamseyNumbers

def IsGraphRamsey (n k l : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)

theorem IsGraphRamsey.succ (n k l : ℕ) :
    IsGraphRamsey n k l → IsGraphRamsey (n + 1) k l := by
  intro h G
  let H : SimpleGraph (Fin n) := G.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1))
  have emb : H ↪g G := SimpleGraph.Embedding.comap (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) G
  have embc : (Hᶜ) ↪g (Gᶜ) := (SimpleGraph.Embedding.complEquiv (G := H) (H := G)).toFun emb
  rintro ⟨hG, hGc⟩
  have hH : H.CliqueFree k := SimpleGraph.CliqueFree.comap emb.isContained hG
  have hHc : (Hᶜ).CliqueFree l := SimpleGraph.CliqueFree.comap embc.isContained hGc
  exact (h H) ⟨hH, hHc⟩

theorem IsGraphRamsey.mono {m n k l : ℕ} (hmn : m ≤ n) (hm : IsGraphRamsey m k l) :
    IsGraphRamsey n k l := by
  induction hmn with
  | refl => exact hm
  | @step n' _ ih => exact IsGraphRamsey.succ n' k l ih

theorem IsGraphRamsey.symm (n k l : ℕ) :
    IsGraphRamsey n k l ↔ IsGraphRamsey n l k := by
  constructor <;> intro h G
  · simpa [IsGraphRamsey, and_comm, and_left_comm, and_assoc] using h (Gᶜ)
  · simpa [IsGraphRamsey, and_comm, and_left_comm, and_assoc] using h (Gᶜ)

private lemma not_cliqueFree_iff_completeGraph_isContained {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) :
    ¬ G.CliqueFree k ↔ (SimpleGraph.completeGraph (Fin k)).IsContained G := by
  constructor
  · intro hnot
    unfold SimpleGraph.CliqueFree at hnot
    push Not at hnot
    rcases hnot with ⟨s, hs⟩
    let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hs.2])).symm
    refine ⟨{ toHom := { toFun := fun i => (e i).1, map_rel' := ?_ }, injective' := ?_ }⟩
    · intro i j hij
      exact hs.1 (e i).2 (e j).2 (fun h => hij (e.injective (Subtype.ext h)))
    · intro i j hij
      exact e.injective (Subtype.ext hij)
  · rintro ⟨f⟩ hcf
    let s : Finset V := Finset.univ.map ⟨f, f.injective⟩
    apply hcf s
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      rcases Finset.mem_coe.mp hu |> Finset.mem_map.mp with ⟨i, _, rfl⟩
      rcases Finset.mem_coe.mp hv |> Finset.mem_map.mp with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => huv (congrArg f h)
      exact f.toHom.map_rel hij
    · simp [s]

theorem classicalRamsey_eq_sInf (k l : ℕ) :
    SimpleGraph.classicalRamsey k l = sInf {n : ℕ | IsGraphRamsey n k l} := by
  unfold SimpleGraph.classicalRamsey SimpleGraph.graphRamsey
  congr 1
  ext n
  change (∀ C : SimpleGraph (Fin n),
      (SimpleGraph.completeGraph (Fin k)).IsContained C ∨
      (SimpleGraph.completeGraph (Fin l)).IsContained Cᶜ) ↔
    ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)
  constructor
  · intro h G ⟨hG, hGc⟩
    rcases h G with hc | hcc
    · exact ((not_cliqueFree_iff_completeGraph_isContained G k).mpr hc) hG
    · exact ((not_cliqueFree_iff_completeGraph_isContained (Gᶜ) l).mpr hcc) hGc
  · intro h C
    by_contra hno
    rcases not_or.mp hno with ⟨h1, h2⟩
    apply h C
    refine ⟨?_, ?_⟩
    · by_contra hnot; exact h1 ((not_cliqueFree_iff_completeGraph_isContained C k).mp hnot)
    · by_contra hnot; exact h2 ((not_cliqueFree_iff_completeGraph_isContained (Cᶜ) l).mp hnot)

local notation "R(" k ", " l ")" => SimpleGraph.classicalRamsey k l

private lemma ramsey_eq_of_bounds {N k l : ℕ}
    (hup : IsGraphRamsey N k l)
    (hlow : ∀ m < N, ¬ IsGraphRamsey m k l) :
    R(k, l) = N := by
  rw [classicalRamsey_eq_sInf]
  apply le_antisymm
  · exact Nat.sInf_le hup
  · by_contra hlt
    have hmem : sInf {n : ℕ | IsGraphRamsey n k l} ∈ {n : ℕ | IsGraphRamsey n k l} :=
      Nat.sInf_mem ⟨N, hup⟩
    exact hlow _ (Nat.lt_of_not_le hlt) hmem

private lemma ramsey_eq_succ_of_witness {m k l : ℕ}
    (hup : IsGraphRamsey (m + 1) k l)
    (hwit : ∃ G : SimpleGraph (Fin m), G.CliqueFree k ∧ (Gᶜ).CliqueFree l) :
    R(k, l) = m + 1 := by
  refine ramsey_eq_of_bounds hup ?_
  intro n hn hram
  have hm : IsGraphRamsey m k l := IsGraphRamsey.mono (by omega : n ≤ m) hram
  rcases hwit with ⟨G, hG⟩
  exact hm G hG

private lemma ramsey_ge_succ_of_witness {m k l : ℕ}
    (hne : ∃ N, IsGraphRamsey N k l)
    (hwit : ∃ G : SimpleGraph (Fin m), G.CliqueFree k ∧ (Gᶜ).CliqueFree l) :
    m + 1 ≤ R(k, l) := by
  rw [classicalRamsey_eq_sInf]
  by_contra hlt
  rcases hne with ⟨N, hN⟩
  have hmem : sInf {n : ℕ | IsGraphRamsey n k l} ∈ {n : ℕ | IsGraphRamsey n k l} :=
    Nat.sInf_mem ⟨N, hN⟩
  have hm : IsGraphRamsey m k l := IsGraphRamsey.mono (by omega) hmem
  rcases hwit with ⟨G, hG⟩
  exact hm G hG

/-! ### Analytical 0-decide Graver-Yackel Cascade -/

private def IsTriFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj a c

private def IsIndepSet {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

private def Avoids3 {V : Type} (G : SimpleGraph V) (l : ℕ) : Prop :=
  IsTriFree G ∧ ∀ S : Finset V, IsIndepSet G S → S.card < l

private def NoAvoid3 (n l : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → ¬ Avoids3 G l

private lemma avoids3_of_cliqueFree {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (l : ℕ)
    (hG : G.CliqueFree 3) (hGc : (Gᶜ).CliqueFree l) : Avoids3 G l := by
  refine ⟨?_, ?_⟩
  · intro a b c hab hbc hac
    have hab_ne : a ≠ b := G.ne_of_adj hab
    have hbc_ne : b ≠ c := G.ne_of_adj hbc
    have hac_ne : a ≠ c := G.ne_of_adj hac
    let s : Finset V := {a, b, c}
    apply hG s
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      have hx' : x = a ∨ x = b ∨ x = c := by
        simpa [s] using (Finset.mem_coe.mp hx)
      have hy' : y = a ∨ y = b ∨ y = c := by
        simpa [s] using (Finset.mem_coe.mp hy)
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      · exact False.elim (hxy rfl)
      · exact hab
      · exact hac
      · exact (G.adj_comm _ _).mp hab
      · exact False.elim (hxy rfl)
      · exact hbc
      · exact (G.adj_comm _ _).mp hac
      · exact (G.adj_comm _ _).mp hbc
      · exact False.elim (hxy rfl)
    · have ha_not : a ∉ ({b, c} : Finset V) := by simp [hab_ne, hac_ne]
      have hb_not : b ∉ ({c} : Finset V) := by simp [hbc_ne]
      dsimp only [s]
      rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
        Finset.card_singleton]
  · intro S hS
    by_contra hge
    have hle : l ≤ S.card := Nat.le_of_not_lt hge
    rcases Finset.exists_subset_card_eq hle with ⟨T, hTS, hTcard⟩
    apply hGc T
    refine ⟨?_, hTcard⟩
    intro x hx y hy hxy
    exact ⟨hxy, hS x (hTS (Finset.mem_coe.mp hx)) y (hTS (Finset.mem_coe.mp hy))⟩

private lemma isGraphRamsey_of_noAvoid3 {n l : ℕ} (h : NoAvoid3 n l) :
    IsGraphRamsey n 3 l := by
  intro G ⟨hG, hGc⟩
  classical
  exact h G (Fintype.card_fin n) (avoids3_of_cliqueFree G l hG hGc)

private lemma noAvoid3_mono {m n l : ℕ} (hmn : m ≤ n) (hm : NoAvoid3 m l) : NoAvoid3 n l := by
  intro V _ _ G _ hcard hav
  have hle : m ≤ (Finset.univ : Finset V).card := by simpa [hcard] using hmn
  rcases Finset.exists_subset_card_eq hle with ⟨T, _, hTcard⟩
  let H : SimpleGraph {u : V // u ∈ T} := G.comap Subtype.val
  classical
  apply hm H (by rw [Fintype.card_coe, hTcard])
  refine ⟨fun a b c hab hbc hac => hav.1 a.1 b.1 c.1 hab hbc hac, ?_⟩
  intro S hS
  let S' : Finset V := S.map ⟨Subtype.val, Subtype.val_injective⟩
  have hS'_ind : IsIndepSet G S' := by
    intro x hx y hy
    rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hS a ha b hb
  simpa [S'] using hav.2 S' hS'_ind

private def nbrs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => G.Adj v u)

private def nonNbrs {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  Finset.univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)

private def deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (nbrs G v).card

private def mv {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  ∑ u : {x : V // x ∈ nonNbrs G v}, deg (G.comap (Subtype.val : {x : V // x ∈ nonNbrs G v} → V)) u

private lemma card_nonNbrs_add_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (nonNbrs G v).card + 1 + deg G v = Fintype.card V := by
  have hdisj : Disjoint (nonNbrs G v) (insert v (nbrs G v)) := by
    rw [Finset.disjoint_left]
    intro u hu1 hu2
    simp only [nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu1
    simp only [Finset.mem_insert, nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu2
    rcases hu2 with rfl | hadj
    · exact hu1.1 rfl
    · exact hu1.2 hadj
  have hunion : nonNbrs G v ∪ insert v (nbrs G v) = Finset.univ := by
    ext u
    simp only [Finset.mem_union, nonNbrs, Finset.mem_insert, nbrs, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases huv : u = v
    · exact Or.inr (Or.inl huv)
    · by_cases hadj : G.Adj v u
      · exact Or.inr (Or.inr hadj)
      · exact Or.inl ⟨huv, hadj⟩
  have hv_notin : v ∉ nbrs G v := by simp [nbrs]
  have h1 := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Finset.card_insert_of_notMem hv_notin] at h1
  dsimp only [deg]
  omega

private lemma nbrs_isIndepSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (htf : IsTriFree G) (v : V) :
    IsIndepSet G (nbrs G v) := by
  intro a ha b hb hadj
  simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact htf v a b ha hadj hb

private lemma nonNbrs_avoids3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {l : ℕ}
    (hav : Avoids3 G (l + 1)) (v : V) :
    Avoids3 (G.comap (Subtype.val : {x : V // x ∈ nonNbrs G v} → V)) l := by
  refine ⟨fun a b c hab hbc hac => hav.1 a.1 b.1 c.1 hab hbc hac, ?_⟩
  intro T hT
  let T' : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset V := insert v T'
  have hv_notin : v ∉ T' := by
    intro hv
    rcases Finset.mem_map.mp hv with ⟨⟨u, hu⟩, _, huv⟩
    simp only [Function.Embedding.coeFn_mk] at huv
    subst huv
    simp only [nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact hu.1 rfl
  have hS_ind : IsIndepSet G S := by
    intro x hx y hy
    simp only [S, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact G.loopless.irrefl _
      · rcases Finset.mem_map.mp hy' with ⟨⟨u, hu⟩, _, rfl⟩
        simp only [nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact hu.2
    · rcases hy with rfl | hy'
      · rcases Finset.mem_map.mp hx' with ⟨⟨u, hu⟩, _, rfl⟩
        simp only [nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact fun hadj => hu.2 ((G.adj_comm _ _).mp hadj)
      · rcases Finset.mem_map.mp hx' with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy' with ⟨b, hb, rfl⟩
        exact hT a ha b hb
  have hcard : S.card = T.card + 1 := by
    rw [Finset.card_insert_of_notMem hv_notin, Finset.card_map]
  have hlt := hav.2 S hS_ind
  omega

private lemma deg_bounds_of_avoids3 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n m l : ℕ}
    (hcard : Fintype.card V = n)
    (hav : Avoids3 G (l + 1))
    (hm : NoAvoid3 m l) (v : V) :
    n - m ≤ deg G v ∧ deg G v ≤ l := by
  have hhi : deg G v < l + 1 := hav.2 (nbrs G v) (nbrs_isIndepSet G hav.1 v)
  have hnon_lt : (nonNbrs G v).card < m := by
    by_contra hge
    have hle : m ≤ (nonNbrs G v).card := Nat.le_of_not_lt hge
    classical
    exact noAvoid3_mono hle hm (G.comap (Subtype.val : {x : V // x ∈ nonNbrs G v} → V))
      (Fintype.card_coe (nonNbrs G v)) (nonNbrs_avoids3 G hav v)
  have hpart := card_nonNbrs_add_deg G v
  rw [hcard] at hpart
  omega


private lemma sum_mv_int {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hcard : Fintype.card V = n)
    (htf : IsTriFree G) :
    (∑ v : V, (mv G v : ℤ)) = ∑ u : V, ((n : ℤ) * (deg G u : ℤ) - 2 * (deg G u : ℤ) ^ 2) := by
  have hsub_sum : ∀ (s : Finset V) (f : V → ℕ),
      ∑ x ∈ s, f x = ∑ x : V, if x ∈ s then f x else 0 := by
    intro s f; rw [← Finset.sum_filter]; congr 1; ext x; simp
  have hstep1 : ∀ v : V, mv G v =
      ∑ u : V, ∑ w : V, if (u ∈ nonNbrs G v ∧ w ∈ nonNbrs G v ∧ G.Adj u w) then 1 else 0 := by
    intro v
    dsimp only [mv]
    have hdeg_gv : ∀ u : {x : V // x ∈ nonNbrs G v},
        deg (G.comap (Subtype.val : {x : V // x ∈ nonNbrs G v} → V)) u =
          ∑ w : V, if (w ∈ nonNbrs G v ∧ G.Adj u.1 w) then 1 else 0 := by
      intro u
      dsimp only [deg, nbrs]
      rw [Finset.card_filter]
      simp only [SimpleGraph.comap_adj]
      rw [Finset.sum_coe_sort (nonNbrs G v) (fun w => if G.Adj u.1 w then 1 else 0), hsub_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : w ∈ nonNbrs G v <;> by_cases ha : G.Adj u.1 w <;> simp [hw, ha]
    simp_rw [hdeg_gv]
    rw [Finset.sum_coe_sort (nonNbrs G v)
      (fun u => ∑ w : V, if (w ∈ nonNbrs G v ∧ G.Adj u w) then 1 else 0), hsub_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ nonNbrs G v <;> simp [hu]
  have hswap : (∑ v : V, mv G v) =
      ∑ u : V, ∑ w : V, ∑ v : V,
        if (u ∈ nonNbrs G v ∧ w ∈ nonNbrs G v ∧ G.Adj u w) then 1 else 0 := by
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
  have hedge_count : ∀ u w : V,
      ((∑ v : V, if (u ∈ nonNbrs G v ∧ w ∈ nonNbrs G v ∧ G.Adj u w) then 1 else 0 : ℕ) : ℤ) =
        if G.Adj u w then ((n : ℤ) - (deg G u : ℤ) - (deg G w : ℤ)) else 0 := by
    intro u w
    by_cases hadj : G.Adj u w
    · simp only [hadj, and_true, ↓reduceIte]
      let Nu : Finset V := insert u (nbrs G u)
      let Nw : Finset V := insert w (nbrs G w)
      have hu_notin : u ∉ nbrs G u := by simp [nbrs]
      have hw_notin : w ∉ nbrs G w := by simp [nbrs]
      have hNu_card : Nu.card = deg G u + 1 := Finset.card_insert_of_notMem hu_notin
      have hNw_card : Nw.card = deg G w + 1 := Finset.card_insert_of_notMem hw_notin
      have huw_ne : u ≠ w := G.ne_of_adj hadj
      have hinter : Nu ∩ Nw = {u, w} := by
        ext z
        simp only [Nu, Nw, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨rfl | huz, rfl | hwz⟩
          · exact Or.inl rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (htf u w z hadj hwz huz)
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inr ((G.adj_comm _ _).mp hadj)⟩
          · exact ⟨Or.inr hadj, Or.inl rfl⟩
      have hinter_card : (Nu ∩ Nw).card = 2 := by rw [hinter, Finset.card_pair huw_ne]
      have hunion_card : (Nu ∪ Nw).card = deg G u + deg G w := by
        have h := Finset.card_union_add_card_inter Nu Nw; omega
      have hfilt : (Finset.univ.filter (fun v : V => u ∈ nonNbrs G v ∧ w ∈ nonNbrs G v)) =
          (Nu ∪ Nw)ᶜ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonNbrs, Finset.mem_compl,
          Finset.mem_union, Nu, Nw, Finset.mem_insert, nbrs]
        constructor
        · rintro ⟨⟨huv, hvu⟩, ⟨hwv, hvw⟩⟩ hmem
          rcases hmem with (rfl | hadj1) | (rfl | hadj2)
          · exact huv rfl
          · exact hvu ((G.adj_comm _ _).mp hadj1)
          · exact hwv rfl
          · exact hvw ((G.adj_comm _ _).mp hadj2)
        · intro hnot
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · rintro rfl; exact hnot (Or.inl (Or.inl rfl))
          · intro h; exact hnot (Or.inl (Or.inr ((G.adj_comm _ _).mp h)))
          · rintro rfl; exact hnot (Or.inr (Or.inl rfl))
          · intro h; exact hnot (Or.inr (Or.inr ((G.adj_comm _ _).mp h)))
      have hsum_nat : (∑ v : V, if (u ∈ nonNbrs G v ∧ w ∈ nonNbrs G v) then 1 else 0) =
          n - (deg G u + deg G w) := by
        rw [← Finset.card_filter, hfilt, Finset.card_compl, hcard, hunion_card]
      have hle : deg G u + deg G w ≤ n := by
        rw [← hunion_card, ← hcard]; exact Finset.card_le_univ _
      rw [hsum_nat]; omega
    · simp [hadj]
  have hmv_eq : (∑ v : V, (mv G v : ℤ)) =
      ∑ u : V, ∑ w : V,
        if G.Adj u w then ((n : ℤ) - (deg G u : ℤ) - (deg G w : ℤ)) else 0 := by
    have h1 : (∑ v : V, (mv G v : ℤ)) = ((∑ v : V, mv G v : ℕ) : ℤ) := by rw [Nat.cast_sum]
    rw [h1, hswap]
    push_cast
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    have := hedge_count u w; push_cast at this; exact this
  rw [hmv_eq]
  have hsplit : ∀ u w : V,
      (if G.Adj u w then ((n : ℤ) - (deg G u : ℤ) - (deg G w : ℤ)) else 0) =
      (if G.Adj u w then (n : ℤ) - (deg G u : ℤ) else 0) -
      (if G.Adj u w then (deg G w : ℤ) else 0) := by
    intro u w; by_cases h : G.Adj u w <;> simp [h]
  have hlhs_split : (∑ u : V, ∑ w : V, if G.Adj u w then ((n : ℤ) - (deg G u : ℤ) - (deg G w : ℤ)) else 0) =
      (∑ u : V, ∑ w : V, if G.Adj u w then (n : ℤ) - (deg G u : ℤ) else 0) -
      (∑ u : V, ∑ w : V, if G.Adj u w then (deg G w : ℤ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => hsplit u w
  rw [hlhs_split]
  have hAB : ∑ u : V, ∑ w : V, (if G.Adj u w then (n : ℤ) - (deg G u : ℤ) else 0) =
      ∑ u : V, ((n : ℤ) * (deg G u : ℤ) - (deg G u : ℤ) ^ 2) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    dsimp only [deg, nbrs]; ring
  have hC : ∑ u : V, ∑ w : V, (if G.Adj u w then (deg G w : ℤ) else 0) =
      ∑ u : V, (deg G u : ℤ) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hsym : ∀ u : V, (if G.Adj u w then (deg G w : ℤ) else 0) =
        (if G.Adj w u then (deg G w : ℤ) else 0) := fun u => by simp only [G.adj_comm]
    simp_rw [hsym, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    dsimp only [deg, nbrs]; ring
  rw [hAB, hC]
  have hgoal : (∑ u : V, ((n : ℤ) * (deg G u : ℤ) - (deg G u : ℤ) ^ 2)) - (∑ u : V, (deg G u : ℤ) ^ 2) =
      ∑ u : V, ((n : ℤ) * (deg G u : ℤ) - (deg G u : ℤ) ^ 2 - (deg G u : ℤ) ^ 2) := (Finset.sum_sub_distrib _ _).symm
  rw [hgoal]
  exact Finset.sum_congr rfl fun u _ => by ring

private lemma even_sum_deg_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∃ e : ℕ, (∑ u : Fin n, deg G u) = 2 * e := by
  let P : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
  let P1 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)
  let P2 : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.2 < p.1 ∧ G.Adj p.1 p.2)
  have hsum : (∑ u : Fin n, deg G u) = P.card := by
    dsimp only [deg, nbrs, P]
    simp_rw [Finset.card_filter]
    rw [← Finset.univ_product_univ, Finset.sum_product]
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [P1, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1.1 hp2.1
  have hunion : P1 ∪ P2 = P := by
    ext ⟨a, b⟩
    simp only [P1, P2, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro hadj
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl ⟨hlt, hadj⟩
      · exact False.elim (G.loopless.irrefl a hadj)
      · exact Or.inr ⟨hgt, hadj⟩
  have hmap : P2 = P1.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨a, b⟩
    simp only [P2, P1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Prod.exists]
    constructor
    · intro ⟨hba, hadj⟩
      exact ⟨b, a, ⟨hba, (G.adj_comm _ _).mp hadj⟩, rfl⟩
    · rintro ⟨x, y, ⟨hxy, hadj⟩, hswap⟩
      cases hswap
      exact ⟨hxy, (G.adj_comm _ _).mp hadj⟩
  refine ⟨P1.card, ?_⟩
  rw [hsum, ← hunion, Finset.card_union_of_disjoint hdisj, hmap, Finset.card_map]
  omega

private lemma noAvoid3_zero : NoAvoid3 0 0 := by
  intro V _ _ G _ _ hav
  have := hav.2 ∅ (by simp [IsIndepSet])
  omega

private lemma noAvoid3_one : NoAvoid3 1 1 := by
  intro V _ _ G _ hcard hav
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v, _⟩
  have hlt := hav.2 {v} (by intro x hx y hy; simp only [Finset.mem_singleton] at hx hy; subst hx hy; exact G.loopless.irrefl _)
  simp at hlt

private lemma noAvoid3_three_two : NoAvoid3 3 2 := by
  intro V _ _ G _ hcard hav
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v, _⟩
  have hb := deg_bounds_of_avoids3 G hcard hav noAvoid3_one v
  omega

private lemma noAvoid3_six_three : NoAvoid3 6 3 := by
  intro V _ _ G _ hcard hav
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v, _⟩
  have hb := deg_bounds_of_avoids3 G hcard hav noAvoid3_three_two v
  omega

private lemma noAvoid3_nine_four : NoAvoid3 9 4 := by
  intro V _ _ G _ hcard hav
  let e : Fin 9 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let G' : SimpleGraph (Fin 9) := G.comap e
  classical
  have hav' : Avoids3 G' 4 := by
    refine ⟨fun a b c hab hbc hac => hav.1 (e a) (e b) (e c) hab hbc hac, ?_⟩
    intro S hS
    let S' : Finset V := S.map e.toEmbedding
    have hS'_ind : IsIndepSet G S' := by
      intro x hx y hy
      rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact hS a ha b hb
    simpa [S'] using hav.2 S' hS'_ind
  have hdeg3 : ∀ v : Fin 9, deg G' v = 3 := by
    intro v
    have hb := deg_bounds_of_avoids3 G' (Fintype.card_fin 9) hav' noAvoid3_six_three v
    omega
  have hsum27 : (∑ v : Fin 9, deg G' v) = 27 := by
    simp [hdeg3]
  rcases even_sum_deg_fin G' with ⟨m, hm⟩
  omega

private lemma noAvoid3_fourteen_five : NoAvoid3 14 5 := by
  intro V _ _ G _ hcard hav
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v, _⟩
  have hb := deg_bounds_of_avoids3 G hcard hav noAvoid3_nine_four v
  omega


private lemma avoids3_three_card3_sum_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 3)
    (hav : Avoids3 G 3) : 2 ≤ ∑ u : V, deg G u := by
  have hex : ∃ u w : V, G.Adj u w := by
    by_contra hno
    push Not at hno
    have hind : IsIndepSet G Finset.univ := fun u _ w _ => hno u w
    have hlt := hav.2 Finset.univ hind
    rw [Finset.card_univ, hcard] at hlt
    omega
  rcases hex with ⟨u, w, huw⟩
  have hne : u ≠ w := G.ne_of_adj huw
  have hdu : 1 ≤ deg G u := Finset.card_pos.mpr ⟨w, by simp [nbrs, huw]⟩
  have hdw : 1 ≤ deg G w := Finset.card_pos.mpr ⟨u, by simp [nbrs, (G.adj_comm _ _).mp huw]⟩
  have hsub : ∑ x ∈ ({u, w} : Finset V), deg G x ≤ ∑ x : V, deg G x :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [Finset.sum_pair hne] at hsub
  omega

private lemma avoids3_three_card4_sum_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 4)
    (hav : Avoids3 G 3) : 4 ≤ ∑ u : V, deg G u := by
  have h1 : ∀ u : V, 1 ≤ deg G u := fun u =>
    (deg_bounds_of_avoids3 G hcard hav noAvoid3_three_two u).1
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun u _ => h1 u
  simp [hcard] at hsum
  exact hsum

private lemma avoids3_three_card5_deg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 5)
    (hav : Avoids3 G 3) : (∀ u : V, deg G u = 2) ∧ (∑ u : V, deg G u) = 10 := by
  have h2 : ∀ u : V, deg G u = 2 := by
    intro u
    have hb := deg_bounds_of_avoids3 G hcard hav noAvoid3_three_two u
    omega
  refine ⟨h2, ?_⟩
  simp [h2, hcard]

private lemma deg_comap_eq_card_filter {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (x : {u : V // u ∈ S}) :
    deg (G.comap (Subtype.val : {u : V // u ∈ S} → V)) x =
      (S.filter (fun y => G.Adj x.1 y)).card := by
  dsimp only [deg, nbrs]
  rw [Finset.card_filter, Finset.card_filter]
  simp only [SimpleGraph.comap_adj]
  exact Finset.sum_coe_sort S (fun y => if G.Adj x.1 y then 1 else 0)

private lemma avoids3_four_card7 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 7)
    (hav : Avoids3 G 4) :
    (12 ≤ ∑ u : V, deg G u) ∧
      ((∑ u : V, deg G u) = 12 →
        ∃ w u : V, G.Adj w u ∧ (nonNbrs G w).card = 5 ∧ ∀ c ∈ nonNbrs G w, ¬ G.Adj u c) := by
  have hdeg : ∀ v : V, 1 ≤ deg G v ∧ deg G v ≤ 3 := fun v =>
    deg_bounds_of_avoids3 G hcard hav noAvoid3_six_three v
  let f3 : V → ℤ := fun v => if deg G v = 3 then 1 else 0
  have hmv_lb : ∀ v : V, (16 : ℤ) - 6 * (deg G v : ℤ) + 4 * f3 v ≤ (mv G v : ℤ) := by
    intro v
    have hb := hdeg v
    have hpart := card_nonNbrs_add_deg G v
    rw [hcard] at hpart
    have hav_v := nonNbrs_avoids3 G hav v
    have hcard_v : Fintype.card {x : V // x ∈ nonNbrs G v} = (nonNbrs G v).card :=
      Fintype.card_coe _
    rcases (by omega : deg G v = 1 ∨ deg G v = 2 ∨ deg G v = 3) with h1 | h2 | h3
    · have hc5 : Fintype.card {x : V // x ∈ nonNbrs G v} = 5 := by omega
      have hm10 : mv G v = 10 := (avoids3_three_card5_deg _ hc5 hav_v).2
      dsimp only [f3]; rw [h1, hm10]; norm_num
    · have hc4 : Fintype.card {x : V // x ∈ nonNbrs G v} = 4 := by omega
      have hm4 : 4 ≤ mv G v := avoids3_three_card4_sum_deg _ hc4 hav_v
      dsimp only [f3]; rw [h2]; omega
    · have hc3 : Fintype.card {x : V // x ∈ nonNbrs G v} = 3 := by omega
      have hm2 : 2 ≤ mv G v := avoids3_three_card3_sum_deg _ hc3 hav_v
      dsimp only [f3]; rw [h3]; omega
  have hrhs_eq : ∀ v : V,
      ((7 : ℕ) : ℤ) * (deg G v : ℤ) - 2 * (deg G v : ℤ) ^ 2 =
        4 + (deg G v : ℤ) - 4 * f3 v := by
    intro v
    have hb := hdeg v
    rcases (by omega : deg G v = 1 ∨ deg G v = 2 ∨ deg G v = 3) with h1 | h2 | h3
    · dsimp only [f3]; rw [h1]; norm_num
    · dsimp only [f3]; rw [h2]; norm_num
    · dsimp only [f3]; rw [h3]; norm_num
  have hsum_lb : ∑ v : V, ((16 : ℤ) - 6 * (deg G v : ℤ) + 4 * f3 v) ≤ ∑ v : V, (mv G v : ℤ) :=
    Finset.sum_le_sum fun v _ => hmv_lb v
  rw [sum_mv_int G hcard hav.1, Finset.sum_congr rfl fun v _ => hrhs_eq v] at hsum_lb
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    hcard, nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
  have hf3_nonneg : 0 ≤ ∑ v : V, f3 v :=
    Finset.sum_nonneg fun v _ => by dsimp only [f3]; split_ifs <;> norm_num
  have hcast_sum : (∑ v : V, (deg G v : ℤ)) = ((∑ v : V, deg G v : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  have h12 : 12 ≤ ∑ u : V, deg G u := by omega
  refine ⟨h12, fun hS12 => ?_⟩
  have hf3_zero : ∑ v : V, f3 v = 0 := by omega
  have hno3 : ∀ v : V, deg G v ≤ 2 := by
    intro v
    have hv0 : f3 v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by dsimp only [f3]; split_ifs <;> norm_num)).mp
        hf3_zero v (Finset.mem_univ v)
    have hb := hdeg v
    dsimp only [f3] at hv0
    split_ifs at hv0 with h3
    · norm_num at hv0
    · omega
  have hex1 : ∃ w : V, deg G w = 1 := by
    by_contra hno1
    push Not at hno1
    have h2 : ∀ v : V, 2 ≤ deg G v := fun v => by have := hdeg v; have := hno1 v; omega
    have hge14 := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => h2 v
    simp [hcard] at hge14
    omega
  rcases hex1 with ⟨w, hw1⟩
  rcases Finset.card_eq_one.mp hw1 with ⟨u, hu_eq⟩
  have hwu : G.Adj w u := by
    have : u ∈ nbrs G w := by rw [hu_eq]; simp
    simpa [nbrs] using this
  have hw_non5 : (nonNbrs G w).card = 5 := by
    have := card_nonNbrs_add_deg G w; omega
  refine ⟨w, u, hwu, hw_non5, fun c hc hadj_uc => ?_⟩
  have hc5 : Fintype.card {x : V // x ∈ nonNbrs G w} = 5 := by
    rw [Fintype.card_coe]; exact hw_non5
  have hdeg_c2 : deg (G.comap (Subtype.val : {x : V // x ∈ nonNbrs G w} → V)) ⟨c, hc⟩ = 2 :=
    (avoids3_three_card5_deg _ hc5 (nonNbrs_avoids3 G hav w)).1 ⟨c, hc⟩
  rw [deg_comap_eq_card_filter] at hdeg_c2
  let Nc : Finset V := (nonNbrs G w).filter (fun y => G.Adj c y)
  have hu_not_non : u ∉ nonNbrs G w := by simp [nonNbrs, hwu]
  have hu_not_Nc : u ∉ Nc := fun h => hu_not_non (Finset.mem_filter.mp h).1
  have hsub : insert u Nc ⊆ nbrs G c := by
    intro y hy
    simp only [Finset.mem_insert, Nc, Finset.mem_filter] at hy
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy with rfl | ⟨_, hcy⟩
    · exact (G.adj_comm _ _).mp hadj_uc
    · exact hcy
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hu_not_Nc] at hcard_le
  change Nc.card + 1 ≤ deg G c at hcard_le
  have hc_le2 := hno3 c
  dsimp only [Nc] at hcard_le hdeg_c2
  omega

private lemma avoids3_four_card8 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 8)
    (hav : Avoids3 G 4) : 20 ≤ ∑ u : V, deg G u := by
  have hdeg : ∀ v : V, 2 ≤ deg G v ∧ deg G v ≤ 3 := fun v =>
    deg_bounds_of_avoids3 G hcard hav noAvoid3_six_three v
  have hmv_lb : ∀ v : V, (22 : ℤ) - 6 * (deg G v : ℤ) ≤ (mv G v : ℤ) := by
    intro v
    have hb := hdeg v
    have hpart := card_nonNbrs_add_deg G v; rw [hcard] at hpart
    have hav_v := nonNbrs_avoids3 G hav v
    rcases (by omega : deg G v = 2 ∨ deg G v = 3) with h2 | h3
    · have hc5 : Fintype.card {x : V // x ∈ nonNbrs G v} = 5 := by
        rw [Fintype.card_coe]; omega
      have hm10 : mv G v = 10 := (avoids3_three_card5_deg _ hc5 hav_v).2
      rw [h2, hm10]; norm_num
    · have hc4 : Fintype.card {x : V // x ∈ nonNbrs G v} = 4 := by
        rw [Fintype.card_coe]; omega
      have hm4 : 4 ≤ mv G v := avoids3_three_card4_sum_deg _ hc4 hav_v
      rw [h3]; omega
  have hrhs_eq : ∀ v : V,
      ((8 : ℕ) : ℤ) * (deg G v : ℤ) - 2 * (deg G v : ℤ) ^ 2 = 12 - 2 * (deg G v : ℤ) := by
    intro v; have hb := hdeg v
    rcases (by omega : deg G v = 2 ∨ deg G v = 3) with h2 | h3
    · rw [h2]; norm_num
    · rw [h3]; norm_num
  have hsum_lb : ∑ v : V, ((22 : ℤ) - 6 * (deg G v : ℤ)) ≤ ∑ v : V, (mv G v : ℤ) :=
    Finset.sum_le_sum fun v _ => hmv_lb v
  rw [sum_mv_int G hcard hav.1, Finset.sum_congr rfl fun v _ => hrhs_eq v] at hsum_lb
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, ← Finset.mul_sum] at hsum_lb
  have hcast_sum : (∑ v : V, (deg G v : ℤ)) = ((∑ v : V, deg G v : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  omega

private lemma avoids3_five_card12 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 12)
    (hav : Avoids3 G 5) :
    (40 ≤ ∑ u : V, deg G u) ∧
      ((∑ u : V, deg G u) = 40 → ∃ b : V, deg G b = 4 ∧ mv G b = 12) := by
  have hdeg : ∀ v : V, 3 ≤ deg G v ∧ deg G v ≤ 4 := fun v =>
    deg_bounds_of_avoids3 G hcard hav noAvoid3_nine_four v
  have hmv_lb : ∀ v : V, (44 : ℤ) - 8 * (deg G v : ℤ) ≤ (mv G v : ℤ) := by
    intro v
    have hb := hdeg v
    have hpart := card_nonNbrs_add_deg G v; rw [hcard] at hpart
    have hav_v := nonNbrs_avoids3 G hav v
    rcases (by omega : deg G v = 3 ∨ deg G v = 4) with h3 | h4
    · have hc8 : Fintype.card {x : V // x ∈ nonNbrs G v} = 8 := by
        rw [Fintype.card_coe]; omega
      have hm20 : 20 ≤ mv G v := avoids3_four_card8 _ hc8 hav_v
      rw [h3]; omega
    · have hc7 : Fintype.card {x : V // x ∈ nonNbrs G v} = 7 := by
        rw [Fintype.card_coe]; omega
      have hm12 : 12 ≤ mv G v := (avoids3_four_card7 _ hc7 hav_v).1
      rw [h4]; omega
  have hrhs_eq : ∀ v : V,
      ((12 : ℕ) : ℤ) * (deg G v : ℤ) - 2 * (deg G v : ℤ) ^ 2 = 24 - 2 * (deg G v : ℤ) := by
    intro v; have hb := hdeg v
    rcases (by omega : deg G v = 3 ∨ deg G v = 4) with h3 | h4
    · rw [h3]; norm_num
    · rw [h4]; norm_num
  have hsum_lb : ∑ v : V, ((44 : ℤ) - 8 * (deg G v : ℤ)) ≤ ∑ v : V, (mv G v : ℤ) :=
    Finset.sum_le_sum fun v _ => hmv_lb v
  have hsum_eq := sum_mv_int G hcard hav.1
  rw [Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hrhs_eq v] at hsum_eq
  have hlhs_simp : ∑ v : V, ((44 : ℤ) - 8 * (deg G v : ℤ)) =
      12 * 44 - 8 * ((∑ v : V, deg G v : ℕ) : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]; ring
  have hrhs_simp : ∑ v : V, ((24 : ℤ) - 2 * (deg G v : ℤ)) =
      12 * 24 - 2 * ((∑ v : V, deg G v : ℕ) : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]; ring
  have h40 : 40 ≤ ∑ u : V, deg G u := by omega
  refine ⟨h40, fun hS40 => ?_⟩
  have hdiff_zero : ∑ v : V, ((mv G v : ℤ) - ((44 : ℤ) - 8 * (deg G v : ℤ))) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, hrhs_simp, hlhs_simp, hS40]; norm_num
  have htight : ∀ v : V, (mv G v : ℤ) = (44 : ℤ) - 8 * (deg G v : ℤ) := by
    intro v
    have hv :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hmv_lb x))).mp
        hdiff_zero v (Finset.mem_univ v)
    linarith
  have hex4 : ∃ b : V, deg G b = 4 := by
    by_contra hno4
    push Not at hno4
    have h3 : ∀ v : V, deg G v ≤ 3 := fun v => by have := hdeg v; have := hno4 v; omega
    have hle36 := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => h3 v
    simp [hcard] at hle36
    omega
  rcases hex4 with ⟨b, hb4⟩
  refine ⟨b, hb4, ?_⟩
  have := htight b; rw [hb4] at this; omega


private lemma avoids3_five_card13 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 13)
    (hav : Avoids3 G 5) : 52 ≤ ∑ u : V, deg G u := by
  have h4 : ∀ u : V, 4 ≤ deg G u := fun u =>
    (deg_bounds_of_avoids3 G hcard hav noAvoid3_nine_four u).1
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun u _ => h4 u
  simp [hcard] at hsum
  exact hsum

private lemma noAvoid3_eighteen_six : NoAvoid3 18 6 := by
  intro V _ _ G _ hcard hav
  have hdeg : ∀ v : V, 4 ≤ deg G v ∧ deg G v ≤ 5 := fun v =>
    deg_bounds_of_avoids3 G hcard hav noAvoid3_fourteen_five v
  have hmv_lb : ∀ v : V, (100 : ℤ) - 12 * (deg G v : ℤ) ≤ (mv G v : ℤ) := by
    intro v
    have hb := hdeg v
    have hpart := card_nonNbrs_add_deg G v; rw [hcard] at hpart
    have hav_v := nonNbrs_avoids3 G hav v
    rcases (by omega : deg G v = 4 ∨ deg G v = 5) with h4 | h5
    · have hc13 : Fintype.card {x : V // x ∈ nonNbrs G v} = 13 := by
        rw [Fintype.card_coe]; omega
      have hm52 : 52 ≤ mv G v := avoids3_five_card13 _ hc13 hav_v
      rw [h4]; omega
    · have hc12 : Fintype.card {x : V // x ∈ nonNbrs G v} = 12 := by
        rw [Fintype.card_coe]; omega
      have hm40 : 40 ≤ mv G v := (avoids3_five_card12 _ hc12 hav_v).1
      rw [h5]; omega
  have hrhs_eq : ∀ v : V,
      ((18 : ℕ) : ℤ) * (deg G v : ℤ) - 2 * (deg G v : ℤ) ^ 2 = 40 := by
    intro v; have hb := hdeg v
    rcases (by omega : deg G v = 4 ∨ deg G v = 5) with h4 | h5
    · rw [h4]; norm_num
    · rw [h5]; norm_num
  have hsum_lb : ∑ v : V, ((100 : ℤ) - 12 * (deg G v : ℤ)) ≤ ∑ v : V, (mv G v : ℤ) :=
    Finset.sum_le_sum fun v _ => hmv_lb v
  have hsum_eq := sum_mv_int G hcard hav.1
  rw [Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl fun v _ => hrhs_eq v] at hsum_eq
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hsum_eq
  have hlhs_simp : ∑ v : V, ((100 : ℤ) - 12 * (deg G v : ℤ)) =
      18 * 100 - 12 * ((∑ v : V, deg G v : ℕ) : ℤ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]; ring
  have hsum_le90 : (∑ v : V, deg G v) ≤ 90 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun v _ => (hdeg v).2
    simp [hcard] at h; exact h
  have hS90 : (∑ v : V, deg G v) = 90 := by omega
  have hreg5 : ∀ v : V, deg G v = 5 := by
    have hdiff0 : ∑ v : V, (5 - deg G v) = 0 := by
      have h1 : ∀ v : V, deg G v ≤ 5 := fun v => (hdeg v).2
      have h2 : ∑ v : V, (5 - deg G v) + ∑ v : V, deg G v = ∑ _v : V, 5 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (h1 v)
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hS90] at h2
      omega
    intro v
    have hv0 := (Finset.sum_eq_zero_iff.mp hdiff0) v (Finset.mem_univ v)
    have := (hdeg v).2; omega
  have hmv_ge40 : ∀ v : V, (40 : ℤ) ≤ (mv G v : ℤ) := by
    intro v; have := hmv_lb v; rw [hreg5 v] at this; norm_num at this; exact_mod_cast this
  have hmv40 : ∀ v : V, mv G v = 40 := by
    have hdiff0 : ∑ v : V, ((mv G v : ℤ) - 40) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
        nsmul_eq_mul]; omega
    intro v
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sub_nonneg.mpr (hmv_ge40 x))).mp
      hdiff0 v (Finset.mem_univ v)
    omega
  -- Pick v0 and decompose V into {v0}, A = nbrs G v0 (5), B = nonNbrs G v0 (12)
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff]; exact Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v0, _⟩
  let A : Finset V := nbrs G v0
  let B : Finset V := nonNbrs G v0
  have hB_card : B.card = 12 := by
    have h := card_nonNbrs_add_deg G v0; rw [hcard, hreg5 v0] at h; dsimp only [B]; omega
  let H : SimpleGraph {x : V // x ∈ B} := G.comap Subtype.val
  have hcH : Fintype.card {x : V // x ∈ B} = 12 := by rw [Fintype.card_coe, hB_card]
  have havH : Avoids3 H 5 := nonNbrs_avoids3 G hav v0
  rcases (avoids3_five_card12 H hcH havH).2 (hmv40 v0) with ⟨bSub, hb4, hbmv12⟩
  let bStar : V := bSub.1
  have hbStar_B : bStar ∈ B := bSub.2
  have hbStar_non : bStar ≠ v0 ∧ ¬ G.Adj v0 bStar := by
    simpa [B, nonNbrs] using hbStar_B
  -- Find aStar in A adjacent to bStar
  have hB_bStar_card : (B.filter (fun y => G.Adj bStar y)).card = 4 := by
    have := deg_comap_eq_card_filter G B bSub
    dsimp only [H, bStar] at hb4 this ⊢
    omega
  have hA_bStar_pos : 0 < (A.filter (fun y => G.Adj bStar y)).card := by
    by_contra hzero
    have hempty : A.filter (fun y => G.Adj bStar y) = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : nbrs G bStar ⊆ B.filter (fun y => G.Adj bStar y) := by
      intro y hy
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine Finset.mem_filter.mpr ⟨?_, hy⟩
      simp only [B, nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · rintro rfl; exact hbStar_non.2 ((G.adj_comm _ _).mp hy)
      · intro hv0y
        have hyA : y ∈ A.filter (fun z => G.Adj bStar z) := by
          simp [A, nbrs, hv0y, hy]
        rw [hempty] at hyA; exact Finset.notMem_empty y hyA
    have hle4 := Finset.card_le_card hsub
    change deg G bStar ≤ _ at hle4
    rw [hreg5 bStar, hB_bStar_card] at hle4; omega
  rcases Finset.card_pos.mp hA_bStar_pos with ⟨aStar, haStar_filt⟩
  have haStar_A : aStar ∈ A := (Finset.mem_filter.mp haStar_filt).1
  have haStar_b : G.Adj aStar bStar := (G.adj_comm _ _).mp (Finset.mem_filter.mp haStar_filt).2
  have hv0_aStar : G.Adj v0 aStar := by simpa [A, nbrs] using haStar_A
  -- Apply avoids3_four_card7 on 1-level KG = G.comap Subtype.val on K (card = 7)
  let M : Finset V := B.filter (fun x => G.Adj bStar x)
  let K : Finset V := B.filter (fun x => x ≠ bStar ∧ ¬ G.Adj bStar x)
  let KG : SimpleGraph {x : V // x ∈ K} := G.comap Subtype.val
  have hK_map : K = (nonNbrs H bSub).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [K, nonNbrs, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxB, hxb1, hxb2⟩
      refine ⟨⟨x, hxB⟩, ⟨?_, ?_⟩, rfl⟩
      · intro h; exact hxb1 (congrArg Subtype.val h)
      · exact hxb2
    · rintro ⟨⟨y, hyB⟩, ⟨hy1, hy2⟩, rfl⟩
      refine ⟨hyB, ?_, hy2⟩
      rintro rfl; exact hy1 (Subtype.ext rfl)
  have hK_card : K.card = 7 := by
    rw [hK_map, Finset.card_map]
    have h := card_nonNbrs_add_deg H bSub; rw [hcH, hb4] at h; omega
  have hcKG : Fintype.card {x : V // x ∈ K} = 7 := by rw [Fintype.card_coe, hK_card]
  have havKG : Avoids3 KG 4 := by
    refine ⟨fun a b c hab hbc hac => hav.1 a.1 b.1 c.1 hab hbc hac, ?_⟩
    intro S hS
    let SB : Finset {z : V // z ∈ B} := S.map
      ⟨fun (x : {z : V // z ∈ K}) => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩, fun a b h => Subtype.ext (congrArg (fun z : {z : V // z ∈ B} => z.1) h)⟩
    have hSB_sub : ∀ z ∈ SB, z ∈ nonNbrs H bSub := by
      intro z hz
      rcases Finset.mem_map.mp hz with ⟨x, _, rfl⟩
      rcases (Finset.mem_filter.mp x.2).2 with ⟨hx1, hx2⟩
      simp only [nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hx1 (congrArg Subtype.val h), hx2⟩
    let SK : Finset {z : {w : V // w ∈ B} // z ∈ nonNbrs H bSub} :=
      SB.attach.map ⟨fun z => ⟨z.1, hSB_sub z.1 z.2⟩, by intro a b h; injection h with h1; exact Subtype.ext h1⟩
    have hSK_ind : IsIndepSet (H.comap Subtype.val) SK := by
      intro a ha b hb
      rcases Finset.mem_map.mp ha with ⟨a1, _, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b1, _, rfl⟩
      rcases Finset.mem_map.mp a1.2 with ⟨a0, ha0, ha_eq⟩
      rcases Finset.mem_map.mp b1.2 with ⟨b0, hb0, hb_eq⟩
      change ¬ G.Adj a1.1.1 b1.1.1
      have ha_val : a1.1.1 = a0.1 := (congrArg Subtype.val ha_eq).symm
      have hb_val : b1.1.1 = b0.1 := (congrArg Subtype.val hb_eq).symm
      rw [ha_val, hb_val]
      exact hS a0 ha0 b0 hb0
    have hlt := (nonNbrs_avoids3 H havH bSub).2 SK hSK_ind
    simpa [SK, SB] using hlt
  have hKG_sum12 : (∑ u : {x : V // x ∈ K}, deg KG u) = 12 := by
    have h1 : ∀ u : {x : V // x ∈ K}, deg KG u = (K.filter (fun y => G.Adj u.1 y)).card :=
      fun u => deg_comap_eq_card_filter G K u
    have h2 : ∀ z : {p : {w : V // w ∈ B} // p ∈ nonNbrs H bSub},
        deg (H.comap Subtype.val) z = (K.filter (fun y => G.Adj z.1.1 y)).card := by
      intro z
      rw [deg_comap_eq_card_filter]
      have hmap_f : (K.filter (fun y => G.Adj z.1.1 y)) =
          ((nonNbrs H bSub).filter (fun q => H.Adj z.1 q)).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨hyK, hzy⟩
          rw [hK_map] at hyK
          rcases Finset.mem_map.mp hyK with ⟨q, hq, rfl⟩
          exact ⟨q, ⟨hq, hzy⟩, rfl⟩
        · rintro ⟨q, ⟨hq, hzy⟩, rfl⟩
          refine ⟨?_, hzy⟩
          rw [hK_map]
          exact Finset.mem_map.mpr ⟨q, hq, rfl⟩
      rw [hmap_f, Finset.card_map]
    have hsum1 : (∑ u : {x : V // x ∈ K}, deg KG u) = ∑ x ∈ K, (K.filter (fun y => G.Adj x y)).card := by
      simp_rw [h1]
      exact Finset.sum_coe_sort K (fun x => (K.filter (fun y => G.Adj x y)).card)
    have hsum2 : mv H bSub = ∑ x ∈ K, (K.filter (fun y => G.Adj x y)).card := by
      dsimp only [mv]
      simp_rw [h2]
      have hcs := Finset.sum_coe_sort (nonNbrs H bSub) (fun q => (K.filter (fun y => G.Adj q.1 y)).card)
      rw [hcs, hK_map, Finset.sum_map]
      rfl
    rw [hsum1, ← hsum2, hbmv12]
  rcases (avoids3_four_card7 KG hcKG havKG).2 hKG_sum12 with ⟨wSub, uSub, hwu_sub, hw_non5, hu_no_C_sub⟩
  let w : V := wSub.1
  let u : V := uSub.1
  have hw_K : w ∈ K := wSub.2
  have hu_K : u ∈ K := uSub.2
  have hwu : G.Adj w u := hwu_sub
  have hw_u_ne : w ≠ u := G.ne_of_adj hwu
  let C : Finset V := K.filter (fun x => x ≠ w ∧ ¬ G.Adj w x)
  have hC_map : C = (nonNbrs KG wSub).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext x
    simp only [C, nonNbrs, Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxK, hxw1, hxw2⟩
      exact ⟨⟨x, hxK⟩, ⟨fun h => hxw1 (congrArg Subtype.val h), hxw2⟩, rfl⟩
    · rintro ⟨⟨y, hyK⟩, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨hyK, fun h => hy1 (Subtype.ext h), hy2⟩
  have hC_card : C.card = 5 := by rw [hC_map, Finset.card_map, hw_non5]
  have hu_no_C : ∀ c ∈ C, ¬ G.Adj u c := by
    intro c hc
    rw [hC_map] at hc
    rcases Finset.mem_map.mp hc with ⟨cSub, hcSub, rfl⟩
    exact hu_no_C_sub cSub hcSub
  have hw_no_C : ∀ c ∈ C, ¬ G.Adj w c := fun c hc => (Finset.mem_filter.mp hc).2.2
  have hw_not_C : w ∉ C := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hu_not_C : u ∉ C := fun h => (Finset.mem_filter.mp h).2.2 hwu
  have hK_decomp : K = insert w (insert u C) := by
    ext x
    simp only [C, Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hxK
      by_cases hxw : x = w
      · exact Or.inl hxw
      · by_cases hxu : x = u
        · exact Or.inr (Or.inl hxu)
        · refine Or.inr (Or.inr ⟨hxK, hxw, ?_⟩)
          intro hadj_wx
          let xSub : {z : V // z ∈ K} := ⟨x, hxK⟩
          have hw_deg1 : deg KG wSub = 1 := by
            have h := card_nonNbrs_add_deg KG wSub; rw [hcKG, hw_non5] at h; omega
          have hu_in : uSub ∈ nbrs KG wSub := by
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hwu
          have hx_in : xSub ∈ nbrs KG wSub := by
            simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]; exact hadj_wx
          have hne_sub : xSub ≠ uSub := fun h => hxu (congrArg Subtype.val h)
          have hpair : ({xSub, uSub} : Finset _) ⊆ nbrs KG wSub := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hle1 := Finset.card_le_card hpair
          rw [Finset.card_pair hne_sub] at hle1
          change 2 ≤ deg KG wSub at hle1; omega
    · rintro (rfl | rfl | ⟨hxK, _⟩)
      · exact hw_K
      · exact hu_K
      · exact hxK
  -- Mw and Mu inside M (M.card = 4)
  have hM_card : M.card = 4 := hB_bStar_card
  have hM_ind : IsIndepSet G M := by
    intro x hx y hy
    exact nbrs_isIndepSet G hav.1 bStar x
      (by simp [nbrs, (Finset.mem_filter.mp hx).2])
      y (by simp [nbrs, (Finset.mem_filter.mp hy).2])
  let Mw : Finset V := M.filter (fun m => G.Adj w m)
  let Mu : Finset V := M.filter (fun m => G.Adj u m)
  have hMw_ge2 : 2 ≤ Mw.card := by
    have hwB : w ∈ B := (Finset.mem_filter.mp hw_K).1
    have hdeg_w3 : 3 ≤ deg H ⟨w, hwB⟩ :=
      (deg_bounds_of_avoids3 H hcH havH noAvoid3_nine_four ⟨w, hwB⟩).1
    rw [deg_comap_eq_card_filter] at hdeg_w3
    have hsub : B.filter (fun y => G.Adj w y) ⊆ insert u Mw := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, hwy⟩
      simp only [Finset.mem_insert, Mw, M, Finset.mem_filter]
      by_cases hyb : y = bStar
      · subst hyb; exact False.elim ((Finset.mem_filter.mp hw_K).2.2 ((G.adj_comm _ _).mp hwy))
      · by_cases hadjb : G.Adj bStar y
        · exact Or.inr ⟨⟨hyB, hadjb⟩, hwy⟩
        · have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyB, hyb, hadjb⟩
          rw [hK_decomp] at hyK
          simp only [Finset.mem_insert] at hyK
          rcases hyK with rfl | rfl | hyC
          · exact False.elim (G.loopless.irrefl _ hwy)
          · exact Or.inl rfl
          · exact False.elim (hw_no_C y hyC hwy)
    have hle := Finset.card_le_card hsub
    have hle' := le_trans hle (Finset.card_insert_le u Mw)
    dsimp at hdeg_w3
    omega
  have hMu_ge2 : 2 ≤ Mu.card := by
    have huB : u ∈ B := (Finset.mem_filter.mp hu_K).1
    have hdeg_u3 : 3 ≤ deg H ⟨u, huB⟩ :=
      (deg_bounds_of_avoids3 H hcH havH noAvoid3_nine_four ⟨u, huB⟩).1
    rw [deg_comap_eq_card_filter] at hdeg_u3
    have hsub : B.filter (fun y => G.Adj u y) ⊆ insert w Mu := by
      intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyB, huy⟩
      simp only [Finset.mem_insert, Mu, M, Finset.mem_filter]
      by_cases hyb : y = bStar
      · subst hyb; exact False.elim ((Finset.mem_filter.mp hu_K).2.2 ((G.adj_comm _ _).mp huy))
      · by_cases hadjb : G.Adj bStar y
        · exact Or.inr ⟨⟨hyB, hadjb⟩, huy⟩
        · have hyK : y ∈ K := Finset.mem_filter.mpr ⟨hyB, hyb, hadjb⟩
          rw [hK_decomp] at hyK
          simp only [Finset.mem_insert] at hyK
          rcases hyK with rfl | rfl | hyC
          · exact Or.inl rfl
          · exact False.elim (G.loopless.irrefl _ huy)
          · exact False.elim (hu_no_C y hyC huy)
    have hle := Finset.card_le_card hsub
    have hle' := le_trans hle (Finset.card_insert_le w Mu)
    dsimp at hdeg_u3
    omega
  have hdisj_Mwu : Disjoint Mw Mu := by
    rw [Finset.disjoint_left]
    intro m hmw hmu
    exact hav.1 w u m hwu (Finset.mem_filter.mp hmu).2 (Finset.mem_filter.mp hmw).2
  have hMwu_sub : Mw ∪ Mu ⊆ M := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hMwu_le : Mw.card + Mu.card ≤ 4 := by
    have := Finset.card_le_card hMwu_sub
    rw [Finset.card_union_of_disjoint hdisj_Mwu, hM_card] at this; exact this
  have hMw_card : Mw.card = 2 := by omega
  have hMu_card : Mu.card = 2 := by omega
  -- Now analyze I3 = K.filter (G.Adj aStar .)
  let I3 : Finset V := K.filter (fun x => G.Adj aStar x)
  have hI3_eq : nbrs G aStar = insert v0 (insert bStar I3) := by
    ext x
    simp only [nbrs, Finset.mem_insert, I3, K, B, nonNbrs, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hax
      by_cases hxv0 : x = v0
      · exact Or.inl hxv0
      · by_cases hv0x : G.Adj v0 x
        · exact False.elim (hav.1 v0 aStar x hv0_aStar hax hv0x)
        · by_cases hxb : x = bStar
          · exact Or.inr (Or.inl hxb)
          · by_cases hbx : G.Adj bStar x
            · exact False.elim (hav.1 aStar bStar x haStar_b hbx hax)
            · exact Or.inr (Or.inr ⟨⟨⟨hxv0, hv0x⟩, hxb, hbx⟩, hax⟩)
    · rintro (rfl | rfl | ⟨_, hax⟩)
      · exact (G.adj_comm _ _).mp hv0_aStar
      · exact haStar_b
      · exact hax
  have hv0_not_I3 : v0 ∉ insert bStar I3 := by
    simp only [Finset.mem_insert, I3, K, B, nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (h | ⟨⟨⟨h, _⟩, _⟩, _⟩)
    · exact hbStar_non.1 h.symm
    · exact h rfl
  have hbStar_not_I3 : bStar ∉ I3 := by
    simp only [I3, K, Finset.mem_filter]; intro h; exact h.1.2.1 rfl
  have hI3_card : I3.card = 3 := by
    have h5 : (nbrs G aStar).card = 5 := hreg5 aStar
    rw [hI3_eq, Finset.card_insert_of_notMem hv0_not_I3,
      Finset.card_insert_of_notMem hbStar_not_I3] at h5; omega
  have hI3_ind : IsIndepSet G I3 := by
    intro x hx y hy
    exact nbrs_isIndepSet G hav.1 aStar x
      (by simp [nbrs, (Finset.mem_filter.mp hx).2])
      y (by simp [nbrs, (Finset.mem_filter.mp hy).2])
  -- Split I3 into Iwu = I3 cap {w, u} and I2 = I3 cap C
  let Iwu : Finset V := I3 ∩ {w, u}
  let I2 : Finset V := I3 ∩ C
  have hI3_union : Iwu ∪ I2 = I3 := by
    ext x; simp only [Iwu, I2, Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hxK : x ∈ K := (Finset.mem_filter.mp hx).1
      rw [hK_decomp] at hxK; simp only [Finset.mem_insert] at hxK
      rcases hxK with rfl | rfl | hxC
      · exact Or.inl ⟨hx, Or.inl rfl⟩
      · exact Or.inl ⟨hx, Or.inr rfl⟩
      · exact Or.inr ⟨hx, hxC⟩
  have hdisj_I : Disjoint Iwu I2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxu_or : x = w ∨ x = u := by simpa using (Finset.mem_inter.mp hx1).2
    rcases hxu_or with rfl | rfl
    · exact hw_not_C (Finset.mem_inter.mp hx2).2
    · exact hu_not_C (Finset.mem_inter.mp hx2).2
  have hIwu_le1 : Iwu.card ≤ 1 := by
    by_contra hgt1
    have hsub : Iwu ⊆ ({w, u} : Finset V) := Finset.inter_subset_right
    have hcard_wu : ({w, u} : Finset V).card = 2 := Finset.card_pair hw_u_ne
    have heq : Iwu = {w, u} := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hw_in : w ∈ I3 := (Finset.mem_inter.mp (by rw [heq]; simp : w ∈ Iwu)).1
    have hu_in : u ∈ I3 := (Finset.mem_inter.mp (by rw [heq]; simp : u ∈ Iwu)).1
    exact hI3_ind w hw_in u hu_in hwu
  have hI2_le2 : I2.card ≤ 2 := by
    have havC : Avoids3 (G.comap (Subtype.val : {x : V // x ∈ C} → V)) 3 := by
      have hav_sub := nonNbrs_avoids3 KG havKG wSub
      refine ⟨fun a b c hab hbc hac => hav.1 a.1 b.1 c.1 hab hbc hac, ?_⟩
      intro S hS
      have hmem_pre : ∀ z : {x : V // x ∈ C},
          ∃ y : {p : {x : V // x ∈ K} // p ∈ nonNbrs KG wSub}, y.1.1 = z.1 := by
        intro ⟨z, hzC⟩
        rw [hC_map] at hzC
        rcases Finset.mem_map.mp hzC with ⟨y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
      choose pre hpre using hmem_pre
      have hpre_inj : Function.Injective pre := by
        intro a b hab
        apply Subtype.ext
        rw [← hpre a, ← hpre b, hab]
      let S0 := S.map ⟨pre, hpre_inj⟩
      have hS0_ind : IsIndepSet (KG.comap Subtype.val) S0 := by
        intro x hx y hy
        rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
        change ¬ G.Adj (pre a).1.1 (pre b).1.1
        rw [hpre a, hpre b]
        exact hS a ha b hb
      simpa [S0] using hav_sub.2 S0 hS0_ind
    let I2_sub : Finset {x : V // x ∈ C} := Finset.univ.filter (fun x => x.1 ∈ I2)
    have hI2_sub_card : I2_sub.card = I2.card := by
      have hmap : I2_sub.map ⟨Subtype.val, Subtype.val_injective⟩ = I2 := by
        ext x; simp only [I2_sub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.mem_inter.mp h).2, h⟩⟩
      rw [← hmap, Finset.card_map]
    have hI2_sub_ind : IsIndepSet (G.comap (Subtype.val : {x : V // x ∈ C} → V)) I2_sub := by
      intro a ha b hb
      simp only [I2_sub, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hI3_ind a.1 (Finset.mem_inter.mp ha).1 b.1 (Finset.mem_inter.mp hb).1
    have hlt := havC.2 I2_sub hI2_sub_ind
    omega
  have hsum_I : Iwu.card + I2.card = 3 := by
    have := Finset.card_union_of_disjoint hdisj_I
    rw [hI3_union, hI3_card] at this; omega
  have hIwu_card1 : Iwu.card = 1 := by omega
  have hI2_card2 : I2.card = 2 := by omega
  rcases Finset.card_eq_one.mp hIwu_card1 with ⟨z, hz_eq⟩
  have hz_mem : z ∈ Iwu := by rw [hz_eq]; simp
  have hz_I3 : z ∈ I3 := (Finset.mem_inter.mp hz_mem).1
  have hz_wu : z = w ∨ z = u := by simpa using (Finset.mem_inter.mp hz_mem).2
  -- Unify (z, z') symmetrically
  have hex_zz' : ∃ z' : V,
      z' ∈ K ∧ G.Adj z z' ∧ z ∉ C ∧ z' ∉ C ∧ (∀ c ∈ C, ¬ G.Adj z' c) ∧
      (M.filter (fun m => G.Adj z m)).card = 2 := by
    rcases hz_wu with rfl | rfl
    · exact ⟨u, hu_K, hwu, hw_not_C, hu_not_C, hu_no_C, hMw_card⟩
    · exact ⟨w, hw_K, (G.adj_comm _ _).mp hwu, hu_not_C, hw_not_C, hw_no_C, hMu_card⟩
  rcases hex_zz' with ⟨z', hz'_K, hzz', hz_not_C, hz'_not_C, hz'_no_C, hMz_card⟩
  let Mz : Finset V := M.filter (fun m => G.Adj z m)
  -- Claim: no edge between Mz and I2
  have hno_Mz_I2 : ∀ m ∈ Mz, ∀ c ∈ I2, ¬ G.Adj m c := by
    intro m hm c hc hmc
    have hmM : m ∈ M := (Finset.mem_filter.mp hm).1
    have hzm : G.Adj z m := (Finset.mem_filter.mp hm).2
    have hbm : G.Adj bStar m := (Finset.mem_filter.mp hmM).2
    have hmB : m ∈ B := (Finset.mem_filter.mp hmM).1
    have hcI3 : c ∈ I3 := (Finset.mem_inter.mp hc).1
    have hcC : c ∈ C := (Finset.mem_inter.mp hc).2
    have hac : G.Adj aStar c := (Finset.mem_filter.mp hcI3).2
    have haz : G.Adj aStar z := (Finset.mem_filter.mp hz_I3).2
    have hm_non_a : m ∈ nonNbrs G aStar := by
      simp only [nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro hma
        rw [hma] at hmB
        simp only [B, nonNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hmB
        exact hmB.2 hv0_aStar
      · intro ham
        exact hav.1 aStar bStar m haStar_b hbm ham
    let Ha : SimpleGraph {x : V // x ∈ nonNbrs G aStar} := G.comap Subtype.val
    have hcHa : Fintype.card {x : V // x ∈ nonNbrs G aStar} = 12 := by
      rw [Fintype.card_coe]; have h := card_nonNbrs_add_deg G aStar; rw [hcard, hreg5 aStar] at h; omega
    have havHa : Avoids3 Ha 5 := nonNbrs_avoids3 G hav aStar
    have hdeg_m3 : 3 ≤ deg Ha ⟨m, hm_non_a⟩ :=
      (deg_bounds_of_avoids3 Ha hcHa havHa noAvoid3_nine_four ⟨m, hm_non_a⟩).1
    rw [deg_comap_eq_card_filter] at hdeg_m3
    dsimp at hdeg_m3
    let Na_m : Finset V := (nonNbrs G aStar).filter (fun y => G.Adj m y)
    have hbz : bStar ≠ z := by
      rintro rfl; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hz_I3).1).2.1 rfl
    have hbc : bStar ≠ c := by
      rintro rfl; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hcI3).1).2.1 rfl
    have hzc : z ≠ c := fun h => hz_not_C (h ▸ hcC)
    have hcard3 : ({bStar, z, c} : Finset V).card = 3 := by
      have h1 : bStar ∉ ({z, c} : Finset V) := by simp [hbz, hbc]
      have h2 : z ∉ ({c} : Finset V) := by simp [hzc]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hdisj_3 : Disjoint Na_m ({bStar, z, c} : Finset V) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have hy_non : ¬ G.Adj aStar y := (Finset.mem_filter.mp (Finset.mem_filter.mp hy1).1).2.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy2
      rcases hy2 with rfl | rfl | rfl
      · exact hy_non haStar_b
      · exact hy_non haz
      · exact hy_non hac
    have hsub_m : Na_m ∪ ({bStar, z, c} : Finset V) ⊆ nbrs G m := by
      intro y hy
      simp only [Finset.mem_union, Na_m, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hy
      simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hy with ⟨_, hmy⟩ | rfl | rfl | rfl
      · exact hmy
      · exact (G.adj_comm _ _).mp hbm
      · exact (G.adj_comm _ _).mp hzm
      · exact hmc
    have hle5 := Finset.card_le_card hsub_m
    rw [Finset.card_union_of_disjoint hdisj_3, hcard3] at hle5
    change Na_m.card + 3 ≤ deg G m at hle5
    rw [hreg5 m] at hle5
    dsimp only [Na_m] at hle5
    omega
  -- Construct 6-element independent set S6 = insert v0 (Mz union insert z' I2)
  let S5 : Finset V := Mz ∪ insert z' I2
  have hz'_not_I2 : z' ∉ I2 := fun h => hz'_not_C (Finset.mem_inter.mp h).2
  have hdisj_Mz_K : Disjoint Mz (insert z' I2) := by
    rw [Finset.disjoint_left]
    intro m hm hx
    have hbm : G.Adj bStar m := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
    have hxK : m ∈ K := by
      rcases Finset.mem_insert.mp hx with rfl | hc
      · exact hz'_K
      · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).1
    exact (Finset.mem_filter.mp hxK).2.2 hbm
  have hS5_card : S5.card = 5 := by
    dsimp only [S5]
    rw [Finset.card_union_of_disjoint hdisj_Mz_K, Finset.card_insert_of_notMem hz'_not_I2,
      hMz_card, hI2_card2]
  have hS5_sub_B : S5 ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hm | hx'
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
    · rcases Finset.mem_insert.mp hx' with rfl | hc
      · exact (Finset.mem_filter.mp hz'_K).1
      · exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hc).2).1).1
  have hv0_not_S5 : v0 ∉ S5 := by
    intro hv
    have hvB := hS5_sub_B hv
    simp [B, nonNbrs] at hvB
  let S6 : Finset V := insert v0 S5
  have hS6_card : S6.card = 6 := by
    dsimp only [S6]; rw [Finset.card_insert_of_notMem hv0_not_S5, hS5_card]
  have hS5_ind : IsIndepSet G S5 := by
    intro x hx y hy
    simp only [S5, Finset.mem_union, Finset.mem_insert] at hx hy
    rcases hx with hxM | (hxz | hxI2)
    · rcases hy with hyM | (hyz | hyI2)
      · exact hM_ind x (Finset.mem_filter.mp hxM).1 y (Finset.mem_filter.mp hyM).1
      · rw [hyz]; exact fun hxz' => hav.1 z z' x hzz' ((G.adj_comm _ _).mp hxz') (Finset.mem_filter.mp hxM).2
      · exact hno_Mz_I2 x hxM y hyI2
    · rw [hxz]
      rcases hy with hyM | (hyz | hyI2)
      · exact fun hz'y => hav.1 z z' y hzz' hz'y (Finset.mem_filter.mp hyM).2
      · rw [hyz]; exact G.loopless.irrefl _
      · exact hz'_no_C y (Finset.mem_inter.mp hyI2).2
    · rcases hy with hyM | (hyz | hyI2)
      · exact fun hxy => hno_Mz_I2 y hyM x hxI2 ((G.adj_comm _ _).mp hxy)
      · rw [hyz]; exact fun hxz' => hz'_no_C x (Finset.mem_inter.mp hxI2).2 ((G.adj_comm _ _).mp hxz')
      · exact hI3_ind x (Finset.mem_inter.mp hxI2).1 y (Finset.mem_inter.mp hyI2).1
  have hS6_ind : IsIndepSet G S6 := by
    intro x hx y hy
    simp only [S6, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx5
    · rcases hy with rfl | hy5
      · exact G.loopless.irrefl _
      · exact (Finset.mem_filter.mp (hS5_sub_B hy5)).2.2
    · rcases hy with rfl | hy5
      · exact fun h => (Finset.mem_filter.mp (hS5_sub_B hx5)).2.2 ((G.adj_comm _ _).mp h)
      · exact hS5_ind x hx5 y hy5
  have hlt6 := hav.2 S6 hS6_ind
  omega


/-! ### Verified Primitive-Recursive Bitmask Lower-Bound Engine (Pure Kernel `decide`) -/

private def rawBit (masks : Array ℕ) (i j : ℕ) : Bool :=
  Nat.testBit (masks.getD i 0) j

private def maskGraph (n : ℕ) (masks : Array ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ (rawBit masks u.1 v.1 || rawBit masks v.1 u.1) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Bool.or_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def checkSymLoopless (n : ℕ) (masks : Array ℕ) : Bool :=
  (List.range n).all fun i =>
    !rawBit masks i i &&
    (List.range n).all fun j => rawBit masks i j == rawBit masks j i

private lemma maskGraph_adj_iff {n : ℕ} {masks : Array ℕ}
    (hsym : checkSymLoopless n masks = true) (u v : Fin n) :
    (maskGraph n masks).Adj u v ↔ rawBit masks u.1 v.1 = true := by
  have hi := (List.all_eq_true.mp hsym) u.1 (List.mem_range.mpr u.2)
  rcases Bool.and_eq_true_iff.mp hi with ⟨hloop, hallj⟩
  have hj := (List.all_eq_true.mp hallj) v.1 (List.mem_range.mpr v.2)
  have heq : rawBit masks u.1 v.1 = rawBit masks v.1 u.1 := beq_iff_eq.mp hj
  have hdiag : rawBit masks u.1 u.1 = false := by cases hx : rawBit masks u.1 u.1 <;> simp_all
  dsimp only [maskGraph]
  constructor
  · rintro ⟨_, hor⟩
    rw [← heq, Bool.or_self] at hor
    exact hor
  · intro hbit
    refine ⟨?_, ?_⟩
    · intro huv; subst huv; rw [hdiag] at hbit; cases hbit
    · rw [← heq, Bool.or_self]; exact hbit

private def checkTriFree (n : ℕ) (masks : Array ℕ) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      !(rawBit masks i j) || (((masks.getD i 0) &&& (masks.getD j 0)) == 0)

private lemma cliqueFree_three_of_check {n : ℕ} {masks : Array ℕ}
    (hsym : checkSymLoopless n masks = true)
    (htf : checkTriFree n masks = true) :
    (maskGraph n masks).CliqueFree 3 := by
  intro s hs
  rcases Finset.card_eq_three.mp hs.2 with ⟨a, b, c, hab_ne, hac_ne, hbc_ne, rfl⟩
  have hab : rawBit masks a.1 b.1 = true :=
    (maskGraph_adj_iff hsym a b).mp (hs.1 (by simp) (by simp) hab_ne)
  have hac : rawBit masks a.1 c.1 = true :=
    (maskGraph_adj_iff hsym a c).mp (hs.1 (by simp) (by simp) hac_ne)
  have hbc : rawBit masks b.1 c.1 = true :=
    (maskGraph_adj_iff hsym b c).mp (hs.1 (by simp) (by simp) hbc_ne)
  have hi := (List.all_eq_true.mp htf) a.1 (List.mem_range.mpr a.2)
  have hj := (List.all_eq_true.mp hi) b.1 (List.mem_range.mpr b.2)
  rw [hab] at hj
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hj
  have hbit : Nat.testBit ((masks.getD a.1 0) &&& (masks.getD b.1 0)) c.1 = false := by
    rw [hj, Nat.zero_testBit]
  rw [Nat.testBit_and] at hbit
  change (rawBit masks a.1 c.1 && rawBit masks b.1 c.1) = false at hbit
  rw [hac, hbc] at hbit
  cases hbit

private def noIndep (masks : Array ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | 0, _, _ + 1 => true
  | r + 1, cand, k + 1 =>
    if Nat.testBit cand r then
      noIndep masks r (cand ^^^ (cand &&& masks.getD r 0)) k &&
      noIndep masks r cand (k + 1)
    else
      noIndep masks r cand (k + 1)

private lemma noIndep_sound {n : ℕ} {masks : Array ℕ}
    (hsym : checkSymLoopless n masks = true) :
    ∀ (r cand k : ℕ) (S : Finset (Fin n)),
      noIndep masks r cand k = true →
      S.card = k →
      (∀ u ∈ S, u.1 < r) →
      (∀ u ∈ S, Nat.testBit cand u.1 = true) →
      IsIndepSet (maskGraph n masks) S → False
  | _, _, 0, _, hno, _, _, _, _ => by simp [noIndep] at hno
  | 0, _, k + 1, S, _, hcard, hlt, _, _ => by
    have hempty : S = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; exact Nat.not_lt_zero u.1 (hlt u hu)
    rw [hempty, Finset.card_empty] at hcard; omega
  | r + 1, cand, k + 1, S, hno, hcard, hlt, hcand, hind => by
    by_cases hex : ∃ w ∈ S, w.1 = r
    · rcases hex with ⟨w, hwS, hwr⟩
      have hbit_r : Nat.testBit cand r = true := by rw [← hwr]; exact hcand w hwS
      simp only [noIndep, hbit_r, ↓reduceIte, Bool.and_eq_true_iff] at hno
      let S' : Finset (Fin n) := S.erase w
      have hcard' : S'.card = k := by
        dsimp only [S']; have := Finset.card_erase_of_mem hwS; omega
      have hlt' : ∀ u ∈ S', u.1 < r := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨huw, huS⟩
        have h1 := hlt u huS
        have hne : u.1 ≠ r := fun h => huw (Fin.ext (by omega))
        omega
      have hcand' : ∀ u ∈ S', Nat.testBit (cand ^^^ (cand &&& masks.getD r 0)) u.1 = true := by
        intro u hu
        rcases Finset.mem_erase.mp hu with ⟨_, huS⟩
        have hc1 := hcand u huS
        have hnot_adj : ¬ (maskGraph n masks).Adj w u := hind w hwS u huS
        have hraw_false : rawBit masks r u.1 = false := by
          rw [← hwr]
          rcases Bool.eq_false_or_eq_true (rawBit masks w.1 u.1) with htrue | hfalse
          · exact False.elim (hnot_adj ((maskGraph_adj_iff hsym w u).mpr htrue))
          · exact hfalse
        rw [Nat.testBit_xor, Nat.testBit_and]
        change (Nat.testBit cand u.1 ^^ (Nat.testBit cand u.1 && rawBit masks r u.1)) = true
        rw [hc1, hraw_false]; rfl
      have hind' : IsIndepSet (maskGraph n masks) S' := fun a ha b hb =>
        hind a (Finset.erase_subset w S ha) b (Finset.erase_subset w S hb)
      exact noIndep_sound hsym r (cand ^^^ (cand &&& masks.getD r 0)) k S'
        hno.1 hcard' hlt' hcand' hind'
    · push Not at hex
      have hno_skip : noIndep masks r cand (k + 1) = true := by
        simp only [noIndep] at hno
        split_ifs at hno with hbit_r
        · exact (Bool.and_eq_true_iff.mp hno).2
        · exact hno
      have hlt' : ∀ u ∈ S, u.1 < r := by
        intro u hu; have h1 := hlt u hu; have h2 := hex u hu; omega
      exact noIndep_sound hsym r cand (k + 1) S hno_skip hcard hlt' hcand hind

private def allOnes : ℕ → ℕ
  | 0 => 0
  | r + 1 => allOnes r ||| (1 <<< r)

private lemma testBit_allOnes : ∀ (r i : ℕ), i < r → Nat.testBit (allOnes r) i = true
  | 0, _, hi => False.elim (Nat.not_lt_zero _ hi)
  | r + 1, i, hi => by
    dsimp only [allOnes]
    rw [Nat.testBit_or]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [testBit_allOnes r i hlt, Bool.true_or]
    · have h1 : Nat.testBit (1 <<< i) i = true := by
        simp [Nat.testBit_shiftLeft]
      rw [h1, Bool.or_true]

private def checkRamseyWitness (n l : ℕ) (masks : Array ℕ) : Bool :=
  checkSymLoopless n masks && checkTriFree n masks && noIndep masks n (allOnes n) l

private lemma exists_witness_of_check {n l : ℕ} {masks : Array ℕ}
    (hok : checkRamseyWitness n l masks = true) :
    ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree l := by
  rcases Bool.and_eq_true_iff.mp hok with ⟨h12, hno⟩
  rcases Bool.and_eq_true_iff.mp h12 with ⟨hsym, htf⟩
  refine ⟨maskGraph n masks, cliqueFree_three_of_check hsym htf, ?_⟩
  intro S hS
  have hind : IsIndepSet (maskGraph n masks) S := by
    intro u hu v hv hadj
    by_cases huv : u = v
    · subst huv; exact (maskGraph n masks).loopless.irrefl _ hadj
    · exact (hS.1 (Finset.mem_coe.mpr hu) (Finset.mem_coe.mpr hv) huv).2 hadj
  exact noIndep_sound hsym n (allOnes n) l S hno hS.2
    (fun u _ => u.2) (fun u _ => testBit_allOnes n u.1 u.2) hind

/-! ### Exact Ramsey Number Theorems R(3, 0)..R(3, 6) and 23 <= R(3, 7) -/

theorem ramsey_number_three_zero : R(3, 0) = 0 := by
  refine ramsey_eq_of_bounds (isGraphRamsey_of_noAvoid3 noAvoid3_zero) ?_
  intro m hm; omega

theorem ramsey_number_three_one : R(3, 1) = 1 := by
  refine ramsey_eq_succ_of_witness (isGraphRamsey_of_noAvoid3 noAvoid3_one) ?_
  refine ⟨⊥, ?_, ?_⟩
  · intro s hs; have := Finset.card_le_univ s; rw [Fintype.card_fin, hs.2] at this; omega
  · intro s hs; have := Finset.card_le_univ s; rw [Fintype.card_fin, hs.2] at this; omega

theorem ramsey_number_three_two : R(3, 2) = 3 := by
  refine ramsey_eq_succ_of_witness (isGraphRamsey_of_noAvoid3 noAvoid3_three_two) ?_
  refine exists_witness_of_check (masks := #[2, 1]) (by decide)

theorem ramsey_number_three_three : R(3, 3) = 6 := by
  refine ramsey_eq_succ_of_witness (isGraphRamsey_of_noAvoid3 noAvoid3_six_three) ?_
  exact exists_witness_of_check (masks := #[18, 5, 10, 20, 9]) (by decide)

theorem ramsey_number_three_four : R(3, 4) = 9 := by
  refine ramsey_eq_succ_of_witness (isGraphRamsey_of_noAvoid3 noAvoid3_nine_four) ?_
  exact exists_witness_of_check (masks := #[146, 37, 74, 148, 41, 82, 164, 73]) (by decide)

theorem ramsey_number_three_five : R(3, 5) = 14 := by
  refine ramsey_eq_succ_of_witness (isGraphRamsey_of_noAvoid3 noAvoid3_fourteen_five) ?_
  exact exists_witness_of_check (masks := #[4386, 581, 1162, 2324, 4648, 1105, 2210, 4420, 649, 1298, 2596, 5192, 2193]) (by decide)

theorem ramsey_number_three_six_upper_bound : IsGraphRamsey 18 3 6 :=
  isGraphRamsey_of_noAvoid3 noAvoid3_eighteen_six

theorem ramsey_number_three_six_lower_bound_witness :
    ∃ G : SimpleGraph (Fin 17), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 6 :=
  exists_witness_of_check (masks := #[12578, 33349, 17546, 67860, 12840, 33873, 2210, 69956, 17033, 1298, 68132, 5192, 34961, 81937, 41220, 86050, 42120]) (by decide)

theorem ramsey_number_three_six : R(3, 6) = 18 :=
  ramsey_eq_succ_of_witness ramsey_number_three_six_upper_bound
    ramsey_number_three_six_lower_bound_witness

theorem ramsey_number_three_seven_lower_bound_witness :
    ∃ G : SimpleGraph (Fin 22), G.CliqueFree 3 ∧ (Gᶜ).CliqueFree 7 :=
  exists_witness_of_check (masks := #[36106, 70165, 140330, 278613, 557226, 1114452, 2228904, 265552, 529057, 1058114, 2114181, 1597569, 3195138, 2198020, 203784, 405521, 811042, 1622084, 3244168, 2296080, 399904, 799808]) (by decide)


theorem ramsey_number_three_seven_lower_bound : 23 ≤ R(3, 7) := by
  refine ramsey_ge_succ_of_witness ?_ ramsey_number_three_seven_lower_bound_witness
  rcases Erdos165.ramseySet_three_nonempty 7 with ⟨N, hN⟩
  refine ⟨N, fun G ⟨hG, hGc⟩ => ?_⟩
  rcases hN G with hc3 | hc7
  · exact ((not_cliqueFree_iff_completeGraph_isContained G 3).mpr hc3) hG
  · exact ((not_cliqueFree_iff_completeGraph_isContained (Gᶜ) 7).mpr hc7) hGc

end RamseyNumbers

#print axioms Erdos165.shearerF_pos
#print axioms Erdos165.shearer_explicit_upper_all_k
#print axioms Erdos165.ramseySet_three_nonempty
#print axioms Erdos165.le_classicalRamsey_three
#print axioms Erdos165.erdos_165.variants.upper
#print axioms RamseyNumbers.IsGraphRamsey.succ
#print axioms RamseyNumbers.IsGraphRamsey.mono
#print axioms RamseyNumbers.IsGraphRamsey.symm
#print axioms RamseyNumbers.classicalRamsey_eq_sInf
#print axioms RamseyNumbers.ramsey_number_three_zero
#print axioms RamseyNumbers.ramsey_number_three_one
#print axioms RamseyNumbers.ramsey_number_three_two
#print axioms RamseyNumbers.ramsey_number_three_three
#print axioms RamseyNumbers.ramsey_number_three_four
#print axioms RamseyNumbers.ramsey_number_three_five
#print axioms RamseyNumbers.ramsey_number_three_six_upper_bound
#print axioms RamseyNumbers.ramsey_number_three_six_lower_bound_witness
#print axioms RamseyNumbers.ramsey_number_three_six
#print axioms RamseyNumbers.ramsey_number_three_seven_lower_bound_witness
#print axioms RamseyNumbers.ramsey_number_three_seven_lower_bound
