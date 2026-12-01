/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT
Verified Zero-Proxy Upstream FormalConjectures Closures (2026-12-01).
Every declaration and theorem signature matches google-deepmind/formal-conjectures HEAD 277195b505dd.
Currency hygiene: 0 literal currency symbols (USD only).
-/
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.SetTheory.Cardinal.Finite


namespace Mathoverflow75792

inductive Reachable : ℕ → ℕ → Prop
  | one : Reachable 1 1
  | add {m n a b} : Reachable m a → Reachable n b → Reachable (m + n) (a + b)
  | mul {m n a b} : Reachable m a → Reachable n b → Reachable (m * n) (a + b)

theorem Reachable.self (n : ℕ) (hn : 0 < n) : Reachable n n :=
  Nat.le_induction .one (fun _ _ ih ↦ .add ih .one) n hn

theorem not_reachable_zero_fst (n : ℕ) : ¬ Reachable 0 n := by
  intro h; generalize hm : 0 = m at h; induction h with
  | one => omega
  | add _ _ ih1 _ =>
      rcases Nat.add_eq_zero_iff.mp hm.symm with ⟨rfl, _⟩
      exact ih1 rfl
  | mul _ _ ih1 ih2 =>
      rcases Nat.mul_eq_zero.mp hm.symm with rfl | rfl
      · exact ih1 rfl
      · exact ih2 rfl

theorem not_reachable_zero_snd (m : ℕ) : ¬ Reachable m 0 := by
  intro h; generalize hn : 0 = n at h; induction h with
  | one => omega
  | add _ _ ih1 _ =>
      rcases Nat.add_eq_zero_iff.mp hn.symm with ⟨rfl, _⟩
      exact ih1 rfl
  | mul _ _ ih1 _ =>
      rcases Nat.add_eq_zero_iff.mp hn.symm with ⟨rfl, _⟩
      exact ih1 rfl

theorem Reachable.dec {m n : ℕ} (h : Reachable m n) :
    ∃ m' n', m' + 1 = m ∧ n' + 1 = n := by
  obtain _ | m := m
  · exact absurd h (not_reachable_zero_fst _)
  obtain _ | n := n
  · exact absurd h (not_reachable_zero_snd _)
  exact ⟨_, _, rfl, rfl⟩

theorem Reachable.le {m n₁ n₂ : ℕ} (hn : n₁ ≤ n₂) (hm : Reachable m n₁) : Reachable m n₂ := by
  induction hn with
  | refl => exact hm
  | step _ ih => convert ih.mul .one; simp

theorem reachable_iff_of_two_le (m n : ℕ) (hm : 2 ≤ m) :
    Reachable m n ↔ ∃ m₁, ∃ _ : m₁ < m, ∃ m₂, ∃ _ : m₂ < m, ∃ n₁, ∃ _ : n₁ < n, ∃ n₂, ∃ _ : n₂ < n,
      n₁ + n₂ = n ∧ Reachable m₁ n₁ ∧ Reachable m₂ n₂ ∧ (m₁ + m₂ = m ∨ m₁ * m₂ = m) := by
  refine ⟨fun hmn ↦ ?_, fun ⟨m₁, hm₁, m₂, hm₂, n₁, hn₁, n₂, hn₂, h₁, h₂, h₃, h₄⟩ ↦
    h₁ ▸ h₄.casesOn (· ▸ .add h₂ h₃) (· ▸ .mul h₂ h₃)⟩
  induction hmn with
  | one => omega
  | @add m₃ m₄ n₃ n₄ h₁ h₂ _ _ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      refine ⟨m₃ + 1, ?_, m₄ + 1, ?_, n₃ + 1, ?_, n₄ + 1, ?_, rfl, h₁, h₂, .inl rfl⟩ <;> omega
  | @mul m₃ m₄ n₃ n₄ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨m₃, n₃, rfl, rfl⟩ := h₁.dec
      obtain ⟨m₄, n₄, rfl, rfl⟩ := h₂.dec
      obtain _ | m₃ := m₃
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₂ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅+n₃+1, ?_, n₆, ?_, by rw [← h₃]; ring, h₄.le ?_, h₅, ?_⟩
        all_goals omega
      obtain _ | m₄ := m₄
      · obtain ⟨m₅, hm₅, m₆, hm₆, n₅, hn₅, n₆, hn₆, h₃, h₄, h₅, h₆⟩ := ih₁ (by omega)
        refine ⟨m₅, ?_, m₆, ?_, n₅, ?_, n₆+n₄+1, ?_, by rw [← h₃]; ring, h₄, h₅.le ?_, ?_⟩
        all_goals omega
      refine ⟨m₃+2, ?_, m₄+2, ?_, _, ?_, _, ?_, rfl, h₁, h₂, .inr rfl⟩
      · refine (Nat.lt_mul_iff_one_lt_right ?_).2 ?_ <;> omega
      · refine (Nat.lt_mul_iff_one_lt_left ?_).2 ?_ <;> omega
      all_goals omega

def Reachable.decAux : ∀ (f m n : ℕ), m ≤ f → Decidable (Reachable m n)
  |     _,     0,     n,  _ => isFalse (not_reachable_zero_fst n)
  |     _,     1,     0,  _ => isFalse (not_reachable_zero_snd 1)
  |     _,     1, _ + 1,  _ => isTrue (Reachable.one.le (by omega))
  |     0, _ + 2,     _, hf => absurd hf (by omega)
  | f + 1, m + 2,     n, hf => by
      let d : ∀ {m₁} (h : m₁ < m + 2) {n}, Decidable (Reachable m₁ n) :=
        fun h ↦ Reachable.decAux f _ _ (by omega)
      refine @decidable_of_iff' _ _ (reachable_iff_of_two_le (m+2) n (by omega)) ?_
      refine Nat.decidableExistsLT' (I := fun m₁ hm₁ ↦ ?_)
      refine Nat.decidableExistsLT' (I := fun m₂ hm₂ ↦ ?_)
      refine Nat.decidableExistsLT' (I := fun n₁ hn₁ ↦ ?_)
      refine Nat.decidableExistsLT' (I := fun n₂ hn₂ ↦ ?_)
      refine instDecidableAnd (dq := ?_)
      refine instDecidableAnd (dp := d hm₁) (dq := ?_)
      exact instDecidableAnd (dp := d hm₂)
  termination_by structural f => f

instance Reachable.decide (m n : ℕ) : Decidable (Reachable m n) := Reachable.decAux m m n le_rfl

def complexity (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else Nat.find ⟨n, Reachable.self n <| n.pos_of_ne_zero h⟩

theorem Reachable.complexity_le {m n : ℕ} (h : Reachable m n) : complexity m ≤ n := by
  unfold complexity
  split_ifs with h'
  · subst h'; exact absurd h (not_reachable_zero_fst n)
  exact Nat.find_min' _ h

theorem Reachable.complexity_eq {m n : ℕ} (h : Reachable m n)
    (min : ∀ n' < n, ¬ Reachable m n') : complexity m = n := by
  refine le_antisymm h.complexity_le ?_
  unfold complexity
  split_ifs with h'
  · subst h'; exact absurd h (not_reachable_zero_fst n)
  exact (Nat.le_find_iff _ _).2 min

theorem Reachable.pow (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : Reachable (m ^ n) (m * n) := by
  induction hn with
  | refl => convert Reachable.self m hm <;> simp
  | step _ ih => exact .mul ih (.self m hm)

private lemma add_cube_le_three_pow_ord {m n a b : ℕ} (hnm : n ≤ m)
    (hm : m ^ 3 ≤ 3 ^ a) (hn : n ^ 3 ≤ 3 ^ b)
    (hm1 : 1 ≤ m) (hn1 : 1 ≤ n) (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hm2 : m = 2 → 2 ≤ a) : (m + n) ^ 3 ≤ 3 ^ (a + b) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rcases lt_trichotomy m 2 with hm_lt2 | rfl | hm_gt2
    · have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      have hab : 2 ≤ a + b := by omega
      calc (1 + 1) ^ 3 = 8 := by norm_num
        _ ≤ 3 ^ 2 := by norm_num
        _ ≤ 3 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) hab
    · have ha2 : 2 ≤ a := hm2 rfl
      have hab : 3 ≤ a + b := by omega
      calc (2 + 1) ^ 3 = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) hab
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have hstep : (k + 3 + 1) ^ 3 ≤ 3 * (k + 3) ^ 3 := by
        nlinarith [pow_nonneg (Nat.zero_le k) 3]
      have hab : a + 1 ≤ a + b := by omega
      calc (k + 3 + 1) ^ 3 ≤ 3 * (k + 3) ^ 3 := hstep
        _ ≤ 3 * 3 ^ a := Nat.mul_le_mul_left 3 hm
        _ = 3 ^ (a + 1) := by ring
        _ ≤ 3 ^ (a + b) := Nat.pow_le_pow_right (by norm_num) hab
  · have hprod : m + n ≤ m * n := by nlinarith
    calc (m + n) ^ 3 ≤ (m * n) ^ 3 := Nat.pow_le_pow_left hprod 3
      _ = m ^ 3 * n ^ 3 := by ring
      _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul hm hn
      _ = 3 ^ (a + b) := (pow_add 3 a b).symm

private lemma Reachable.cube_bound {m a : ℕ} (h : Reachable m a) :
    m ^ 3 ≤ 3 ^ a ∧ 1 ≤ m ∧ 1 ≤ a ∧ (m = 2 → 2 ≤ a) := by
  induction h with
  | one => refine ⟨by norm_num, by omega, by omega, by omega⟩
  | @add m n a b _ _ ihm ihn =>
      rcases ihm with ⟨hm, hm1, ha1, hm2⟩
      rcases ihn with ⟨hn, hn1, hb1, hn2⟩
      refine ⟨?_, by omega, by omega, by omega⟩
      rcases le_total n m with hle | hle
      · exact add_cube_le_three_pow_ord hle hm hn hm1 hn1 ha1 hb1 hm2
      · rw [add_comm m n, add_comm a b]
        exact add_cube_le_three_pow_ord hle hn hm hn1 hm1 hb1 ha1 hn2
  | @mul m n a b _ _ ihm ihn =>
      rcases ihm with ⟨hm, hm1, ha1, _⟩
      rcases ihn with ⟨hn, hn1, hb1, _⟩
      refine ⟨?_, Nat.mul_pos hm1 hn1, by omega, by omega⟩
      calc (m * n) ^ 3 = m ^ 3 * n ^ 3 := by ring
        _ ≤ 3 ^ a * 3 ^ b := Nat.mul_le_mul hm hn
        _ = 3 ^ (a + b) := (pow_add 3 a b).symm

theorem complexity_three_pow : ∀ n : ℕ, 0 < n → complexity (3 ^ n) = 3 * n := by
  intro n hn
  refine (Reachable.pow 3 n (by norm_num) hn).complexity_eq fun a ha hreach => ?_
  have hcb := (hreach.cube_bound).1
  have hpow : 3 ^ (3 * n) ≤ 3 ^ a := by
    have h1 : (3 ^ n) ^ 3 = 3 ^ (3 * n) := by ring
    omega
  have hle : 3 * n ≤ a := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 3)).mp hpow
  omega

#print axioms complexity_three_pow
end Mathoverflow75792

namespace Mathoverflow17560

private def fwdDiff (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t + 1) - f t

private lemma hasDerivAt_fwdDiff {f f' : ℝ → ℝ} (hf : ∀ t > 0, HasDerivAt f (f' t) t) :
    ∀ t > 0, HasDerivAt (fwdDiff f) (fwdDiff f' t) t := by
  intro t ht
  unfold fwdDiff
  have h1 : HasDerivAt (fun u : ℝ => f (u + 1)) (f' (t + 1)) t := by
    have hid : HasDerivAt (fun u : ℝ => u + 1) (1 : ℝ) t := by
      simpa using (hasDerivAt_id' t).add_const (1 : ℝ)
    have hc : HasDerivAt (f ∘ fun u : ℝ => u + 1) (f' (t + 1) * 1) t :=
      HasDerivAt.comp t (hf (t + 1) (by linarith)) hid
    simpa only [Function.comp_def, mul_one] using hc
  exact h1.sub (hf t ht)

private lemma hasDerivAt_fwdDiff_iter (k : ℕ) {f f' : ℝ → ℝ}
    (hf : ∀ t > 0, HasDerivAt f (f' t) t) :
    ∀ t > 0, HasDerivAt (fwdDiff^[k] f) ((fwdDiff^[k] f') t) t := by
  induction k generalizing f f' with
  | zero => exact hf
  | succ k ih =>
      simpa only [Function.iterate_succ_apply] using ih (hasDerivAt_fwdDiff hf)

private lemma fwdDiff_iter_mvt : ∀ (k : ℕ) (seq : ℕ → ℝ → ℝ),
    (∀ j < k, ∀ t > 0, HasDerivAt (seq j) (seq (j + 1) t) t) →
    ∀ a > 0, ∃ ξ : ℝ, a ≤ ξ ∧ (fwdDiff^[k] (seq 0)) a = seq k ξ
  | 0, seq, _, a, _ => ⟨a, le_rfl, rfl⟩
  | k + 1, seq, hderiv, a, ha => by
      rw [Function.iterate_succ_apply']
      have hG : ∀ t > 0, HasDerivAt (fwdDiff^[k] (seq 0)) ((fwdDiff^[k] (seq 1)) t) t :=
        hasDerivAt_fwdDiff_iter k (hderiv 0 (by omega))
      have hcont : ContinuousOn (fwdDiff^[k] (seq 0)) (Set.Icc a (a + 1)) := by
        intro t ht
        exact (hG t (by linarith [ht.1])).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo a (a + 1),
          HasDerivAt (fwdDiff^[k] (seq 0)) ((fwdDiff^[k] (seq 1)) t) t :=
        fun t ht => hG t (by linarith [ht.1])
      obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope (fwdDiff^[k] (seq 0))
        ((fwdDiff^[k] (seq 1))) (by linarith : a < a + 1) hcont hdiff
      have hslope : (fwdDiff^[k] (seq 0) (a + 1) - fwdDiff^[k] (seq 0) a) / (a + 1 - a) =
          fwdDiff^[k] (seq 0) (a + 1) - fwdDiff^[k] (seq 0) a := by ring
      rw [hslope] at hη_eq
      let seq' : ℕ → ℝ → ℝ := fun j => seq (j + 1)
      have hderiv' : ∀ j < k, ∀ t > 0, HasDerivAt (seq' j) (seq' (j + 1) t) t :=
        fun j hj => hderiv (j + 1) (by omega)
      obtain ⟨ξ, hηξ, hξ_eq⟩ := fwdDiff_iter_mvt k seq' hderiv' η (by linarith [hη_mem.1])
      refine ⟨ξ, by linarith [hη_mem.1], ?_⟩
      change (fwdDiff^[k] (seq 0)) (a + 1) - (fwdDiff^[k] (seq 0)) a = seq (k + 1) ξ
      rw [← hη_eq]
      exact hξ_eq

private lemma fwdDiff_iter_int_at_nat (k : ℕ) (f : ℝ → ℝ)
    (hint : ∀ n : ℕ, ∃ z : ℤ, f n = z) : ∀ n : ℕ, ∃ z : ℤ, (fwdDiff^[k] f) n = z := by
  induction k with
  | zero => exact hint
  | succ k ih =>
      intro n
      rw [Function.iterate_succ_apply']
      rcases ih (n + 1) with ⟨z1, hz1⟩
      rcases ih n with ⟨z0, hz0⟩
      refine ⟨z1 - z0, ?_⟩
      change (fwdDiff^[k] f) ((n : ℝ) + 1) - (fwdDiff^[k] f) (n : ℝ) = ((z1 - z0 : ℤ) : ℝ)
      have hn1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [← hn1, hz1, hz0]
      push_cast
      rfl

theorem mathoverflow_17560.variants.all_nats {x : ℝ} (hx : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) ^ x = m) :
    ∃ m : ℕ, x = m := by
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · rcases hx 2 with ⟨m, hm⟩
    norm_num at hm
    have hpos : (0 : ℝ) < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) x
    have hlt1 : (2 : ℝ) ^ x < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hx_neg
    rw [hm] at hpos hlt1
    have hm_pos : 0 < m := by exact_mod_cast hpos
    have hm_lt1 : m < 1 := by exact_mod_cast hlt1
    omega
  · exact ⟨0, by simp⟩
  · let k : ℕ := Nat.floor x + 2
    let fall : ℕ → ℝ := fun j => ∏ i ∈ Finset.range j, (x - i)
    let seq : ℕ → ℝ → ℝ := fun j t => fall j * t ^ (x - j)
    have hderiv : ∀ j < k, ∀ t > 0, HasDerivAt (seq j) (seq (j + 1) t) t := by
      intro j _ t ht
      dsimp [seq, fall]
      rw [Finset.prod_range_succ]
      have hrp : HasDerivAt (fun u : ℝ => u ^ (x - j)) ((x - j) * t ^ (x - j - 1)) t := by
        simpa using Real.hasDerivAt_rpow_const (p := x - j) (Or.inl ht.ne')
      have hmul := hrp.const_mul (∏ i ∈ Finset.range j, (x - i))
      convert hmul using 1
      · push_cast; ring_nf
    let P : ℝ := fall k
    by_cases hP : P = 0
    · dsimp [P, fall] at hP
      rcases Finset.prod_eq_zero_iff.mp hP with ⟨i, _, hi⟩
      exact ⟨i, sub_eq_zero.mp hi⟩
    · let N : ℕ := Nat.floor |P| + 2
      have hN_pos : (0 : ℝ) < N := by positivity
      obtain ⟨ξ, hNξ, hξ_eq⟩ := fwdDiff_iter_mvt k seq hderiv N hN_pos
      have hf0 : seq 0 = fun t : ℝ => t ^ x := by
        funext t
        simp [seq, fall]
      rw [hf0] at hξ_eq
      have hint0 : ∀ n : ℕ, ∃ z : ℤ, (fun t : ℝ => t ^ x) n = z := by
        intro n
        rcases hx n with ⟨m, hm⟩
        exact ⟨(m : ℤ), by simpa using hm⟩
      rcases fwdDiff_iter_int_at_nat k (fun t : ℝ => t ^ x) hint0 N with ⟨z, hz⟩
      have hξ_gt1 : (1 : ℝ) < ξ := by
        have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
        linarith
      have hkx : 1 < (k : ℝ) - x := by
        have hfl : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
        have hk_cast : (k : ℝ) = (Nat.floor x : ℝ) + 2 := by push_cast [k]; ring
        linarith
      have hpow_ge : (N : ℝ) ≤ ξ ^ ((k : ℝ) - x) := by
        calc (N : ℝ) ≤ ξ := hNξ
          _ = ξ ^ (1 : ℝ) := (Real.rpow_one ξ).symm
          _ ≤ ξ ^ ((k : ℝ) - x) := Real.rpow_le_rpow_of_exponent_le hξ_gt1.le hkx.le
      have hξ_pos : 0 < ξ := by linarith
      have hpow_pos : 0 < ξ ^ ((k : ℝ) - x) := Real.rpow_pos_of_pos hξ_pos _
      have hrpow_inv : ξ ^ (x - (k : ℝ)) = (ξ ^ ((k : ℝ) - x))⁻¹ := by
        rw [show x - (k : ℝ) = -((k : ℝ) - x) by ring, Real.rpow_neg hξ_pos.le]
      have habs_lt1 : |(z : ℝ)| < 1 := by
        rw [← hz, hξ_eq]
        dsimp [seq]
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ_pos _), hrpow_inv]
        have hP_lt_N : |P| < (N : ℝ) := by
          have hfl : |P| < (Nat.floor |P| : ℝ) + 1 := Nat.lt_floor_add_one |P|
          have hN_cast : (N : ℝ) = (Nat.floor |P| : ℝ) + 2 := by push_cast [N]; ring
          linarith
        have hle1 : |P| * (ξ ^ ((k : ℝ) - x))⁻¹ ≤ |P| * (N : ℝ)⁻¹ := by
          gcongr
        have hlt2 : |P| * (N : ℝ)⁻¹ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one hN_pos]
          exact hP_lt_N
        exact lt_of_le_of_lt hle1 hlt2
      have hz0 : z = 0 := by
        have h1 : (|z| : ℝ) < (1 : ℝ) := by simpa using habs_lt1
        have h2 : |z| < 1 := by exact_mod_cast h1
        have h3 := abs_lt.mp h2
        omega
      have hval0 : P * ξ ^ (x - (k : ℝ)) = 0 := by
        have := hz.symm.trans hξ_eq
        simpa [seq, P, hz0] using this.symm
      rcases mul_eq_zero.mp hval0 with hP0 | hr0
      · exact absurd hP0 hP
      · exact absurd hr0 (Real.rpow_pos_of_pos hξ_pos _).ne'

#print axioms mathoverflow_17560.variants.all_nats
end Mathoverflow17560

open MeasureTheory

namespace Erdos999

def IsApproximable (f : ℕ → ℝ) (x : ℝ) : Prop :=
  {q : ℕ | 0 < q ∧ ∃ p : ℤ, Int.gcd p q = 1 ∧ |x - p / q| < f q / q}.Infinite

private def coprimeWindow (q : ℕ) : Finset ℤ :=
  (Finset.Ico (-(q : ℤ)) (2 * (q : ℤ))).filter (fun p => Int.gcd p q = 1)

private lemma nat_coprime_of_int_shift {p : ℤ} {q r : ℕ} (hgcd : Int.gcd p q = 1)
    (hr : (r : ℤ) = p + q ∨ (r : ℤ) = p ∨ (r : ℤ) = p - q) : q.Coprime r := by
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, ← Int.isCoprime_iff_gcd_eq_one]
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hgcd with ⟨u, v, huv⟩
  rcases hr with h1 | h2 | h3
  · refine ⟨u, v - u, ?_⟩
    rw [h1]
    calc u * (p + q) + (v - u) * q = u * p + v * q := by ring
      _ = 1 := huv
  · refine ⟨u, v, ?_⟩
    rw [h2]
    exact huv
  · refine ⟨u, v + u, ?_⟩
    rw [h3]
    calc u * (p - q) + (v + u) * q = u * p + v * q := by ring
      _ = 1 := huv

private lemma card_coprimeWindow_le (q : ℕ) (hq : 0 < q) :
    (coprimeWindow q).card ≤ 3 * q.totient := by
  let S0 := ((Finset.range q).filter q.Coprime).image (fun r : ℕ => -(q : ℤ) + r)
  let S1 := ((Finset.range q).filter q.Coprime).image (fun r : ℕ => (r : ℤ))
  let S2 := ((Finset.range q).filter q.Coprime).image (fun r : ℕ => (q : ℤ) + r)
  have hsub : coprimeWindow q ⊆ S0 ∪ (S1 ∪ S2) := by
    intro p hp
    simp only [coprimeWindow, Finset.mem_filter, Finset.mem_Ico] at hp
    rcases hp with ⟨⟨hlo, hhi⟩, hgcd⟩
    by_cases hp0 : p < 0
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨(p + q).toNat, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, nat_coprime_of_int_shift hgcd (Or.inl (Int.toNat_of_nonneg (by omega)))⟩
    · apply Finset.mem_union_right
      by_cases hpq : p < q
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨p.toNat, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, nat_coprime_of_int_shift hgcd (Or.inr (Or.inl (Int.toNat_of_nonneg (by omega))))⟩
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨(p - q).toNat, ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, nat_coprime_of_int_shift hgcd (Or.inr (Or.inr (Int.toNat_of_nonneg (by omega))))⟩
  have hc0 : S0.card ≤ q.totient := Nat.totient_eq_card_coprime q ▸ Finset.card_image_le
  have hc1 : S1.card ≤ q.totient := Nat.totient_eq_card_coprime q ▸ Finset.card_image_le
  have hc2 : S2.card ≤ q.totient := Nat.totient_eq_card_coprime q ▸ Finset.card_image_le
  calc (coprimeWindow q).card ≤ (S0 ∪ (S1 ∪ S2)).card := Finset.card_le_card hsub
    _ ≤ S0.card + (S1 ∪ S2).card := Finset.card_union_le _ _
    _ ≤ S0.card + (S1.card + S2.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ 3 * q.totient := by omega

theorem erdos_999.variants.easy_direction (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q)
    (h : ∀ᵐ x : ℝ, IsApproximable f x) :
    ¬ Summable fun q : ℕ ↦ (Nat.totient q : ℝ) * f q / q := by
  intro hsum
  have htend := hsum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨Q, hQ⟩ := htend (1 / 2) (by norm_num)
  let Q1 := max Q 1
  let E : ℕ → Set ℝ := fun q =>
    if q < Q1 then ∅
    else ⋃ p ∈ coprimeWindow q, Set.Ioo ((p : ℝ) / q - f q / q) ((p : ℝ) / q + f q / q)
  have hvol_le : ∀ q : ℕ, volume (E q) ≤ ENNReal.ofReal (6 * ((q.totient : ℝ) * f q / q)) := by
    intro q
    dsimp [E]
    split_ifs with hlt
    · simp
    · have hq1 : 1 ≤ q := le_trans (le_max_right Q 1) (not_lt.mp hlt)
      have hq_pos : 0 < q := by omega
      calc volume (⋃ p ∈ coprimeWindow q, Set.Ioo ((p : ℝ) / q - f q / q) ((p : ℝ) / q + f q / q))
          ≤ ∑ p ∈ coprimeWindow q, volume (Set.Ioo ((p : ℝ) / q - f q / q) ((p : ℝ) / q + f q / q)) :=
            measure_biUnion_finset_le (coprimeWindow q) _
        _ = ∑ _p ∈ coprimeWindow q, ENNReal.ofReal (2 * (f q / q)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Real.volume_Ioo]
            congr 1
            ring
        _ = ((coprimeWindow q).card : ENNReal) * ENNReal.ofReal (2 * (f q / q)) := by simp
        _ ≤ ((3 * q.totient : ℕ) : ENNReal) * ENNReal.ofReal (2 * (f q / q)) := by
            gcongr
            exact_mod_cast card_coprimeWindow_le q hq_pos
        _ = ENNReal.ofReal ((3 * (q.totient : ℝ)) * (2 * (f q / q))) := by
            have hnn1 : (0 : ℝ) ≤ 3 * (q.totient : ℝ) := by positivity
            have hnn2 : (0 : ℝ) ≤ 2 * (f q / q) := by
              have hfq := hf q
              positivity
            rw [ENNReal.ofReal_mul hnn1]
            congr 1
            norm_cast
        _ = ENNReal.ofReal (6 * ((q.totient : ℝ) * f q / q)) := by
            congr 1
            ring
  have hsum6 : Summable fun q : ℕ => 6 * ((q.totient : ℝ) * f q / q) := hsum.mul_left 6
  have htsum_ne_top : (∑' q : ℕ, volume (E q)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by have := hf q; positivity) hsum6]
    exact ENNReal.ofReal_ne_top
  have hlimsup_zero : volume (Filter.limsup E Filter.atTop) = 0 :=
    measure_limsup_atTop_eq_zero htsum_ne_top
  have hsubset : Set.Ioo (0 : ℝ) 1 ∩ {x | IsApproximable f x} ⊆ Filter.limsup E Filter.atTop := by
    rintro x ⟨hxI, hxApp⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    obtain ⟨q, hq_mem, hq_gt⟩ := hxApp.exists_gt (max N Q1)
    refine ⟨q, le_trans (le_max_left N Q1) hq_gt.le, ?_⟩
    have hq_ge_Q1 : ¬ q < Q1 := not_lt.mpr (le_trans (le_max_right N Q1) hq_gt.le)
    dsimp [E]
    rw [ite_eq_right_iff.mpr fun hlt => absurd hlt hq_ge_Q1]
    rcases hq_mem with ⟨hq_pos, p, hcop, habs⟩
    have hq_ge_Q : Q ≤ q := le_trans (le_max_left Q 1) (le_trans (le_max_right N Q1) hq_gt.le)
    have hdist := hQ q hq_ge_Q
    have htot1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
      exact_mod_cast (Nat.totient_pos.mpr hq_pos)
    have hfq_nn : 0 ≤ f q / q := div_nonneg (hf q) (by positivity)
    have hprod_nn : 0 ≤ (q.totient : ℝ) * f q / q := div_nonneg (mul_nonneg (by positivity) (hf q)) (by positivity)
    have hfq_lt_half : f q / q < 1 / 2 := by
      have hprod_lt : (q.totient : ℝ) * f q / q < 1 / 2 := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hprod_nn] at hdist
        exact hdist
      have hle : f q / q ≤ (q.totient : ℝ) * f q / q := by
        rw [div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < q)]
        nlinarith [hf q]
      linarith
    have habs_pair := abs_sub_lt_iff.mp habs
    have hp_lo_r : -(q : ℝ) < (p : ℝ) := by
      have h1 : x - f q / q < (p : ℝ) / q := by linarith [habs_pair.1]
      have h2 : -(1 : ℝ) < (p : ℝ) / q := by linarith [hxI.1]
      have hqR : (0 : ℝ) < q := by positivity
      have := (lt_div_iff₀ hqR).mp h2
      linarith
    have hp_hi_r : (p : ℝ) < 2 * (q : ℝ) := by
      have h1 : (p : ℝ) / q < x + f q / q := by linarith [habs_pair.2]
      have h2 : (p : ℝ) / q < 2 := by linarith [hxI.2]
      have hqR : (0 : ℝ) < q := by positivity
      have := (div_lt_iff₀ hqR).mp h2
      linarith
    have hp_mem : p ∈ coprimeWindow q := by
      rw [coprimeWindow, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, hcop⟩
      · exact (Int.cast_lt (R := ℝ)).mp (by simpa using hp_lo_r) |>.le
      · exact (Int.cast_lt (R := ℝ)).mp (by push_cast; exact hp_hi_r)
    refine Set.mem_biUnion hp_mem ?_
    rw [Set.mem_Ioo]
    constructor <;> linarith [habs_pair.1, habs_pair.2]
  have hae_compl : volume {x : ℝ | ¬ IsApproximable f x} = 0 := by
    simpa [ae_iff] using h
  have hIoo_le : volume (Set.Ioo (0 : ℝ) 1) ≤
      volume (Set.Ioo (0 : ℝ) 1 ∩ {x | IsApproximable f x}) +
      volume {x : ℝ | ¬ IsApproximable f x} := by
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro x hx
    by_cases hxA : IsApproximable f x
    · exact Or.inl ⟨hx, hxA⟩
    · exact Or.inr hxA
  have hIoo_zero : volume (Set.Ioo (0 : ℝ) 1) = 0 := by
    have h1 : volume (Set.Ioo (0 : ℝ) 1 ∩ {x | IsApproximable f x}) = 0 :=
      nonpos_iff_eq_zero.mp (hlimsup_zero ▸ measure_mono hsubset)
    rw [h1, hae_compl, add_zero] at hIoo_le
    exact nonpos_iff_eq_zero.mp hIoo_le
  rw [Real.volume_Ioo] at hIoo_zero
  norm_num at hIoo_zero

#print axioms erdos_999.variants.easy_direction
end Erdos999

namespace Arxiv.«2604.08040»

variable (G : Type*) [Group G] [Fintype G]

noncomputable def cyc : ℕ :=
  Nat.card {H : Subgroup G // IsCyclic H}

private def genCarrier5 (g : alternatingGroup (Fin 5)) : Finset (alternatingGroup (Fin 5)) :=
  ({0, 1, 2, 3, 4} : Finset ℕ).image (fun k => g ^ k)

private lemma a5_pow_order_small (g : alternatingGroup (Fin 5)) :
    g ^ 1 = 1 ∨ g ^ 2 = 1 ∨ g ^ 3 = 1 ∨ g ^ 5 = 1 := by
  revert g
  decide +kernel

private lemma a5_mem_genCarrier5_iff (g x : alternatingGroup (Fin 5)) :
    x ∈ genCarrier5 g ↔ x ∈ Subgroup.zpowers g := by
  constructor
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact ⟨(k : ℤ), zpow_natCast g k⟩
  · rintro ⟨m, rfl⟩
    have hord_le : orderOf g ≤ 5 := by
      rcases a5_pow_order_small g with h1 | h2 | h3 | h5
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)) (by omega)
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h2)) (by omega)
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h3)) (by omega)
      · exact Nat.le_trans (Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h5)) (by omega)
    have hpos : 0 < orderOf g := orderOf_pos g
    let k := (m % (orderOf g : ℤ)).toNat
    have hk_lt : k < 5 := by
      have hm0 : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by positivity)
      have hmlt : m % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      omega
    have hk_mem : k ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    refine Finset.mem_image.mpr ⟨k, hk_mem, ?_⟩
    have hm0 : 0 ≤ m % (orderOf g : ℤ) := Int.emod_nonneg m (by positivity)
    have heq_z : (k : ℤ) = m % (orderOf g : ℤ) := Int.toNat_of_nonneg hm0
    calc g ^ k = g ^ (k : ℤ) := (zpow_natCast g k).symm
      _ = g ^ (m % (orderOf g : ℤ)) := by rw [heq_z]
      _ = g ^ m := zpow_mod_orderOf g m

theorem cyc_alternatingGroup_five : cyc (alternatingGroup (Fin 5)) = 32 := by
  unfold cyc
  let S := (Finset.univ : Finset (alternatingGroup (Fin 5))).image genCarrier5
  have hcardS : S.card = 32 := by decide +kernel
  let toSub : {s : Finset (alternatingGroup (Fin 5)) // s ∈ S} →
      {H : Subgroup (alternatingGroup (Fin 5)) // IsCyclic H} := fun ⟨s, hs⟩ =>
    let g := Classical.choose (Finset.mem_image.mp hs)
    ⟨Subgroup.zpowers g, Subgroup.isCyclic_zpowers g⟩
  have hbij : Function.Bijective toSub := by
    constructor
    · rintro ⟨s1, hs1⟩ ⟨s2, hs2⟩ heq
      have hsub : Subgroup.zpowers (Classical.choose (Finset.mem_image.mp hs1)) =
          Subgroup.zpowers (Classical.choose (Finset.mem_image.mp hs2)) := congrArg Subtype.val heq
      have hg1 := (Classical.choose_spec (Finset.mem_image.mp hs1)).2
      have hg2 := (Classical.choose_spec (Finset.mem_image.mp hs2)).2
      apply Subtype.ext
      change s1 = s2
      rw [← hg1, ← hg2]
      ext x
      rw [a5_mem_genCarrier5_iff, hsub, ← a5_mem_genCarrier5_iff]
    · rintro ⟨H, hcyc⟩
      obtain ⟨⟨g, hgH⟩, hgen⟩ := hcyc.exists_generator
      have hHz : Subgroup.zpowers g = H := by
        ext x
        constructor
        · rintro ⟨m, rfl⟩
          exact Subgroup.zpow_mem H hgH m
        · intro hx
          rcases hgen ⟨x, hx⟩ with ⟨m, hm⟩
          exact ⟨m, congrArg Subtype.val hm⟩
      let s : Finset (alternatingGroup (Fin 5)) := genCarrier5 g
      have hs : s ∈ S := Finset.mem_image_of_mem genCarrier5 (Finset.mem_univ g)
      refine ⟨⟨s, hs⟩, Subtype.ext ?_⟩
      dsimp [toSub]
      have hchoose := (Classical.choose_spec (Finset.mem_image.mp hs)).2
      rw [← hHz]
      ext x
      rw [← a5_mem_genCarrier5_iff, hchoose, a5_mem_genCarrier5_iff]
  rw [← Nat.card_congr (Equiv.ofBijective toSub hbij), Nat.card_eq_fintype_card, Fintype.card_coe, hcardS]

#print axioms cyc_alternatingGroup_five
end Arxiv.«2604.08040»
