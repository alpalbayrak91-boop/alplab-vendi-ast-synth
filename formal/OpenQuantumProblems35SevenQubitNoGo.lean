-- SPDX-License-Identifier: MIT
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators

namespace OpenQuantumProblem35SevenQubitNoGo

abbrev Config (n d : ℕ) := Fin n → Fin d
abbrev StateVector (n d : ℕ) := Config n d → ℂ

def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ∑ x : Config n d, ψ x * star (ψ x) = 1

def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  fun x => ψ (permuteConfig π x)

@[simp]
lemma permuteState_apply {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) (x : Config n d) :
    permuteState π ψ x = ψ (permuteConfig π x) := rfl

def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then x ⟨i.1, hi⟩
    else y ⟨i.1 - m, by have := Nat.le_of_not_gt hi; omega⟩

noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

noncomputable def maximallyMixed (m d : ℕ) : Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) • (1 : Matrix (Config m d) (Config m d) ℂ)

def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

def ExistsAME (n d : ℕ) : Prop := ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

/-! ## Pauli-Free Spin-Flip Idempotent Half-Eigenvalue Disproof of `AME(7, 2)` -/

private def setBit5 (i : Fin 5) (b : Fin 2) (u : Config 5 2) : Config 5 2 :=
  fun k => if k = i then b else u k

private def flipAll5 (u : Config 5 2) : Config 5 2 :=
  fun k => ⟨1 - (u k).1, by have := (u k).2; omega⟩

private lemma flipAll5_involutive (u : Config 5 2) : flipAll5 (flipAll5 u) = u := by
  funext k; apply Fin.ext; dsimp [flipAll5]; have := (u k).2; omega

private def flipAll5Equiv : Config 5 2 ≃ Config 5 2 where
  toFun := flipAll5
  invFun := flipAll5
  left_inv := flipAll5_involutive
  right_inv := flipAll5_involutive

private def prefixFlip (m : ℕ) (u v : Config 5 2) : Config 5 2 :=
  fun k => if k.1 < m then ⟨1 - (v k).1, by have := (v k).2; omega⟩ else u k

private def wt5 (u : Config 5 2) : ℕ := ∑ k : Fin 5, (u k).1

private def traceAt5 (i : Fin 5) (A : Matrix (Config 5 2) (Config 5 2) ℂ) :
    Matrix (Config 5 2) (Config 5 2) ℂ :=
  fun u v => if u i = v i then A (setBit5 i 0 u) (setBit5 i 0 v) + A (setBit5 i 1 u) (setBit5 i 1 v) else 0

private def phiAt5 (i : Fin 5) (A : Matrix (Config 5 2) (Config 5 2) ℂ) :
    Matrix (Config 5 2) (Config 5 2) ℂ :=
  traceAt5 i A - A

private def phi5 (A : Matrix (Config 5 2) (Config 5 2) ℂ) :
    Matrix (Config 5 2) (Config 5 2) ℂ :=
  phiAt5 0 (phiAt5 1 (phiAt5 2 (phiAt5 3 (phiAt5 4 A))))

private lemma phiAt5_sub (i : Fin 5) (A B : Matrix (Config 5 2) (Config 5 2) ℂ) :
    phiAt5 i (A - B) = phiAt5 i A - phiAt5 i B := by
  ext u v; dsimp [phiAt5, traceAt5]; split_ifs <;> ring

private lemma phiAt5_add (i : Fin 5) (A B : Matrix (Config 5 2) (Config 5 2) ℂ) :
    phiAt5 i (A + B) = phiAt5 i A + phiAt5 i B := by
  ext u v; dsimp [phiAt5, traceAt5]; split_ifs <;> ring

private lemma phiAt5_smul (i : Fin 5) (c : ℂ) (A : Matrix (Config 5 2) (Config 5 2) ℂ) :
    phiAt5 i (c • A) = c • phiAt5 i A := by
  ext u v; dsimp [phiAt5, traceAt5]; split_ifs <;> simp [mul_add, mul_sub]

private lemma setBit5_eq_iff (i : Fin 5) (b1 b2 : Fin 2) (u v : Config 5 2) (hui : u i = v i) :
    (setBit5 i b1 u = setBit5 i b2 v) ↔ (b1 = b2 ∧ u = v) := by
  constructor
  · intro h
    have hb : b1 = b2 := by simpa [setBit5] using congrArg (fun f => f i) h
    refine ⟨hb, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; exact hui
    · simpa [setBit5, hk] using congrArg (fun f => f k) h
  · rintro ⟨rfl, rfl⟩; rfl

private lemma traceAt5_one (i : Fin 5) :
    traceAt5 i (1 : Matrix (Config 5 2) (Config 5 2) ℂ) = 2 • 1 := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [traceAt5, Matrix.one_apply, setBit5_eq_iff i _ _ u u rfl]
    norm_num
  · by_cases hui : u i = v i
    · simp [traceAt5, hui, Matrix.one_apply, setBit5_eq_iff i _ _ u v hui, huv]
    · simp [traceAt5, hui, Matrix.one_apply, huv]

private lemma phiAt5_one (i : Fin 5) :
    phiAt5 i (1 : Matrix (Config 5 2) (Config 5 2) ℂ) = 1 := by
  rw [phiAt5, traceAt5_one, two_smul, add_sub_cancel_right]

private lemma phiAt5_prefixFlip (i : Fin 5) (A : Matrix (Config 5 2) (Config 5 2) ℂ)
    (u v : Config 5 2) :
    phiAt5 i A (prefixFlip i.1 u v) (prefixFlip i.1 v u) =
      ((-1 : ℂ) ^ ((u i).1 + (v i).1)) *
        A (prefixFlip (i.1 + 1) u v) (prefixFlip (i.1 + 1) v u) := by
  have hu_at : prefixFlip i.1 u v i = u i := by simp [prefixFlip]
  have hv_at : prefixFlip i.1 v u i = v i := by simp [prefixFlip]
  have hset_u : ∀ (b : Fin 2), b.1 = 1 - (v i).1 →
      setBit5 i b (prefixFlip i.1 u v) = prefixFlip (i.1 + 1) u v := by
    intro b hb; funext k
    by_cases hk : k = i
    · subst hk; apply Fin.ext; simp [setBit5, prefixFlip, hb]
    · have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
      have hlt : k.1 < i.1 + 1 ↔ k.1 < i.1 := by omega
      simp [setBit5, hk, prefixFlip, hlt]
  have hset_v : ∀ (b : Fin 2), b.1 = 1 - (u i).1 →
      setBit5 i b (prefixFlip i.1 v u) = prefixFlip (i.1 + 1) v u := by
    intro b hb; funext k
    by_cases hk : k = i
    · subst hk; apply Fin.ext; simp [setBit5, prefixFlip, hb]
    · have hne : k.1 ≠ i.1 := fun h => hk (Fin.ext h)
      have hlt : k.1 < i.1 + 1 ↔ k.1 < i.1 := by omega
      simp [setBit5, hk, prefixFlip, hlt]
  have hself_u : ∀ b : Fin 2, u i = b → setBit5 i b (prefixFlip i.1 u v) = prefixFlip i.1 u v := by
    intro b hb; funext k; by_cases hk : k = i <;> simp [setBit5, hk, prefixFlip, hb]
  have hself_v : ∀ b : Fin 2, v i = b → setBit5 i b (prefixFlip i.1 v u) = prefixFlip i.1 v u := by
    intro b hb; funext k; by_cases hk : k = i <;> simp [setBit5, hk, prefixFlip, hb]
  dsimp [phiAt5, traceAt5]
  rw [hu_at, hv_at]
  rcases (by have := (u i).2; omega : (u i).1 = 0 ∨ (u i).1 = 1) with hu0 | hu1 <;>
    rcases (by have := (v i).2; omega : (v i).1 = 0 ∨ (v i).1 = 1) with hv0 | hv1
  · have hui : u i = 0 := Fin.ext hu0
    have hvi : v i = 0 := Fin.ext hv0
    rw [if_pos (hui.trans hvi.symm), hself_u 0 hui, hself_v 0 hvi,
      hset_u 1 (by simp [hv0]), hset_v 1 (by simp [hu0]), hu0, hv0]
    simp
  · have hui : u i = 0 := Fin.ext hu0
    have hvi : v i = 1 := Fin.ext hv1
    have hne : u i ≠ v i := by rw [hui, hvi]; decide
    rw [if_neg hne, ← hset_u 0 (by simp [hv1]), ← hset_v 1 (by simp [hu0]),
      hself_u 0 hui, hself_v 1 hvi, hu0, hv1]
    simp
  · have hui : u i = 1 := Fin.ext hu1
    have hvi : v i = 0 := Fin.ext hv0
    have hne : u i ≠ v i := by rw [hui, hvi]; decide
    rw [if_neg hne, ← hset_u 1 (by simp [hv0]), ← hset_v 0 (by simp [hu1]),
      hself_u 1 hui, hself_v 0 hvi, hu1, hv0]
    simp
  · have hui : u i = 1 := Fin.ext hu1
    have hvi : v i = 1 := Fin.ext hv1
    rw [if_pos (hui.trans hvi.symm), hself_u 1 hui, hself_v 1 hvi,
      hset_u 0 (by simp [hv1]), hset_v 0 (by simp [hu1]), hu1, hv1]
    simp

private lemma phi5_apply (A : Matrix (Config 5 2) (Config 5 2) ℂ) (u v : Config 5 2) :
    phi5 A u v = ((-1 : ℂ) ^ (wt5 u + wt5 v)) * A (flipAll5 v) (flipAll5 u) := by
  have h0u : prefixFlip 0 u v = u := by funext k; simp [prefixFlip]
  have h0v : prefixFlip 0 v u = v := by funext k; simp [prefixFlip]
  have h5u : prefixFlip 5 u v = flipAll5 v := by funext k; simp [prefixFlip, flipAll5, k.2]
  have h5v : prefixFlip 5 v u = flipAll5 u := by funext k; simp [prefixFlip, flipAll5, k.2]
  let A4 := phiAt5 4 A
  let A3 := phiAt5 3 A4
  let A2 := phiAt5 2 A3
  let A1 := phiAt5 1 A2
  have s0 : phiAt5 0 A1 (prefixFlip 0 u v) (prefixFlip 0 v u) =
      ((-1 : ℂ) ^ ((u 0).1 + (v 0).1)) * A1 (prefixFlip 1 u v) (prefixFlip 1 v u) :=
    phiAt5_prefixFlip 0 A1 u v
  have s1 : A1 (prefixFlip 1 u v) (prefixFlip 1 v u) =
      ((-1 : ℂ) ^ ((u 1).1 + (v 1).1)) * A2 (prefixFlip 2 u v) (prefixFlip 2 v u) :=
    phiAt5_prefixFlip 1 A2 u v
  have s2 : A2 (prefixFlip 2 u v) (prefixFlip 2 v u) =
      ((-1 : ℂ) ^ ((u 2).1 + (v 2).1)) * A3 (prefixFlip 3 u v) (prefixFlip 3 v u) :=
    phiAt5_prefixFlip 2 A3 u v
  have s3 : A3 (prefixFlip 3 u v) (prefixFlip 3 v u) =
      ((-1 : ℂ) ^ ((u 3).1 + (v 3).1)) * A4 (prefixFlip 4 u v) (prefixFlip 4 v u) :=
    phiAt5_prefixFlip 3 A4 u v
  have s4 : A4 (prefixFlip 4 u v) (prefixFlip 4 v u) =
      ((-1 : ℂ) ^ ((u 4).1 + (v 4).1)) * A (prefixFlip 5 u v) (prefixFlip 5 v u) :=
    phiAt5_prefixFlip 4 A u v
  have hstart : phi5 A u v = phiAt5 0 A1 (prefixFlip 0 u v) (prefixFlip 0 v u) := by
    rw [h0u, h0v]; rfl
  rw [hstart, s0, s1, s2, s3, s4, h5u, h5v]
  have hwt : wt5 u + wt5 v =
      ((u 0).1 + (v 0).1) + ((u 1).1 + (v 1).1) + ((u 2).1 + (v 2).1) +
        ((u 3).1 + (v 3).1) + ((u 4).1 + (v 4).1) := by
    simp only [wt5, Fin.sum_univ_five]; omega
  rw [hwt]
  simp only [pow_add]
  ring

private lemma phi5_mul (A B : Matrix (Config 5 2) (Config 5 2) ℂ) :
    phi5 (A * B) = phi5 B * phi5 A := by
  ext u v
  rw [phi5_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hsum : (∑ z : Config 5 2, phi5 B u z * phi5 A z v) =
      ∑ z : Config 5 2, ((-1 : ℂ) ^ (wt5 u + wt5 v)) * (A (flipAll5 v) (flipAll5 z) * B (flipAll5 z) (flipAll5 u)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [phi5_apply, phi5_apply]
    have hsq : ((-1 : ℂ) ^ (wt5 z)) * ((-1 : ℂ) ^ (wt5 z)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [pow_add]
    linear_combination ((-1 : ℂ) ^ wt5 u) * ((-1 : ℂ) ^ wt5 v) * A (flipAll5 v) (flipAll5 z) * B (flipAll5 z) (flipAll5 u) * hsq
  rw [hsum, ← Finset.mul_sum]
  congr 1
  exact (flipAll5Equiv.sum_comp (fun w => A (flipAll5 v) w * B w (flipAll5 u))).symm

/-! ### Reshape `32 × 4` Amplitude Matrix `psiMat` and 3-Party Marginal Permutations -/

private def psiMat (ψ : StateVector 7 2) : Matrix (Config 5 2) (Config 2 2) ℂ :=
  fun u t => ψ (combineFirst (n := 7) (d := 2) 5 (by decide) u t)

private noncomputable def matQ (ψ : StateVector 7 2) : Matrix (Config 5 2) (Config 5 2) ℂ :=
  fun u v => 4 * ∑ t : Config 2 2, psiMat ψ u t * star (psiMat ψ v t)

private lemma three_marginal_entry {ψ : StateVector 7 2} (hAME : IsAME ψ)
    (π : Equiv.Perm (Fin 7)) (a b : Config 3 2) :
    (∑ z : Config 4 2,
      ψ (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) a z)) *
        star (ψ (permuteConfig π (combineFirst (n := 7) (d := 2) 3 (by decide) b z)))) =
      if a = b then (1 / 8 : ℂ) else 0 := by
  have h := congrArg (fun M => M a b) (hAME.2 π)
  dsimp only [Nat.reduceDiv, Nat.reduceSub, reducedDensityFirst, permuteState_apply] at h
  rw [h]
  by_cases hab : a = b
  · subst hab; simp [maximallyMixed]
  · simp [maximallyMixed, hab]

private def permTail : Equiv.Perm (Fin 7) where
  toFun := ![3, 4, 5, 6, 2, 0, 1]
  invFun := ![5, 6, 4, 0, 1, 2, 3]
  left_inv k := by fin_cases k <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def split5Equiv : (Config 4 2 × Fin 2) ≃ Config 5 2 where
  toFun p := fun k => if hk : k.1 < 4 then p.1 ⟨k.1, hk⟩ else p.2
  invFun u := (fun r => u ⟨r.1, by omega⟩, u 4)
  left_inv p := by
    rcases p with ⟨z, b⟩
    ext r
    · simp [r.2]
    · simp
  right_inv u := by
    funext k; fin_cases k <;> rfl

private lemma permTail_combine (t : Config 2 2) (b : Fin 2) (z : Config 4 2) :
    permuteConfig permTail
      (combineFirst (n := 7) (d := 2) 3 (by decide) ![t 0, t 1, b] z) =
      combineFirst (n := 7) (d := 2) 5 (by decide) (split5Equiv (z, b)) t := by
  funext k; fin_cases k <;> rfl

private lemma psiMat_orth {ψ : StateVector 7 2} (hAME : IsAME ψ) (t1 t2 : Config 2 2) :
    (∑ u : Config 5 2, psiMat ψ u t1 * star (psiMat ψ u t2)) =
      if t1 = t2 then (1 / 4 : ℂ) else 0 := by
  rw [← split5Equiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
  have h0 := three_marginal_entry hAME permTail ![t1 0, t1 1, 0] ![t2 0, t2 1, 0]
  have h1 := three_marginal_entry hAME permTail ![t1 0, t1 1, 1] ![t2 0, t2 1, 1]
  simp only [permTail_combine] at h0 h1
  have h0' : (∑ x : Config 4 2, psiMat ψ (split5Equiv (x, 0)) t1 * star (psiMat ψ (split5Equiv (x, 0)) t2)) = if (![t1 0, t1 1, 0] : Config 3 2) = ![t2 0, t2 1, 0] then (1 / 8 : ℂ) else 0 := h0
  have h1' : (∑ x : Config 4 2, psiMat ψ (split5Equiv (x, 1)) t1 * star (psiMat ψ (split5Equiv (x, 1)) t2)) = if (![t1 0, t1 1, 1] : Config 3 2) = ![t2 0, t2 1, 1] then (1 / 8 : ℂ) else 0 := h1
  rw [h0', h1']
  by_cases ht : t1 = t2
  · subst ht; simp; norm_num
  · have hne0 : (![t1 0, t1 1, (0 : Fin 2)] : Config 3 2) ≠ ![t2 0, t2 1, 0] := by
      intro h; apply ht; funext r; fin_cases r
      · exact congrArg (fun f => f 0) h
      · exact congrArg (fun f => f 1) h
    have hne1 : (![t1 0, t1 1, (1 : Fin 2)] : Config 3 2) ≠ ![t2 0, t2 1, 1] := by
      intro h; apply ht; funext r; fin_cases r
      · exact congrArg (fun f => f 0) h
      · exact congrArg (fun f => f 1) h
    simp [ht, hne0, hne1]

private lemma psiMat_orth_star {ψ : StateVector 7 2} (hAME : IsAME ψ) (t1 t2 : Config 2 2) :
    (∑ u : Config 5 2, star (psiMat ψ u t1) * psiMat ψ u t2) =
      if t1 = t2 then (1 / 4 : ℂ) else 0 := by
  have h := congrArg star (psiMat_orth hAME t1 t2)
  simp only [star_sum, star_mul, star_star] at h
  have hcomm : (∑ x : Config 5 2, psiMat ψ x t2 * star (psiMat ψ x t1)) =
      ∑ u : Config 5 2, star (psiMat ψ u t1) * psiMat ψ u t2 :=
    Finset.sum_congr rfl fun u _ => mul_comm _ _
  rw [← hcomm, h]
  by_cases ht : t1 = t2 <;> simp [ht]

private lemma matQ_mul_psiMat {ψ : StateVector 7 2} (hAME : IsAME ψ) :
    matQ ψ * psiMat ψ = psiMat ψ := by
  ext u t0
  rw [Matrix.mul_apply]
  have h1 : (∑ v : Config 5 2, matQ ψ u v * psiMat ψ v t0) =
      4 * ∑ t : Config 2 2, psiMat ψ u t * (∑ v : Config 5 2, star (psiMat ψ v t) * psiMat ψ v t0) := by
    calc ∑ v : Config 5 2, matQ ψ u v * psiMat ψ v t0
        = ∑ v : Config 5 2, ∑ t : Config 2 2, 4 * (psiMat ψ u t * (star (psiMat ψ v t) * psiMat ψ v t0)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            change (4 * ∑ t : Config 2 2, psiMat ψ u t * star (psiMat ψ v t)) * psiMat ψ v t0 = _
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Config 2 2, ∑ v : Config 5 2, 4 * (psiMat ψ u t * (star (psiMat ψ v t) * psiMat ψ v t0)) :=
            Finset.sum_comm
      _ = 4 * ∑ t : Config 2 2, psiMat ψ u t * (∑ v : Config 5 2, star (psiMat ψ v t) * psiMat ψ v t0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [h1]
  simp_rw [psiMat_orth_star hAME _ t0]
  rw [Finset.sum_eq_single t0]
  · simp; ring
  · intro t _ hne; simp [hne]
  · simp

private lemma matQ_idem {ψ : StateVector 7 2} (hAME : IsAME ψ) :
    matQ ψ * matQ ψ = matQ ψ := by
  ext u w
  rw [Matrix.mul_apply]
  have h1 : (∑ v : Config 5 2, matQ ψ u v * matQ ψ v w) =
      4 * ∑ t : Config 2 2, (matQ ψ * psiMat ψ) u t * star (psiMat ψ w t) := by
    calc ∑ v : Config 5 2, matQ ψ u v * matQ ψ v w
        = ∑ v : Config 5 2, ∑ t : Config 2 2, 4 * ((matQ ψ u v * psiMat ψ v t) * star (psiMat ψ w t)) := by
            refine Finset.sum_congr rfl fun v _ => ?_
            change matQ ψ u v * (4 * ∑ t : Config 2 2, psiMat ψ v t * star (psiMat ψ w t)) = _
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Config 2 2, ∑ v : Config 5 2, 4 * ((matQ ψ u v * psiMat ψ v t) * star (psiMat ψ w t)) :=
            Finset.sum_comm
      _ = 4 * ∑ t : Config 2 2, (matQ ψ * psiMat ψ) u t * star (psiMat ψ w t) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.mul_apply]
  rw [h1, matQ_mul_psiMat hAME]; rfl

/-! ### Single-Qubit Trace `Q_j = traceAt5 j (matQ ψ)` and Double-Trace Reduction -/

private def permDrop1 (j : Fin 5) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective
    (fun k : Fin 7 =>
      if hk : k.1 < 5 then
        if hkj : k.1 = j.1 then 0
        else if hlt : k.1 < j.1 then ⟨3 + k.1, by have := j.2; omega⟩
        else ⟨3 + (k.1 - 1), by omega⟩
      else if k.1 = 5 then 1 else 2)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro a b hab
      fin_cases j <;> fin_cases a <;> fin_cases b <;>
        revert hab <;> decide)

private lemma permDrop1_spec (j : Fin 5) (u : Config 5 2) (b : Fin 2) (t : Config 2 2) :
    combineFirst (n := 7) (d := 2) 5 (by decide) (setBit5 j b u) t =
      permuteConfig (permDrop1 j)
        (combineFirst (n := 7) (d := 2) 3 (by decide) ![b, t 0, t 1]
          (fun r : Fin 4 => u (j.succAbove r))) := by
  funext k; fin_cases j <;> fin_cases k <;> rfl

private def split4Equiv (j : Fin 5) : (Config 4 2 × Fin 2) ≃ Config 5 2 where
  toFun p := setBit5 j p.2 (fun k =>
    if hk : k.1 = j.1 then 0
    else if hlt : k.1 < j.1 then p.1 ⟨k.1, by have := j.2; omega⟩
    else p.1 ⟨k.1 - 1, by have := k.2; omega⟩)
  invFun u := (fun r => u (j.succAbove r), u j)
  left_inv := by
    rintro ⟨z, b0⟩
    ext r
    · fin_cases j <;> fin_cases r <;> rfl
    · fin_cases j <;> rfl
  right_inv := by
    intro u; funext k; fin_cases j <;> fin_cases k <;> rfl

private lemma setBit5_split4Equiv (j : Fin 5) (z : Config 4 2) (b b' : Fin 2) :
    setBit5 j b (split4Equiv j (z, b')) = split4Equiv j (z, b) := by
  funext k; by_cases hk : k = j <;> simp [split4Equiv, setBit5, hk]

private lemma succAbove_split4Equiv (j : Fin 5) (z : Config 4 2) (b : Fin 2) :
    (fun r : Fin 4 => (split4Equiv j (z, b)) (j.succAbove r)) = z :=
  congrArg Prod.fst ((split4Equiv j).left_inv (z, b))

private lemma traceAt5_matQ_mul_psiMat {ψ : StateVector 7 2} (hAME : IsAME ψ) (j : Fin 5) :
    traceAt5 j (matQ ψ) * psiMat ψ = ((1 / 2 : ℂ)) • psiMat ψ := by
  ext u t0
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← (split4Equiv j).sum_comp, Fintype.sum_prod_type]
  have hfilter : ∀ z : Config 4 2,
      (∑ b' : Fin 2, traceAt5 j (matQ ψ) u (split4Equiv j (z, b')) * psiMat ψ (split4Equiv j (z, b')) t0) =
        (4 * ∑ b : Fin 2, ∑ t : Config 2 2,
          psiMat ψ (setBit5 j b u) t *
            (star (psiMat ψ (split4Equiv j (z, b)) t) * psiMat ψ (split4Equiv j (z, u j)) t0)) := by
    intro z
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have h0j : (split4Equiv j (z, 0)) j = 0 := congrArg Prod.snd ((split4Equiv j).left_inv (z, 0))
    have h1j : (split4Equiv j (z, 1)) j = 1 := congrArg Prod.snd ((split4Equiv j).left_inv (z, 1))
    dsimp [traceAt5, matQ]
    rw [h0j, h1j, setBit5_split4Equiv, setBit5_split4Equiv, setBit5_split4Equiv, setBit5_split4Equiv]
    rcases (by have := (u j).2; omega : (u j).1 = 0 ∨ (u j).1 = 1) with huj | huj
    · have hu0 : u j = 0 := Fin.ext huj
      rw [hu0, if_pos rfl, if_neg (by decide : ¬(0 : Fin 2) = 1)]
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, zero_mul, add_zero]
      rw [add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => by ring) (Finset.sum_congr rfl fun t _ => by ring)
    · have hu1 : u j = 1 := Fin.ext huj
      rw [hu1, if_neg (by decide : ¬(1 : Fin 2) = 0), if_pos rfl]
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, zero_mul, zero_add]
      rw [add_mul, mul_add, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => by ring) (Finset.sum_congr rfl fun t _ => by ring)
  simp_rw [hfilter, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have dinner : ∀ b : Fin 2,
      (∑ x : Config 4 2, ∑ t : Config 2 2,
        psiMat ψ (setBit5 j b u) t *
          (star (psiMat ψ (split4Equiv j (x, b)) t) * psiMat ψ (split4Equiv j (x, u j)) t0)) =
      ∑ t : Config 2 2, psiMat ψ (setBit5 j b u) t *
        (∑ z : Config 4 2,
          star (psiMat ψ (split4Equiv j (z, b)) t) * psiMat ψ (split4Equiv j (z, u j)) t0) := by
    intro b
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  simp_rw [dinner]
  have horth3 : ∀ (b : Fin 2) (t : Config 2 2),
      (∑ z : Config 4 2,
        star (psiMat ψ (split4Equiv j (z, b)) t) * psiMat ψ (split4Equiv j (z, u j)) t0) =
      if b = u j ∧ t = t0 then (1 / 8 : ℂ) else 0 := by
    intro b t
    have hm := congrArg star
      (three_marginal_entry hAME (permDrop1 j) ![b, t 0, t 1] ![u j, t0 0, t0 1])
    simp only [star_sum, star_mul, star_star] at hm
    have hm' : (∑ z : Config 4 2,
        star (psiMat ψ (split4Equiv j (z, b)) t) * psiMat ψ (split4Equiv j (z, u j)) t0) =
      star (if (![b, t 0, t 1] : Config 3 2) = ![u j, t0 0, t0 1] then (1 / 8 : ℂ) else 0) := by
      rw [← hm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have h1 := permDrop1_spec j (split4Equiv j (z, b)) b t
      have h2 := permDrop1_spec j (split4Equiv j (z, u j)) (u j) t0
      rw [setBit5_split4Equiv, succAbove_split4Equiv] at h1 h2
      dsimp [psiMat]
      rw [h1, h2, mul_comm]
    rw [hm']
    have heq3 : ((![b, t 0, t 1] : Config 3 2) = ![u j, t0 0, t0 1]) ↔ (b = u j ∧ t = t0) := by
      constructor
      · intro h
        refine ⟨congrArg (fun f => f 0) h, funext fun r => ?_⟩
        fin_cases r
        · exact congrArg (fun f => f 1) h
        · exact congrArg (fun f => f 2) h
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [heq3]
    by_cases hc : b = u j ∧ t = t0 <;> simp [hc]
  simp_rw [horth3]
  rw [Finset.sum_eq_single (u j)]
  · rw [Finset.sum_eq_single t0]
    · have hself : setBit5 j (u j) u = u := by funext k; by_cases hk : k = j <;> simp [setBit5, hk]
      simp [hself]; ring
    · intro t _ hne; simp [hne]
    · simp
  · intro b _ hne
    rw [Finset.sum_eq_zero]
    intro t _; simp [hne]
  · simp

/-! ### Double-Trace `traceAt5 i (traceAt5 j (matQ ψ)) = (1 / 2) • 1` for `i < j` -/

private def permKeep3 (i j : Fin 5) (hij : i.1 < j.1) : Equiv.Perm (Fin 7) :=
  Equiv.ofBijective
    (fun k : Fin 7 =>
      if hk : k.1 < 5 then
        if hki : k.1 = i.1 then 3
        else if hkj : k.1 = j.1 then 4
        else if h1 : k.1 < i.1 then ⟨k.1, by have := i.2; omega⟩
        else if h2 : k.1 < j.1 then ⟨k.1 - 1, by have := j.2; omega⟩
        else ⟨k.1 - 2, by omega⟩
      else if k.1 = 5 then 5 else 6)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, rfl⟩
      intro a b hab
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        fin_cases a <;> fin_cases b <;> revert hab <;> decide)

private def keep3Vec (i j : Fin 5) (u : Config 5 2) : Config 3 2 :=
  fun r =>
    if h1 : r.1 < i.1 then u ⟨r.1, by have := i.2; omega⟩
    else if h2 : r.1 + 1 < j.1 then u ⟨r.1 + 1, by have := j.2; omega⟩
    else u ⟨r.1 + 2, by have := r.2; omega⟩

private lemma permKeep3_spec (i j : Fin 5) (hij : i.1 < j.1)
    (u : Config 5 2) (bi bj : Fin 2) (t : Config 2 2) :
    combineFirst (n := 7) (d := 2) 5 (by decide) (setBit5 j bj (setBit5 i bi u)) t =
      permuteConfig (permKeep3 i j hij)
        (combineFirst (n := 7) (d := 2) 3 (by decide) (keep3Vec i j u) ![bi, bj, t 0, t 1]) := by
  funext k; fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases k <;> rfl

private lemma keep3Vec_eq_iff (i j : Fin 5) (hij : i.1 < j.1) (u v : Config 5 2)
    (hui : u i = v i) (huj : u j = v j) :
    keep3Vec i j u = keep3Vec i j v ↔ u = v := by
  constructor
  · intro h
    have h0 := congrArg (fun f => f 0) h
    have h1 := congrArg (fun f => f 1) h
    have h2 := congrArg (fun f => f 2) h
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (dsimp [keep3Vec] at h0 h1 h2; funext k; fin_cases k <;> assumption)
  · rintro rfl; rfl

private def quad4Equiv : (Fin 2 × Fin 2 × Config 2 2) ≃ Config 4 2 where
  toFun p := ![p.1, p.2.1, p.2.2 0, p.2.2 1]
  invFun z := (z 0, z 1, ![z 2, z 3])
  left_inv := by
    rintro ⟨a, b, t⟩
    have ht : (![t 0, t 1] : Config 2 2) = t := by funext r; fin_cases r <;> rfl
    simp [ht]
  right_inv z := by funext r; fin_cases r <;> rfl

private lemma traceAt5_traceAt5_matQ {ψ : StateVector 7 2} (hAME : IsAME ψ)
    (i j : Fin 5) (hij : i.1 < j.1) :
    traceAt5 i (traceAt5 j (matQ ψ)) = ((1 / 2 : ℂ)) • 1 := by
  have hij_ne : i ≠ j := fun h => by subst h; omega
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul]
  dsimp [traceAt5]
  by_cases hui : u i = v i
  · rw [if_pos hui]
    have hset_j : ∀ b : Fin 2, (setBit5 i b u) j = u j ∧ (setBit5 i b v) j = v j := by
      intro b; simp [setBit5, hij_ne.symm]
    rw [(hset_j 0).1, (hset_j 0).2, (hset_j 1).1, (hset_j 1).2]
    by_cases huj : u j = v j
    · rw [if_pos huj, if_pos huj]
      have hsum4 : matQ ψ (setBit5 j 0 (setBit5 i 0 u)) (setBit5 j 0 (setBit5 i 0 v)) +
          matQ ψ (setBit5 j 1 (setBit5 i 0 u)) (setBit5 j 1 (setBit5 i 0 v)) +
          (matQ ψ (setBit5 j 0 (setBit5 i 1 u)) (setBit5 j 0 (setBit5 i 1 v)) +
            matQ ψ (setBit5 j 1 (setBit5 i 1 u)) (setBit5 j 1 (setBit5 i 1 v))) =
          4 * ∑ z : Config 4 2,
            ψ (permuteConfig (permKeep3 i j hij) (combineFirst 3 (by decide) (keep3Vec i j u) z)) *
              star (ψ (permuteConfig (permKeep3 i j hij) (combineFirst 3 (by decide) (keep3Vec i j v) z))) := by
        rw [← quad4Equiv.sum_comp, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, quad4Equiv, Equiv.coe_fn_mk, ← permKeep3_spec i j hij]
        dsimp [matQ, psiMat]
        ring
      rw [hsum4, three_marginal_entry hAME (permKeep3 i j hij)]
      simp only [keep3Vec_eq_iff i j hij u v hui huj]
      by_cases huv : u = v
      · subst huv; simp; norm_num
      · simp [huv]
    · have huv : u ≠ v := fun h => huj (congrArg (fun f => f j) h)
      simp [huj, huv]
  · have huv : u ≠ v := fun h => hui (congrArg (fun f => f i) h)
    simp [hui, huv]

private lemma phiAt5_traceAt5_lt {ψ : StateVector 7 2} (hAME : IsAME ψ)
    (i j : Fin 5) (hij : i.1 < j.1) :
    phiAt5 i (traceAt5 j (matQ ψ)) = ((1 / 2 : ℂ)) • 1 - traceAt5 j (matQ ψ) := by
  rw [phiAt5, traceAt5_traceAt5_matQ hAME i j hij]

private lemma phi5_matQ_eq {ψ : StateVector 7 2} (hAME : IsAME ψ) :
    phi5 (matQ ψ) =
      -(1 : Matrix (Config 5 2) (Config 5 2) ℂ) +
        traceAt5 0 (matQ ψ) + traceAt5 1 (matQ ψ) + traceAt5 2 (matQ ψ) +
        traceAt5 3 (matQ ψ) + traceAt5 4 (matQ ψ) - matQ ψ := by
  dsimp [phi5]
  have h4 : phiAt5 4 (matQ ψ) = traceAt5 4 (matQ ψ) - matQ ψ := rfl
  rw [h4,
    phiAt5_sub 3, phiAt5_traceAt5_lt hAME 3 4 (by decide),
    show phiAt5 3 (matQ ψ) = traceAt5 3 (matQ ψ) - matQ ψ from rfl]
  simp only [phiAt5_sub, phiAt5_add, phiAt5_smul, phiAt5_one,
    phiAt5_traceAt5_lt hAME 2 4 (by decide), phiAt5_traceAt5_lt hAME 2 3 (by decide),
    show phiAt5 2 (matQ ψ) = traceAt5 2 (matQ ψ) - matQ ψ from rfl]
  simp only [phiAt5_sub, phiAt5_add, phiAt5_smul, phiAt5_one,
    phiAt5_traceAt5_lt hAME 1 4 (by decide), phiAt5_traceAt5_lt hAME 1 3 (by decide),
    phiAt5_traceAt5_lt hAME 1 2 (by decide),
    show phiAt5 1 (matQ ψ) = traceAt5 1 (matQ ψ) - matQ ψ from rfl]
  simp only [phiAt5_sub, phiAt5_add, phiAt5_smul, phiAt5_one,
    phiAt5_traceAt5_lt hAME 0 4 (by decide), phiAt5_traceAt5_lt hAME 0 3 (by decide),
    phiAt5_traceAt5_lt hAME 0 2 (by decide), phiAt5_traceAt5_lt hAME 0 1 (by decide),
    show phiAt5 0 (matQ ψ) = traceAt5 0 (matQ ψ) - matQ ψ from rfl]
  ext u v
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]
  ring

/-- Huber--Gühne--Siewert (2017): no absolutely maximally entangled state of seven qubits exists. -/
theorem ame_7_2_not_exists : ¬ ExistsAME 7 2 := by
  rintro ⟨ψ, hAME⟩
  let E := phi5 (matQ ψ)
  have hE_idem : E * E = E := by
    dsimp [E]
    rw [← phi5_mul, matQ_idem hAME]
  have hE_act : E * psiMat ψ = ((1 / 2 : ℂ)) • psiMat ψ := by
    dsimp [E]
    rw [phi5_matQ_eq hAME]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul,
      traceAt5_matQ_mul_psiMat hAME, matQ_mul_psiMat hAME]
    ext u t
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply]
    ring
  have hE2_act : (E * E) * psiMat ψ = ((1 / 4 : ℂ)) • psiMat ψ := by
    rw [Matrix.mul_assoc, hE_act, Matrix.mul_smul, hE_act, smul_smul]
    norm_num
  rw [hE_idem, hE_act] at hE2_act
  have hpsiMat_zero : psiMat ψ = 0 := by
    ext u t
    have hentry := congrArg (fun M => M u t) hE2_act
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hentry ⊢
    linear_combination 4 * hentry
  have hpsi_zero : ψ = 0 := by
    funext w
    let u : Config 5 2 := fun k => w ⟨k.1, by omega⟩
    let t : Config 2 2 := fun r => w ⟨5 + r.1, by omega⟩
    have hw : combineFirst (n := 7) (d := 2) 5 (by decide) u t = w := by
      funext i; fin_cases i <;> rfl
    rw [← hw]
    exact congrArg (fun M => M u t) hpsiMat_zero
  have hnorm1 : ∑ x : Config 7 2, ψ x * star (ψ x) = 1 := hAME.1
  rw [hpsi_zero] at hnorm1
  simp at hnorm1

#print axioms ame_7_2_not_exists

end OpenQuantumProblem35SevenQubitNoGo
end
