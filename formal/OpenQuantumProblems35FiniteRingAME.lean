-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

noncomputable section
namespace OpenQuantumProblem35

abbrev Config (n d : ℕ) := Fin n → Fin d

abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

instance {n d : ℕ} :
    CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, by
        have him : m ≤ i.1 := Nat.le_of_not_gt hi
        omega⟩

noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

private lemma isNormalized_iff_norm_sq_eq_one_aux {n d : ℕ} (ψ : StateVector n d) :
    IsNormalized ψ ↔ ‖ψ‖ ^ 2 = 1 := by
  constructor
  · intro h
    rw [IsNormalized] at h
    rw [h]
    norm_num
  · intro h
    rw [IsNormalized]
    have hsq : ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hnorm | hnorm
    · exact hnorm
    · have hnonneg : 0 ≤ ‖ψ‖ := norm_nonneg ψ
      linarith

private def splitConfigEquiv {n d m : ℕ} (hm : m ≤ n) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst m hm p.1 p.2
  invFun w := (fun i => w ⟨i.1, lt_of_lt_of_le i.2 hm⟩, fun j => w ⟨m + j.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨x, z⟩
    ext i
    · simp [combineFirst, i.2]
    · have hnot : ¬ m + i.1 < m := by omega
      simp [combineFirst, hnot]
  right_inv w := by
    funext i
    by_cases hi : i.1 < m
    · simp [combineFirst, hi]
    · simp only [combineFirst, hi, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega

private lemma isNormalized_of_hasMaximallyMixedFirstReduction
    {n d m : ℕ} (hd : 1 ≤ d) (hm : m ≤ n) {ψ : StateVector n d}
    (hred : HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ) :
    IsNormalized ψ := by
  rw [isNormalized_iff_norm_sq_eq_one_aux]
  have hdiag : ∀ x : Config m d,
      (∑ z : Config (n - m) d, ‖ψ (combineFirst m hm x z)‖ ^ 2) =
        (Fintype.card (Config m d) : ℝ)⁻¹ := by
    intro x
    have hentry := congrArg (fun M : Matrix (Config m d) (Config m d) ℂ => (M x x).re) hred
    have hre_lhs :
        (reducedDensityFirst m hm ψ x x).re =
          ∑ z : Config (n - m) d, ‖ψ (combineFirst m hm x z)‖ ^ 2 := by
      simp only [reducedDensityFirst, Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hmul : ψ (combineFirst m hm x z) * star (ψ (combineFirst m hm x z)) =
          ((‖ψ (combineFirst m hm x z)‖ ^ 2 : ℝ) : ℂ) := by
        simpa [RCLike.star_def] using RCLike.mul_conj (ψ (combineFirst m hm x z))
      rw [hmul, Complex.ofReal_re]
    have hre_rhs : (maximallyMixed m d x x).re = (Fintype.card (Config m d) : ℝ)⁻¹ := by
      have h1 : maximallyMixed m d x x = ((Fintype.card (Config m d) : ℂ)⁻¹) := by
        simp [maximallyMixed]
      have h2 : ((Fintype.card (Config m d) : ℂ)⁻¹) =
          (((Fintype.card (Config m d) : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [h1, h2, Complex.ofReal_re]
    linarith
  have hsum : ‖ψ‖ ^ 2 = ∑ x : Config m d, ∑ z : Config (n - m) d, ‖ψ (combineFirst m hm x z)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [← (splitConfigEquiv (d := d) hm).sum_comp (fun w => ‖ψ w‖ ^ 2)]
    exact Fintype.sum_prod_type _
  rw [hsum, Finset.sum_congr rfl (fun x _ => hdiag x), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have hcard_pos : 0 < Fintype.card (Config m d) := by
    have hpow : 0 < d ^ m := pow_pos (by omega) m
    simpa [Config] using hpow
  have hne : (Fintype.card (Config m d) : ℝ) ≠ 0 := by exact_mod_cast hcard_pos.ne'
  exact mul_inv_cancel₀ hne

private lemma maximallyMixed_apply_aux {m d : ℕ} (x y : Config m d) :
    maximallyMixed m d x y =
      if x = y then ((Fintype.card (Config m d) : ℂ)⁻¹) else 0 := by
  by_cases h : x = y
  · subst h; simp [maximallyMixed]
  · simp [maximallyMixed, h]

private lemma isAME_of_int_weight {n d : ℕ} (hd : 1 ≤ d) (s : Config n d → ℤ)
    (c : ℝ) (K : ℤ)
    (hc : (c : ℂ) * (c : ℂ) * (K : ℂ) = ((Fintype.card (Config (n / 2) d) : ℂ)⁻¹))
    (hcorr : ∀ (π : Equiv.Perm (Fin n)) (x y : Config (n / 2) d),
      (∑ z : Config (n - n / 2) d,
        s (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
          s (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z))) =
        if x = y then K else 0) :
    IsAME (mkStateVector fun w => (s w : ℂ) * (c : ℂ)) := by
  let ψ : StateVector n d := mkStateVector fun w => (s w : ℂ) * (c : ℂ)
  have hperm : ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ) := by
    intro π
    rw [HasMaximallyMixedFirstReduction]
    ext x y
    rw [maximallyMixed_apply_aux, reducedDensityFirst]
    have hterm : ∀ z : Config (n - n / 2) d,
        permuteState π ψ (combineFirst (n / 2) (Nat.div_le_self n 2) x z) *
          star (permuteState π ψ (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) =
        ((c : ℂ) * (c : ℂ)) *
          ((s (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) x z)) *
            s (permuteConfig π (combineFirst (n / 2) (Nat.div_le_self n 2) y z)) : ℤ) : ℂ) := by
      intro z
      change ((s _ : ℂ) * (c : ℂ)) * star ((s _ : ℂ) * (c : ℂ)) = _
      simp only [star_mul', Complex.star_def, map_intCast, Complex.conj_ofReal, Int.cast_mul]
      ring
    rw [Finset.sum_congr rfl (fun z _ => hterm z), ← Finset.mul_sum, ← Int.cast_sum, hcorr π x y]
    by_cases hxy : x = y
    · simp [hxy, hc]
    · simp [hxy]
  refine ⟨?_, hperm⟩
  have hid : permuteState (Equiv.refl (Fin n)) ψ = ψ := by ext w; rfl
  have h0 := hperm (Equiv.refl (Fin n))
  rw [hid] at h0
  exact isNormalized_of_hasMaximallyMixedFirstReduction hd (Nat.div_le_self n 2) h0

/- ## 1. AME(4, 3): 9-term rational +1/3 orthogonal Latin square witness -/

private def mds43Weight (w : Config 4 3) : ℤ :=
  if ((w 0).1 + (w 1).1) % 3 = (w 2).1 ∧ ((w 0).1 + 2 * (w 1).1) % 3 = (w 3).1 then 1 else 0

private def mds43Solve (i0 i1 : Fin 4) (a b : Fin 3) : Config 4 3 :=
  let x0 : ℕ := a.1
  let x1 : ℕ := b.1
  match i0.1, i1.1 with
  | 0, 1 => ![a, b, ⟨(x0 + x1) % 3, by omega⟩, ⟨(x0 + 2 * x1) % 3, by omega⟩]
  | 1, 0 => ![b, a, ⟨(x1 + x0) % 3, by omega⟩, ⟨(x1 + 2 * x0) % 3, by omega⟩]
  | 0, 2 => ![a, ⟨(x1 + 3 - x0) % 3, by omega⟩, b, ⟨(2 * x1 + 3 - x0) % 3, by omega⟩]
  | 2, 0 => ![b, ⟨(x0 + 3 - x1) % 3, by omega⟩, a, ⟨(2 * x0 + 3 - x1) % 3, by omega⟩]
  | 0, 3 => ![a, ⟨2 * (x1 + 3 - x0) % 3, by omega⟩, ⟨(x0 + 2 * (x1 + 3 - x0)) % 3, by omega⟩, b]
  | 3, 0 => ![b, ⟨2 * (x0 + 3 - x1) % 3, by omega⟩, ⟨(x1 + 2 * (x0 + 3 - x1)) % 3, by omega⟩, a]
  | 1, 2 => ![⟨(x1 + 3 - x0) % 3, by omega⟩, a, b, ⟨(x1 + x0) % 3, by omega⟩]
  | 2, 1 => ![⟨(x0 + 3 - x1) % 3, by omega⟩, b, a, ⟨(x0 + x1) % 3, by omega⟩]
  | 1, 3 => ![⟨(x1 + 6 - 2 * x0) % 3, by omega⟩, a, ⟨(x1 + 3 - x0) % 3, by omega⟩, b]
  | 3, 1 => ![⟨(x0 + 6 - 2 * x1) % 3, by omega⟩, b, ⟨(x0 + 3 - x1) % 3, by omega⟩, a]
  | 2, 3 => ![⟨(2 * x0 + 3 - x1) % 3, by omega⟩, ⟨(x1 + 3 - x0) % 3, by omega⟩, a, b]
  | 3, 2 => ![⟨(2 * x1 + 3 - x0) % 3, by omega⟩, ⟨(x0 + 3 - x1) % 3, by omega⟩, b, a]
  | _, _ => ![0, 0, 0, 0]

private lemma mds43_unique (u v : Config 4 3)
    (hu : mds43Weight u = 1) (hv : mds43Weight v = 1)
    (i0 i1 : Fin 4) (hne : i0 ≠ i1) (h0 : u i0 = v i0) (h1 : u i1 = v i1) : u = v := by
  simp only [mds43Weight, ite_eq_left_iff, zero_ne_one, imp_false, Classical.not_not] at hu hv
  have hu0 := (u 0).2; have hu1 := (u 1).2; have hu2 := (u 2).2; have hu3 := (u 3).2
  have hv0 := (v 0).2; have hv1 := (v 1).2; have hv2 := (v 2).2; have hv3 := (v 3).2
  have h0v : (u i0).1 = (v i0).1 := congrArg Fin.val h0
  have h1v : (u i1).1 = (v i1).1 := congrArg Fin.val h1
  have hall : (u 0).1 = (v 0).1 ∧ (u 1).1 = (v 1).1 ∧ (u 2).1 = (v 2).1 ∧ (u 3).1 = (v 3).1 := by
    fin_cases i0 <;> fin_cases i1
    all_goals try exact (hne rfl).elim
    all_goals
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] at h0v h1v
      omega
  funext j
  fin_cases j <;> ext <;> simp [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2]

private lemma mds43Solve_spec : ∀ (i0 i1 : Fin 4), i0 ≠ i1 → ∀ (a b : Fin 3),
    mds43Solve i0 i1 a b i0 = a ∧
      mds43Solve i0 i1 a b i1 = b ∧
      mds43Weight (mds43Solve i0 i1 a b) = 1 := by
  decide

theorem ame_4_3_exists : ExistsAME 4 3 := by
  refine ⟨mkStateVector fun w => (mds43Weight w : ℂ) * ((1 / 3 : ℝ) : ℂ), ?_⟩
  apply isAME_of_int_weight (n := 4) (d := 3) (by decide) mds43Weight (1 / 3 : ℝ) 1
  · simp [Config]; norm_num
  · intro π x y
    dsimp only [Nat.reduceDiv, Nat.reduceSub] at x y ⊢
    let σ := π.symm
    have hne01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
    have hne23 : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
    let wx := mds43Solve (σ 0) (σ 1) (x 0) (x 1)
    let zx : Config 2 3 := ![wx (σ 2), wx (σ 3)]
    have hsx := mds43Solve_spec (σ 0) (σ 1) hne01 (x 0) (x 1)
    have hx_iff : ∀ z : Config 2 3,
        mds43Weight (permuteConfig π (combineFirst 2 (by decide) x z)) = 1 ↔ z = zx := by
      intro z
      constructor
      · intro hw
        let u := permuteConfig π (combineFirst 2 (by decide) x z)
        have hu0 : u (σ 0) = wx (σ 0) := by
          have h1 : u (σ 0) = x 0 := by simp [u, permuteConfig, σ, combineFirst]
          exact h1.trans hsx.1.symm
        have hu1 : u (σ 1) = wx (σ 1) := by
          have h1 : u (σ 1) = x 1 := by simp [u, permuteConfig, σ, combineFirst]
          exact h1.trans hsx.2.1.symm
        have heq : u = wx := mds43_unique u wx hw hsx.2.2 (σ 0) (σ 1) hne01 hu0 hu1
        funext r
        fin_cases r
        · have := congrArg (fun f => f (σ 2)) heq
          simpa [u, permuteConfig, σ, combineFirst, zx] using this
        · have := congrArg (fun f => f (σ 3)) heq
          simpa [u, permuteConfig, σ, combineFirst, zx] using this
      · rintro rfl
        have hps : ∀ t : Fin 4,
            permuteConfig π (combineFirst 2 (by decide) x zx) (σ t) =
              combineFirst 2 (by decide) x zx t :=
          fun t => by simp [permuteConfig, σ]
        have heq : permuteConfig π (combineFirst 2 (by decide) x zx) = wx := by
          funext j
          obtain ⟨t, rfl⟩ : ∃ t : Fin 4, σ t = j := ⟨π j, by simp [σ]⟩
          rw [hps t]
          fin_cases t
          · exact hsx.1.symm
          · exact hsx.2.1.symm
          · rfl
          · rfl
        rw [heq]; exact hsx.2.2
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single zx]
      · rw [(hx_iff zx).mpr rfl]; ring
      · intro z _ hz
        have h0 : mds43Weight (permuteConfig π (combineFirst 2 (by decide) x z)) = 0 := by
          unfold mds43Weight
          split_ifs with h
          · exact (hz ((hx_iff z).mp (by simp [mds43Weight, h]))).elim
          · rfl
        rw [h0]; ring
      · simp
    · simp only [hxy, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hzx : z = zx
      · subst hzx
        have hy0 : mds43Weight (permuteConfig π (combineFirst 2 (by decide) y zx)) = 0 := by
          by_contra hne0
          have hy1 : mds43Weight (permuteConfig π (combineFirst 2 (by decide) y zx)) = 1 := by
            unfold mds43Weight at hne0 ⊢; split_ifs at hne0 ⊢ <;> omega
          let uy := permuteConfig π (combineFirst 2 (by decide) y zx)
          have hu2 : uy (σ 2) = wx (σ 2) := by simp [uy, permuteConfig, σ, combineFirst, zx]
          have hu3 : uy (σ 3) = wx (σ 3) := by simp [uy, permuteConfig, σ, combineFirst, zx]
          have heq : uy = wx := mds43_unique uy wx hy1 hsx.2.2 (σ 2) (σ 3) hne23 hu2 hu3
          apply hxy
          funext r
          fin_cases r
          · have h1 := congrArg (fun f => f (σ 0)) heq
            have h2 : uy (σ 0) = y 0 := by simp [uy, permuteConfig, σ, combineFirst]
            exact hsx.1.symm.trans (h1.symm.trans h2)
          · have h1 := congrArg (fun f => f (σ 1)) heq
            have h2 : uy (σ 1) = y 1 := by simp [uy, permuteConfig, σ, combineFirst]
            exact hsx.2.1.symm.trans (h1.symm.trans h2)
        rw [hy0]; ring
      · have hx0 : mds43Weight (permuteConfig π (combineFirst 2 (by decide) x z)) = 0 := by
          by_contra hne0
          have hx1 : mds43Weight (permuteConfig π (combineFirst 2 (by decide) x z)) = 1 := by
            unfold mds43Weight at hne0 ⊢; split_ifs at hne0 ⊢ <;> omega
          exact hzx ((hx_iff z).mp hx1)
        rw [hx0]; ring

/- ## 2. Parity sign helpers and involution cancellation for AME(5, 2) and AME(6, 2) -/

private def sgnInt (n : ℕ) : ℤ := if n % 2 = 0 then 1 else -1

private lemma sgnInt_add (a b : ℕ) : sgnInt (a + b) = sgnInt a * sgnInt b := by
  unfold sgnInt
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
  all_goals rw [ha, hb] at hab; simp [hab, ha, hb]

private lemma sgnInt_sq (a : ℕ) : sgnInt a * sgnInt a = 1 := by
  unfold sgnInt; split_ifs <;> norm_num

private lemma sgnInt_even {a : ℕ} (h : a % 2 = 0) : sgnInt a = 1 := by
  simp [sgnInt, h]

private lemma sgnInt_odd {a : ℕ} (h : a % 2 = 1) : sgnInt a = -1 := by
  simp [sgnInt, h]

private def flipBit {n : ℕ} (k : Fin n) (z : Config n 2) : Config n 2 :=
  fun i => if i = k then ⟨1 - (z i).1, by have := (z i).2; omega⟩ else z i

private def flipEquiv {n : ℕ} (k : Fin n) : Config n 2 ≃ Config n 2 where
  toFun := flipBit k
  invFun := flipBit k
  left_inv z := by
    funext i; by_cases h : i = k <;> simp [flipBit, h]; ext; simp; have := (z k).2; omega
  right_inv z := by
    funext i; by_cases h : i = k <;> simp [flipBit, h]; ext; simp; have := (z k).2; omega

private lemma int_sum_eq_zero_of_neg_equiv {α : Type*} [Fintype α] (f : α → ℤ) (e : α ≃ α)
    (hneg : ∀ a, f (e a) = -f a) : (∑ a : α, f a) = 0 := by
  have hsum : (∑ a : α, f a) = -(∑ a : α, f a) := by
    calc (∑ a : α, f a) = ∑ a : α, f (e a) := (e.sum_comp f).symm
      _ = ∑ a : α, -f a := Finset.sum_congr rfl fun a _ => hneg a
      _ = -(∑ a : α, f a) := Finset.sum_neg_distrib f
  omega

/- ## 3. AME(6, 2): 64-term +-1/8 Wheel W6 graph-state witness -/

private def w6Quad (w : Config 6 2) : ℕ :=
  (w 0).1 * (w 1).1 + (w 1).1 * (w 2).1 + (w 2).1 * (w 3).1 +
  (w 3).1 * (w 4).1 + (w 4).1 * (w 0).1 +
  ((w 0).1 + (w 1).1 + (w 2).1 + (w 3).1 + (w 4).1) * (w 5).1

private def w6Nbr : Fin 6 → Config 6 2 → ℕ
  | ⟨0, _⟩, w => (w 1).1 + (w 4).1 + (w 5).1
  | ⟨1, _⟩, w => (w 0).1 + (w 2).1 + (w 5).1
  | ⟨2, _⟩, w => (w 1).1 + (w 3).1 + (w 5).1
  | ⟨3, _⟩, w => (w 2).1 + (w 4).1 + (w 5).1
  | ⟨4, _⟩, w => (w 3).1 + (w 0).1 + (w 5).1
  | ⟨_ + 5, _⟩, w => (w 0).1 + (w 1).1 + (w 2).1 + (w 3).1 + (w 4).1

private lemma w6Quad_flipBit (j : Fin 6) (w : Config 6 2) :
    sgnInt (w6Quad (flipBit j w)) = sgnInt (w6Quad w) * sgnInt (w6Nbr j w) := by
  have hd : ∀ (i : Fin 6) (b0 b1 b2 b3 b4 b5 : Fin 2),
      let g : Config 6 2 := ![b0, b1, b2, b3, b4, b5]
      sgnInt (w6Quad (flipBit i g)) = sgnInt (w6Quad g) * sgnInt (w6Nbr i g) := by
    decide
  have hw : (![w 0, w 1, w 2, w 3, w 4, w 5] : Config 6 2) = w := by
    funext r; fin_cases r <;> rfl
  simpa [hw] using hd j (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)

private lemma w6Nbr_add_mod (j : Fin 6) (u1 u2 f : Config 6 2)
    (hp : ∀ i : Fin 6, ((u1 i).1 + (u2 i).1) % 2 = (f i).1) :
    (w6Nbr j u1 + w6Nbr j u2) % 2 = w6Nbr j f % 2 := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have h3 := hp 3; have h4 := hp 4; have h5 := hp 5
  fin_cases j <;> dsimp [w6Nbr] <;> omega

private lemma permute_combine_flip3 (π : Equiv.Perm (Fin 6)) (x : Config 3 2)
    (k : Fin 3) (z : Config 3 2) :
    permuteConfig π (combineFirst 3 (by decide) x (flipBit k z)) =
      flipBit (π.symm ⟨3 + k.1, by omega⟩) (permuteConfig π (combineFirst 3 (by decide) x z)) := by
  funext i
  by_cases hi : i = π.symm ⟨3 + k.1, by omega⟩
  · subst hi
    have hnot : ¬ (3 + k.1) < 3 := by omega
    have hsub : 3 + k.1 - 3 = k.1 := by omega
    simp [permuteConfig, combineFirst, flipBit, hnot, hsub]
  · have hpi : π i ≠ ⟨3 + k.1, by omega⟩ := fun h => hi (by simpa using congrArg π.symm h)
    simp only [flipBit, hi, ↓reduceIte, permuteConfig, combineFirst]
    by_cases hlt : (π i).1 < 3
    · simp [hlt]
    · have hne : (⟨(π i).1 - 3, by omega⟩ : Fin 3) ≠ k := by
        intro hk; apply hpi; ext; have := congrArg Fin.val hk; simp at this ⊢; omega
      simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]

private def w6ZeroCell (f : Config 6 2) (j : Fin 6) : ℕ :=
  if f j = 0 ∧ w6Nbr j f % 2 = 0 then 1 else 0

private lemma w6_no_three_silent_zeros (f : Config 6 2) (hnz : ∃ i, f i = 1) :
    (Finset.univ.filter (fun j : Fin 6 => f j = 0 ∧ w6Nbr j f % 2 = 0)).card ≤ 2 := by
  have hdec : ∀ b0 b1 b2 b3 b4 b5 : Fin 2,
      (b0 = 1 ∨ b1 = 1 ∨ b2 = 1 ∨ b3 = 1 ∨ b4 = 1 ∨ b5 = 1) →
      let g : Config 6 2 := ![b0, b1, b2, b3, b4, b5]
      w6ZeroCell g 0 + w6ZeroCell g 1 + w6ZeroCell g 2 +
        w6ZeroCell g 3 + w6ZeroCell g 4 + w6ZeroCell g 5 ≤ 2 := by
    decide
  have hf : (![f 0, f 1, f 2, f 3, f 4, f 5] : Config 6 2) = f := by
    funext i; fin_cases i <;> rfl
  rcases hnz with ⟨i, hi⟩
  have hor : f 0 = 1 ∨ f 1 = 1 ∨ f 2 = 1 ∨ f 3 = 1 ∨ f 4 = 1 ∨ f 5 = 1 := by
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi))))
  have hsum_le : w6ZeroCell f 0 + w6ZeroCell f 1 + w6ZeroCell f 2 +
      w6ZeroCell f 3 + w6ZeroCell f 4 + w6ZeroCell f 5 ≤ 2 := by
    simpa [hf] using hdec (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) hor
  have hcard_eq : (Finset.univ.filter (fun j : Fin 6 => f j = 0 ∧ w6Nbr j f % 2 = 0)).card =
      ∑ j : Fin 6, w6ZeroCell f j := by
    rw [Finset.card_filter]; rfl
  rw [hcard_eq, Fin.sum_univ_six]
  omega

theorem ame_6_2_exists : ExistsAME 6 2 := by
  refine ⟨mkStateVector fun w => (sgnInt (w6Quad w) : ℂ) * ((1 / 8 : ℝ) : ℂ), ?_⟩
  apply isAME_of_int_weight (n := 6) (d := 2) (by decide) (fun w => sgnInt (w6Quad w)) (1 / 8 : ℝ) 8
  · simp [Config]
  · intro π x y
    dsimp only [Nat.reduceDiv, Nat.reduceSub] at x y ⊢
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have h1 : ∀ z : Config 3 2,
          sgnInt (w6Quad (permuteConfig π (combineFirst 3 (by decide) x z))) *
            sgnInt (w6Quad (permuteConfig π (combineFirst 3 (by decide) x z))) = 1 :=
        fun z => sgnInt_sq _
      rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_const, Finset.card_univ]
      simp [Config]
    · simp only [hxy, ↓reduceIte]
      let f : Config 6 2 := fun i =>
        if hlt : (π i).1 < 3 then
          ⟨((x ⟨(π i).1, hlt⟩).1 + (y ⟨(π i).1, hlt⟩).1) % 2, by omega⟩
        else 0
      have hnz : ∃ i, f i = 1 := by
        have hne_r : ∃ r : Fin 3, x r ≠ y r := by
          by_contra hall
          exact hxy (funext fun r => Classical.not_not.mp fun hne => hall ⟨r, hne⟩)
        rcases hne_r with ⟨r, hr⟩
        refine ⟨π.symm ⟨r.1, by omega⟩, ?_⟩
        have hr_lt : r.1 < 3 := r.2
        have hxr := (x r).2; have hyr := (y r).2
        have hval_ne : (x r).1 ≠ (y r).1 := fun h => hr (Fin.ext h)
        ext
        simp only [f, Equiv.apply_symm_apply, hr_lt, ↓reduceDIte, Fin.eta, Fin.val_one]
        omega
      let T : Finset (Fin 6) := Finset.univ.image (fun k : Fin 3 => π.symm ⟨3 + k.1, by omega⟩)
      have hT_card : T.card = 3 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro a b hab
          have := congrArg (fun j : Fin 6 => j.1) (π.symm.injective hab)
          ext; simp at this; omega
      have hnot_sub : ¬ T ⊆ Finset.univ.filter (fun j : Fin 6 => f j = 0 ∧ w6Nbr j f % 2 = 0) := by
        intro hsub
        have hc := Finset.card_le_card hsub
        have hle2 := w6_no_three_silent_zeros f hnz
        omega
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨j0, hj0T, hj0not⟩
      rcases Finset.mem_image.mp hj0T with ⟨k0, _, rfl⟩
      have hfk0 : f (π.symm ⟨3 + k0.1, by omega⟩) = 0 := by
        have hnotlt : ¬ (3 + k0.1) < 3 := by omega
        simp [f, hnotlt]
      have hodd_k0 : w6Nbr (π.symm ⟨3 + k0.1, by omega⟩) f % 2 = 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfk0] at hj0not
        omega
      apply int_sum_eq_zero_of_neg_equiv _ (flipEquiv k0)
      intro z
      change sgnInt (w6Quad (permuteConfig π (combineFirst 3 (by decide) x (flipBit k0 z)))) *
        sgnInt (w6Quad (permuteConfig π (combineFirst 3 (by decide) y (flipBit k0 z)))) = _
      rw [permute_combine_flip3, permute_combine_flip3, w6Quad_flipBit, w6Quad_flipBit]
      set j := π.symm ⟨3 + k0.1, by omega⟩
      set ux := permuteConfig π (combineFirst 3 (by decide) x z)
      set uy := permuteConfig π (combineFirst 3 (by decide) y z)
      have hp : ∀ i : Fin 6, ((ux i).1 + (uy i).1) % 2 = (f i).1 := by
        intro i
        simp only [ux, uy, f, permuteConfig, combineFirst]
        split_ifs with hlt
        · rfl
        · simp; omega
      have hnbr_mod : (w6Nbr j ux + w6Nbr j uy) % 2 = w6Nbr j f % 2 :=
        w6Nbr_add_mod j ux uy f hp
      have hprod_neg : sgnInt (w6Nbr j ux) * sgnInt (w6Nbr j uy) = -1 := by
        rw [← sgnInt_add]
        apply sgnInt_odd
        omega
      linear_combination sgnInt (w6Quad ux) * sgnInt (w6Quad uy) * hprod_neg

/- ## 4. AME(5, 2): 16-term +-1/4 Laflamme even-parity C5 quadratic-phase witness -/

private def c5Quad (w : Config 5 2) : ℕ :=
  (w 0).1 * (w 1).1 + (w 1).1 * (w 2).1 + (w 2).1 * (w 3).1 +
  (w 3).1 * (w 4).1 + (w 4).1 * (w 0).1

private def c5Sum (w : Config 5 2) : ℕ :=
  (w 0).1 + (w 1).1 + (w 2).1 + (w 3).1 + (w 4).1

private lemma c5Sum_combine2 (x : Config 2 2) (z : Config 3 2) :
    c5Sum (combineFirst 2 (by decide) x z) =
      (x 0).1 + (x 1).1 + (z 0).1 + (z 1).1 + (z 2).1 := rfl

private def c5Nbr : Fin 5 → Config 5 2 → ℕ
  | ⟨0, _⟩, w => (w 1).1 + (w 4).1
  | ⟨1, _⟩, w => (w 0).1 + (w 2).1
  | ⟨2, _⟩, w => (w 1).1 + (w 3).1
  | ⟨3, _⟩, w => (w 2).1 + (w 4).1
  | ⟨_ + 4, _⟩, w => (w 3).1 + (w 0).1

private def ame52Weight (w : Config 5 2) : ℤ :=
  if c5Sum w % 2 = 0 then sgnInt (c5Quad w) else 0

private lemma c5Quad_flipBit (j : Fin 5) (w : Config 5 2) :
    sgnInt (c5Quad (flipBit j w)) = sgnInt (c5Quad w) * sgnInt (c5Nbr j w) := by
  have hd : ∀ (i : Fin 5) (b0 b1 b2 b3 b4 : Fin 2),
      let g : Config 5 2 := ![b0, b1, b2, b3, b4]
      sgnInt (c5Quad (flipBit i g)) = sgnInt (c5Quad g) * sgnInt (c5Nbr i g) := by
    decide
  have hw : (![w 0, w 1, w 2, w 3, w 4] : Config 5 2) = w := by
    funext r; fin_cases r <;> rfl
  simpa [hw] using hd j (w 0) (w 1) (w 2) (w 3) (w 4)

private lemma c5Nbr_add_mod (j : Fin 5) (u1 u2 f : Config 5 2)
    (hp : ∀ i : Fin 5, ((u1 i).1 + (u2 i).1) % 2 = (f i).1) :
    (c5Nbr j u1 + c5Nbr j u2) % 2 = c5Nbr j f % 2 := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have h3 := hp 3; have h4 := hp 4
  fin_cases j <;> dsimp [c5Nbr] <;> omega

private lemma permute_combine_flip25 (π : Equiv.Perm (Fin 5)) (x : Config 2 2)
    (k : Fin 3) (z : Config 3 2) :
    permuteConfig π (combineFirst 2 (by decide) x (flipBit k z)) =
      flipBit (π.symm ⟨2 + k.1, by omega⟩) (permuteConfig π (combineFirst 2 (by decide) x z)) := by
  funext i
  by_cases hi : i = π.symm ⟨2 + k.1, by omega⟩
  · subst hi
    have hnot : ¬ (2 + k.1) < 2 := by omega
    have hsub : 2 + k.1 - 2 = k.1 := by omega
    simp [permuteConfig, combineFirst, flipBit, hnot, hsub]
  · have hpi : π i ≠ ⟨2 + k.1, by omega⟩ := fun h => hi (by simpa using congrArg π.symm h)
    simp only [flipBit, hi, ↓reduceIte, permuteConfig, combineFirst]
    by_cases hlt : (π i).1 < 2
    · simp [hlt]
    · have hne : (⟨(π i).1 - 2, by omega⟩ : Fin 3) ≠ k := by
        intro hk; apply hpi; ext; have := congrArg Fin.val hk; simp at this ⊢; omega
      simp only [hlt, ↓reduceDIte, hne, ↓reduceIte]

private lemma c5Sum_permute (π : Equiv.Perm (Fin 5)) (w : Config 5 2) :
    c5Sum (permuteConfig π w) = c5Sum w := by
  have heq : ∀ u : Config 5 2, c5Sum u = ∑ i : Fin 5, (u i).1 := by
    intro u; simp [c5Sum, Fin.sum_univ_five]
  rw [heq, heq]
  exact Equiv.sum_comp π (fun i : Fin 5 => (w i).1)

private lemma c5Sum_flipBit (j : Fin 5) (w : Config 5 2) :
    c5Sum (flipBit j w) % 2 = (c5Sum w + 1) % 2 := by
  have hd : ∀ (i : Fin 5) (b0 b1 b2 b3 b4 : Fin 2),
      let g : Config 5 2 := ![b0, b1, b2, b3, b4]
      c5Sum (flipBit i g) % 2 = (c5Sum g + 1) % 2 := by
    decide
  have hw : (![w 0, w 1, w 2, w 3, w 4] : Config 5 2) = w := by
    funext r; fin_cases r <;> rfl
  simpa [hw] using hd j (w 0) (w 1) (w 2) (w 3) (w 4)

private lemma c5Sum_double_flip (j1 j2 : Fin 5) (w : Config 5 2) :
    c5Sum (flipBit j1 (flipBit j2 w)) % 2 = c5Sum w % 2 := by
  have h1 := c5Sum_flipBit j1 (flipBit j2 w)
  have h2 := c5Sum_flipBit j2 w
  omega

private lemma c5_wt2_has_both (f : Config 5 2) (hwt2 : c5Sum f = 2) :
    (∃ j0 : Fin 5, f j0 = 0 ∧ c5Nbr j0 f % 2 = 0) ∧
      (∃ j1 : Fin 5, f j1 = 0 ∧ c5Nbr j1 f % 2 = 1) := by
  have hdec : ∀ b0 b1 b2 b3 b4 : Fin 2,
      c5Sum (![b0, b1, b2, b3, b4]) = 2 →
      (∃ j0 : Fin 5, (![b0, b1, b2, b3, b4] : Config 5 2) j0 = 0 ∧
        c5Nbr j0 (![b0, b1, b2, b3, b4]) % 2 = 0) ∧
      (∃ j1 : Fin 5, (![b0, b1, b2, b3, b4] : Config 5 2) j1 = 0 ∧
        c5Nbr j1 (![b0, b1, b2, b3, b4]) % 2 = 1) := by
    decide
  have hf : (![f 0, f 1, f 2, f 3, f 4] : Config 5 2) = f := by
    funext i; fin_cases i <;> rfl
  simpa [hf] using hdec (f 0) (f 1) (f 2) (f 3) (f 4) (by simpa [hf] using hwt2)

theorem ame_5_2_exists : ExistsAME 5 2 := by
  refine ⟨mkStateVector fun w => (ame52Weight w : ℂ) * ((1 / 4 : ℝ) : ℂ), ?_⟩
  apply isAME_of_int_weight (n := 5) (d := 2) (by decide) ame52Weight (1 / 4 : ℝ) 4
  · simp [Config]
  · intro π x y
    dsimp only [Nat.reduceDiv, Nat.reduceSub] at x y ⊢
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      let g : Config 3 2 → ℤ := fun z =>
        if ((x 0).1 + (x 1).1 + (z 0).1 + (z 1).1 + (z 2).1) % 2 = 0 then 1 else 0
      have hterm : ∀ z : Config 3 2,
          ame52Weight (permuteConfig π (combineFirst 2 (by decide) x z)) *
            ame52Weight (permuteConfig π (combineFirst 2 (by decide) x z)) = g z := by
        intro z
        have hsum_eq : c5Sum (permuteConfig π (combineFirst 2 (by decide) x z)) =
            (x 0).1 + (x 1).1 + (z 0).1 + (z 1).1 + (z 2).1 := by
          rw [c5Sum_permute, c5Sum_combine2]
        unfold ame52Weight
        dsimp only [g]
        rw [hsum_eq]
        split_ifs
        · exact sgnInt_sq _
        · rfl
      rw [Finset.sum_congr rfl (fun z _ => hterm z)]
      have hpair : ∀ z : Config 3 2, g z + g (flipEquiv 0 z) = 1 := by
        intro z
        have hz0 := (z 0).2
        dsimp only [g, flipEquiv, Equiv.coe_fn_mk, flipBit]
        simp only [↓reduceIte, Fin.isValue,
          (by decide : ¬(1 : Fin 3) = 0), (by decide : ¬(2 : Fin 3) = 0)]
        split_ifs <;> omega
      have hsum2 : (∑ z : Config 3 2, g z) + (∑ z : Config 3 2, g (flipEquiv 0 z)) = (8 : ℤ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun z _ => hpair z),
          Finset.sum_const, Finset.card_univ]
        simp [Config]
      have hcomp : (∑ z : Config 3 2, g (flipEquiv 0 z)) = ∑ z : Config 3 2, g z :=
        (flipEquiv 0).sum_comp g
      linarith
    · simp only [hxy, ↓reduceIte]
      by_cases hpar : ((x 0).1 + (x 1).1) % 2 = ((y 0).1 + (y 1).1) % 2
      · have hx0 := (x 0).2; have hx1 := (x 1).2; have hy0 := (y 0).2; have hy1 := (y 1).2
        have hne01 : (x 0).1 ≠ (y 0).1 ∧ (x 1).1 ≠ (y 1).1 := by
          refine ⟨?_, ?_⟩
          · intro h0
            have h1 : (x 1).1 = (y 1).1 := by omega
            apply hxy
            funext r; fin_cases r
            · exact Fin.ext h0
            · exact Fin.ext h1
          · intro h1
            have h0 : (x 0).1 = (y 0).1 := by omega
            apply hxy
            funext r; fin_cases r
            · exact Fin.ext h0
            · exact Fin.ext h1
        let f : Config 5 2 := fun i => if (π i).1 < 2 then 1 else 0
        have hwt2 : c5Sum f = 2 := by
          have hf_perm : c5Sum (permuteConfig π.symm f) = c5Sum f := c5Sum_permute π.symm f
          rw [← hf_perm]
          simp [c5Sum, permuteConfig, f]
        rcases c5_wt2_has_both f hwt2 with ⟨⟨j0, hfj0, hnbr0⟩, ⟨j1, hfj1, hnbr1⟩⟩
        have hj0_ge : 2 ≤ (π j0).1 := by
          by_contra hlt
          have hlt2 : (π j0).1 < 2 := by omega
          have hf1 : f j0 = 1 := by simp only [f, hlt2, ↓reduceIte]
          rw [hfj0] at hf1; simp at hf1
        have hj1_ge : 2 ≤ (π j1).1 := by
          by_contra hlt
          have hlt2 : (π j1).1 < 2 := by omega
          have hf1 : f j1 = 1 := by simp only [f, hlt2, ↓reduceIte]
          rw [hfj1] at hf1; simp at hf1
        let k0 : Fin 3 := ⟨(π j0).1 - 2, by omega⟩
        let k1 : Fin 3 := ⟨(π j1).1 - 2, by omega⟩
        have hj0_eq : π.symm ⟨2 + k0.1, by omega⟩ = j0 := by
          apply π.injective; ext; simp [k0]; omega
        have hj1_eq : π.symm ⟨2 + k1.1, by omega⟩ = j1 := by
          apply π.injective; ext; simp [k1]; omega
        apply int_sum_eq_zero_of_neg_equiv _ ((flipEquiv k1).trans (flipEquiv k0))
        intro z
        change ame52Weight (permuteConfig π (combineFirst 2 (by decide) x (flipBit k0 (flipBit k1 z)))) *
          ame52Weight (permuteConfig π (combineFirst 2 (by decide) y (flipBit k0 (flipBit k1 z)))) = _
        rw [permute_combine_flip25, permute_combine_flip25, permute_combine_flip25, permute_combine_flip25,
          hj0_eq, hj1_eq]
        set ux := permuteConfig π (combineFirst 2 (by decide) x z)
        set uy := permuteConfig π (combineFirst 2 (by decide) y z)
        unfold ame52Weight
        rw [c5Sum_double_flip j0 j1 ux, c5Sum_double_flip j0 j1 uy]
        have hsum_xy : c5Sum ux % 2 = c5Sum uy % 2 := by
          rw [c5Sum_permute, c5Sum_permute, c5Sum_combine2, c5Sum_combine2]
          omega
        rw [← hsum_xy]
        by_cases hsum0 : c5Sum ux % 2 = 0
        · simp only [hsum0, ↓reduceIte]
          rw [c5Quad_flipBit, c5Quad_flipBit, c5Quad_flipBit, c5Quad_flipBit]
          have hp0 : ∀ i : Fin 5, ((ux i).1 + (uy i).1) % 2 = (f i).1 := by
            intro i
            simp only [ux, uy, f, permuteConfig, combineFirst]
            split_ifs with hlt
            · rcases (by omega : (π i).1 = 0 ∨ (π i).1 = 1) with h0 | h1
              · have he0 : (⟨(π i).1, hlt⟩ : Fin 2) = 0 := Fin.ext h0
                rw [he0]; simp; have := hne01.1; omega
              · have he1 : (⟨(π i).1, hlt⟩ : Fin 2) = 1 := Fin.ext h1
                rw [he1]; simp; have := hne01.2; omega
            · simp; omega
          have hp1 : ∀ i : Fin 5, (((flipBit j1 ux) i).1 + ((flipBit j1 uy) i).1) % 2 = (f i).1 := by
            intro i
            by_cases hi : i = j1
            · rw [hi]
              have hpj := hp0 j1
              have huxj := (ux j1).2
              have huyj := (uy j1).2
              simp only [flipBit, ↓reduceIte]
              omega
            · simpa [flipBit, hi] using hp0 i
          have hm0 : (c5Nbr j0 (flipBit j1 ux) + c5Nbr j0 (flipBit j1 uy)) % 2 = 0 := by
            rw [c5Nbr_add_mod j0 (flipBit j1 ux) (flipBit j1 uy) f hp1, hnbr0]
          have hm1 : (c5Nbr j1 ux + c5Nbr j1 uy) % 2 = 1 := by
            rw [c5Nbr_add_mod j1 ux uy f hp0, hnbr1]
          have hs0 : sgnInt (c5Nbr j0 (flipBit j1 ux)) * sgnInt (c5Nbr j0 (flipBit j1 uy)) = 1 := by
            rw [← sgnInt_add]; exact sgnInt_even hm0
          have hs1 : sgnInt (c5Nbr j1 ux) * sgnInt (c5Nbr j1 uy) = -1 := by
            rw [← sgnInt_add]; exact sgnInt_odd hm1
          linear_combination
            sgnInt (c5Quad ux) * sgnInt (c5Quad uy) * sgnInt (c5Nbr j1 ux) * sgnInt (c5Nbr j1 uy) * hs0 +
              sgnInt (c5Quad ux) * sgnInt (c5Quad uy) * hs1
        · simp [hsum0]
      · apply Finset.sum_eq_zero
        intro z _
        set ux := permuteConfig π (combineFirst 2 (by decide) x z)
        set uy := permuteConfig π (combineFirst 2 (by decide) y z)
        have hneq_mod : c5Sum ux % 2 ≠ c5Sum uy % 2 := by
          rw [c5Sum_permute, c5Sum_permute, c5Sum_combine2, c5Sum_combine2]
          omega
        unfold ame52Weight
        by_cases hx0 : c5Sum ux % 2 = 0
        · have hy0 : c5Sum uy % 2 ≠ 0 := fun h => hneq_mod (hx0.trans h.symm)
          simp [hx0, hy0]
        · simp [hx0]


end OpenQuantumProblem35
end
