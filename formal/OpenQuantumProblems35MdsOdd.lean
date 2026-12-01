-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators

namespace OpenQuantumProblem35

abbrev Config (n d : ℕ) := Fin n → Fin d

abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

instance {n d : ℕ} :
    CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

@[simp]
lemma mkStateVector_apply {n d : ℕ} (ψ : Config n d → ℂ) (x : Config n d) :
    mkStateVector ψ x = ψ x := rfl

def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

lemma isNormalized_iff_norm_sq_eq_one {n d : ℕ} (ψ : StateVector n d) :
    IsNormalized ψ ↔ ‖ψ‖ ^ 2 = 1 := by
  constructor
  · intro h
    rw [IsNormalized] at h
    calc
      ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [h]
      _ = 1 := by norm_num
  · intro h
    rw [IsNormalized]
    have hsq : ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hnorm | hnorm
    · exact hnorm
    · have hnonneg : 0 ≤ ‖ψ‖ := norm_nonneg ψ
      linarith

def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

@[simp]
lemma permuteState_apply {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) (x : Config n d) :
    permuteState π ψ x = ψ (permuteConfig π x) := by
  rw [permuteState, mkStateVector_apply]

def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, by
        have him : m ≤ i.1 := Nat.le_of_not_gt hi
        omega⟩

def leftIndex {m n : ℕ} (hm : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.1, lt_of_lt_of_le i.2 hm⟩

def rightIndex {m n : ℕ} (hm : m ≤ n) (i : Fin (n - m)) : Fin n :=
  ⟨m + i.1, by omega⟩

@[simp]
lemma combineFirst_leftIndex {n d m : ℕ} (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) (i : Fin m) :
    combineFirst (n := n) (d := d) m hm x y (leftIndex hm i) = x i := by
  simp [combineFirst, leftIndex, i.2]

@[simp]
lemma combineFirst_rightIndex {n d m : ℕ} (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) (i : Fin (n - m)) :
    combineFirst (n := n) (d := d) m hm x y (rightIndex hm i) = y i := by
  have hnot : ¬ m + i.1 < m := by omega
  simp [combineFirst, rightIndex, hnot]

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

@[simp]
lemma card_config (m d : ℕ) : Fintype.card (Config m d) = d ^ m := by
  simp [Config]

lemma reducedDensityFirst_of_completion
    {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d)
    (completion : Config m d → Config (n - m) d)
    (coeff : ℂ)
    (hψ : ∀ x z,
      ψ (combineFirst (n := n) (d := d) m hm x z) = if z = completion x then coeff else 0)
    (hinj : Function.Injective completion) :
    reducedDensityFirst (n := n) (d := d) m hm ψ =
      (coeff * star coeff) • (1 : Matrix (Config m d) (Config m d) ℂ) := by
  classical
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [reducedDensityFirst, Finset.sum_eq_single (completion x)]
    · have hmain :
          ψ (combineFirst (n := n) (d := d) m hm x (completion x)) *
              star (ψ (combineFirst (n := n) (d := d) m hm x (completion x))) =
            coeff * star coeff := by
          rw [hψ x (completion x)]
          simp
      rw [hmain]
      simp
    · intro z _ hz
      rw [hψ x z]
      simp [hz]
    · simp
  · have hsum :
        (∑ z : Config (n - m) d,
          ψ (combineFirst (n := n) (d := d) m hm x z) *
            star (ψ (combineFirst (n := n) (d := d) m hm y z))) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      by_cases hxz : z = completion x
      · have hneq : completion x ≠ completion y := by
          intro hcomp
          apply hxy
          exact hinj hcomp
        rw [hψ x z, hψ y z]
        simp [hxz, hneq]
      · rw [hψ x z]
        simp [hxz]
    rw [reducedDensityFirst]
    simp [hxy]
    exact hsum

lemma hasMaximallyMixedFirstReduction_of_completion
    {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d)
    (completion : Config m d → Config (n - m) d)
    (coeff : ℂ)
    (hψ : ∀ x z,
      ψ (combineFirst (n := n) (d := d) m hm x z) = if z = completion x then coeff else 0)
    (hinj : Function.Injective completion)
    (hnorm : coeff * star coeff = ((Fintype.card (Config m d) : ℂ)⁻¹)) :
    HasMaximallyMixedFirstReduction (n := n) (d := d) m hm ψ := by
  rw [HasMaximallyMixedFirstReduction]
  rw [reducedDensityFirst_of_completion hm ψ completion coeff hψ hinj]
  rw [maximallyMixed, hnorm]

/-! ## 1. Universal `[4, 2, 3]_{ZMod d}` Orthogonal Latin Square MDS Witnesses for Odd `d ≥ 3` -/

def toZMod {d : ℕ} (a : Fin d) : ZMod d := (a.1 : ZMod d)

def ofZMod {d : ℕ} [NeZero d] (z : ZMod d) : Fin d := ⟨z.val, ZMod.val_lt z⟩

lemma ofZMod_toZMod {d : ℕ} [NeZero d] (a : Fin d) : ofZMod (toZMod a) = a := by
  apply Fin.ext
  simpa [ofZMod, toZMod] using ZMod.val_natCast_of_lt a.2

lemma toZMod_ofZMod {d : ℕ} [NeZero d] (z : ZMod d) : toZMod (ofZMod (d := d) z) = z := by
  simp [toZMod, ofZMod]

lemma toZMod_injective {d : ℕ} [NeZero d] : Function.Injective (@toZMod d) := by
  intro a b h
  have := congrArg (@ofZMod d _) h
  simpa [ofZMod_toZMod] using this

def invTwo (d : ℕ) : ZMod d := (((d + 1) / 2 : ℕ) : ZMod d)

lemma two_mul_invTwo {d : ℕ} (hodd : Odd d) : (2 : ZMod d) * invTwo d = 1 := by
  rcases hodd with ⟨k, rfl⟩
  have hk : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  unfold invTwo
  rw [hk]
  calc
    (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1))
        = ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) + 1 := by push_cast; ring
    _ = 1 := by simp

def mdsCoord {d : ℕ} (i : Fin 4) (ab : ZMod d × ZMod d) : ZMod d :=
  if i.1 = 0 then ab.1
  else if i.1 = 1 then ab.2
  else if i.1 = 2 then ab.1 + ab.2
  else ab.1 + 2 * ab.2

def mdsSolve (d : ℕ) (i j : Fin 4) (u v : ZMod d) : ZMod d × ZMod d :=
  if i.1 = 0 then
    if j.1 = 1 then (u, v)
    else if j.1 = 2 then (u, v - u)
    else (u, invTwo d * (v - u))
  else if i.1 = 1 then
    if j.1 = 0 then (v, u)
    else if j.1 = 2 then (v - u, u)
    else (v - 2 * u, u)
  else if i.1 = 2 then
    if j.1 = 0 then (v, u - v)
    else if j.1 = 1 then (u - v, v)
    else (2 * u - v, v - u)
  else
    if j.1 = 0 then (v, invTwo d * (u - v))
    else if j.1 = 1 then (u - 2 * v, v)
    else (2 * v - u, u - v)

lemma mdsCoord_eq_iff_mdsSolve {d : ℕ} (hodd : Odd d) {i j : Fin 4} (hij : i ≠ j)
    (ab : ZMod d × ZMod d) (u v : ZMod d) :
    (mdsCoord i ab = u ∧ mdsCoord j ab = v) ↔ ab = mdsSolve d i j u v := by
  have h2 : (2 : ZMod d) * invTwo d = 1 := two_mul_invTwo hodd
  have h2' : invTwo d * (2 : ZMod d) = 1 := by rw [mul_comm, h2]
  rcases ab with ⟨a, b⟩
  fin_cases i <;> fin_cases j <;> try exact False.elim (hij rfl)
  all_goals dsimp [mdsCoord, mdsSolve]; rw [Prod.mk.injEq]
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨hu, by rw [← hv, ← hu]; ring⟩
    · rintro ⟨ha, hb⟩; subst ha; subst hb; exact ⟨rfl, by ring⟩
  · constructor
    · rintro ⟨hu, hv⟩; refine ⟨hu, ?_⟩
      calc b = (invTwo d * 2) * b := by rw [h2', one_mul]
        _ = invTwo d * ((a + 2 * b) - a) := by ring
        _ = invTwo d * (v - u) := by rw [hv, hu]
    · rintro ⟨ha, hb⟩; refine ⟨ha, ?_⟩
      rw [ha, hb]
      calc u + 2 * (invTwo d * (v - u)) = u + ((2 : ZMod d) * invTwo d) * (v - u) := by ring
        _ = v := by rw [h2]; ring
  · exact and_comm
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨by rw [← hv, ← hu]; ring, hu⟩
    · rintro ⟨ha, hb⟩; subst hb; subst ha; exact ⟨rfl, by ring⟩
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨by rw [← hv, ← hu]; ring, hu⟩
    · rintro ⟨ha, hb⟩; subst hb; subst ha; exact ⟨rfl, by ring⟩
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨hv, by rw [← hu, ← hv]; ring⟩
    · rintro ⟨ha, hb⟩; subst ha; subst hb; exact ⟨by ring, rfl⟩
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨by rw [← hu, ← hv]; ring, hv⟩
    · rintro ⟨ha, hb⟩; subst hb; subst ha; exact ⟨by ring, rfl⟩
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨by rw [← hu, ← hv]; ring, by rw [← hv, ← hu]; ring⟩
    · rintro ⟨ha, hb⟩; subst ha; subst hb; exact ⟨by ring, by ring⟩
  · constructor
    · rintro ⟨hu, hv⟩; refine ⟨hv, ?_⟩
      calc b = (invTwo d * 2) * b := by rw [h2', one_mul]
        _ = invTwo d * ((a + 2 * b) - a) := by ring
        _ = invTwo d * (u - v) := by rw [hu, hv]
    · rintro ⟨ha, hb⟩; refine ⟨?_, ha.symm ▸ rfl⟩
      rw [ha, hb]
      calc v + 2 * (invTwo d * (u - v)) = v + ((2 : ZMod d) * invTwo d) * (u - v) := by ring
        _ = u := by rw [h2]; ring
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨by rw [← hu, ← hv]; ring, hv⟩
    · rintro ⟨ha, hb⟩; subst hb; subst ha; exact ⟨by ring, rfl⟩
  · constructor
    · rintro ⟨hu, hv⟩; exact ⟨by rw [← hv, ← hu]; ring, by rw [← hu, ← hv]; ring⟩
    · rintro ⟨ha, hb⟩; subst ha; subst hb; exact ⟨by ring, by ring⟩

def IsMdsConfig {d : ℕ} [NeZero d] (x : Config 4 d) : Prop :=
  toZMod (x 2) = toZMod (x 0) + toZMod (x 1) ∧
    toZMod (x 3) = toZMod (x 0) + 2 * toZMod (x 1)

def mdsConfig {d : ℕ} [NeZero d] (ab : Fin d × Fin d) : Config 4 d :=
  fun i => ofZMod (mdsCoord i (toZMod ab.1, toZMod ab.2))

lemma isMdsConfig_iff_exists_ab {d : ℕ} [NeZero d] (x : Config 4 d) :
    IsMdsConfig x ↔ ∃ ab : ZMod d × ZMod d, ∀ i : Fin 4, toZMod (x i) = mdsCoord i ab := by
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨(toZMod (x 0), toZMod (x 1)), ?_⟩
    intro i
    fin_cases i <;> simp [mdsCoord, h2, h3]
  · rintro ⟨⟨a, b⟩, hx⟩
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
    dsimp [mdsCoord] at h0 h1 h2 h3
    exact ⟨by rw [h2, h0, h1], by rw [h3, h0, h1]⟩

lemma isMdsConfig_iff_mdsConfig {d : ℕ} [NeZero d] (x : Config 4 d) :
    IsMdsConfig x ↔ ∃ ab : Fin d × Fin d, x = mdsConfig ab := by
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨(x 0, x 1), ?_⟩
    funext i
    apply toZMod_injective
    rw [mdsConfig, toZMod_ofZMod]
    fin_cases i <;> simp [mdsCoord, h2, h3]
  · rintro ⟨ab, rfl⟩
    simp [IsMdsConfig, mdsConfig, toZMod_ofZMod, mdsCoord]

lemma mdsConfig_injective {d : ℕ} [NeZero d] : Function.Injective (@mdsConfig d _) := by
  intro ab₁ ab₂ h
  have h0 := congrArg (fun f => f 0) h
  have h1 := congrArg (fun f => f 1) h
  simp [mdsConfig, mdsCoord, ofZMod_toZMod] at h0 h1
  exact Prod.ext h0 h1

noncomputable def mdsState (d : ℕ) [NeZero d] : StateVector 4 d :=
  mkStateVector fun x =>
    letI := Classical.decPred (@IsMdsConfig d _)
    if IsMdsConfig x then ((d : ℂ)⁻¹) else 0

lemma mdsState_isNormalized {d : ℕ} [NeZero d] (hd : 1 ≤ d) :
    IsNormalized (mdsState d) := by
  classical
  let S : Finset (Config 4 d) := Finset.univ.filter (@IsMdsConfig d _)
  have hS : S = Finset.image (@mdsConfig d _) Finset.univ := by
    ext x
    simp [S, isMdsConfig_iff_mdsConfig, eq_comm]
  have hcard : S.card = d ^ 2 := by
    rw [hS, Finset.card_image_of_injective _ mdsConfig_injective]
    simp [pow_two]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hnorm_sq : ‖mdsState d‖ ^ 2 = 1 := by
    calc
      ‖mdsState d‖ ^ 2
          = ∑ x : Config 4 d, ‖mdsState d x‖ ^ 2 := by
              simpa using EuclideanSpace.norm_sq_eq (mdsState d)
      _ = ∑ x : Config 4 d, if IsMdsConfig x then ‖((d : ℂ)⁻¹)‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hx : IsMdsConfig x <;> simp [mdsState, hx]
      _ = (S.card : ℝ) * ‖((d : ℂ)⁻¹)‖ ^ 2 := by
            rw [← Finset.sum_filter]
            simp [S, Finset.sum_const, nsmul_eq_mul]
      _ = ((d ^ 2 : ℕ) : ℝ) * (((d : ℝ)⁻¹) ^ 2) := by
            rw [hcard]
            congr 1
            simp
      _ = 1 := by
            push_cast
            field_simp [hd0]
  exact (isNormalized_iff_norm_sq_eq_one (mdsState d)).2 hnorm_sq

def mdsCompletion (d : ℕ) [NeZero d] (π : Equiv.Perm (Fin 4)) (u : Config 2 d) : Config (4 - 2) d :=
  let ab := mdsSolve d (π.symm 0) (π.symm 1) (toZMod (u 0)) (toZMod (u 1))
  fun k => ofZMod (mdsCoord (π.symm (rightIndex (m := 2) (n := 4) (by decide) k)) ab)

theorem ame_4_odd_exists {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) : ExistsAME 4 d := by
  classical
  have : NeZero d := ⟨by omega⟩
  refine ⟨mdsState d, mdsState_isNormalized (by omega), ?_⟩
  intro π
  change HasMaximallyMixedFirstReduction 2 _ (permuteState π (mdsState d))
  apply hasMaximallyMixedFirstReduction_of_completion
    (n := 4) (d := d) (m := 2) (hm := by decide)
    (ψ := permuteState π (mdsState d))
    (completion := mdsCompletion d π)
    (coeff := ((d : ℂ)⁻¹))
  · intro u z
    rw [permuteState_apply]
    dsimp [mdsState]
    have hiff : IsMdsConfig (permuteConfig π (combineFirst (n := 4) (d := d) 2 (by decide) u z)) ↔
        z = mdsCompletion d π u := by
      rw [isMdsConfig_iff_exists_ab]
      have h01 : π.symm 0 ≠ π.symm 1 := fun h => by
        have := π.symm.injective h; norm_num at this
      have hcomb0 : permuteConfig π (combineFirst 2 (by decide) u z) (π.symm 0) = u 0 := by
        simp [permuteConfig, combineFirst]
      have hcomb1 : permuteConfig π (combineFirst 2 (by decide) u z) (π.symm 1) = u 1 := by
        simp [permuteConfig, combineFirst]
      constructor
      · rintro ⟨ab, hab⟩
        have hab_eq : ab = mdsSolve d (π.symm 0) (π.symm 1) (toZMod (u 0)) (toZMod (u 1)) := by
          refine (mdsCoord_eq_iff_mdsSolve hodd h01 ab (toZMod (u 0)) (toZMod (u 1))).1 ⟨?_, ?_⟩
          · rw [← hab (π.symm 0), hcomb0]
          · rw [← hab (π.symm 1), hcomb1]
        funext k
        apply toZMod_injective
        rw [mdsCompletion, toZMod_ofZMod, ← hab_eq, ← hab]
        simp [permuteConfig, combineFirst_rightIndex]
      · intro hz
        let ab0 := mdsSolve d (π.symm 0) (π.symm 1) (toZMod (u 0)) (toZMod (u 1))
        have h01_eq := (mdsCoord_eq_iff_mdsSolve hodd h01 ab0 (toZMod (u 0)) (toZMod (u 1))).2 rfl
        refine ⟨ab0, fun i => ?_⟩
        have hπcases : π i = 0 ∨ π i = 1 ∨ π i = 2 ∨ π i = 3 := by
          have hlt := (π i).2
          have hv : (π i).1 = 0 ∨ (π i).1 = 1 ∨ (π i).1 = 2 ∨ (π i).1 = 3 := by omega
          rcases hv with h0 | h1 | h2 | h3
          · left; exact Fin.ext h0
          · right; left; exact Fin.ext h1
          · right; right; left; exact Fin.ext h2
          · right; right; right; exact Fin.ext h3
        rcases hπcases with hπ | hπ | hπ | hπ
        · have hi' : i = π.symm 0 := by simpa using congrArg π.symm hπ
          subst hi'; rw [hcomb0, h01_eq.1]
        · have hi' : i = π.symm 1 := by simpa using congrArg π.symm hπ
          subst hi'; rw [hcomb1, h01_eq.2]
        · have hi' : i = π.symm (rightIndex (m := 2) (n := 4) (by decide) 0) := by
            simpa [rightIndex] using congrArg π.symm hπ
          subst hi'
          have hzk := congrArg (fun f => toZMod (f 0)) hz
          simpa [permuteConfig, combineFirst_rightIndex, mdsCompletion, toZMod_ofZMod] using hzk
        · have hi' : i = π.symm (rightIndex (m := 2) (n := 4) (by decide) 1) := by
            simpa [rightIndex] using congrArg π.symm hπ
          subst hi'
          have hzk := congrArg (fun f => toZMod (f 1)) hz
          simpa [permuteConfig, combineFirst_rightIndex, mdsCompletion, toZMod_ofZMod] using hzk
    by_cases hz : z = mdsCompletion d π u
    · subst hz
      have hm : IsMdsConfig (permuteConfig π (combineFirst 2 (by decide) u (mdsCompletion d π u))) := hiff.2 rfl
      simp [hm]
    · have hm : ¬ IsMdsConfig (permuteConfig π (combineFirst 2 (by decide) u z)) := mt hiff.1 hz
      simp [hz, hm]
  · intro u u' hu
    have h01 : π.symm 0 ≠ π.symm 1 := fun h => by have := π.symm.injective h; norm_num at this
    have h23 : π.symm 2 ≠ π.symm 3 := fun h => by have := π.symm.injective h; norm_num at this
    let ab := mdsSolve d (π.symm 0) (π.symm 1) (toZMod (u 0)) (toZMod (u 1))
    let ab' := mdsSolve d (π.symm 0) (π.symm 1) (toZMod (u' 0)) (toZMod (u' 1))
    have hk0 : mdsCoord (π.symm 2) ab = mdsCoord (π.symm 2) ab' := by
      have h := congrArg (fun f => toZMod (f 0)) hu
      simpa [mdsCompletion, rightIndex, toZMod_ofZMod] using h
    have hk1 : mdsCoord (π.symm 3) ab = mdsCoord (π.symm 3) ab' := by
      have h := congrArg (fun f => toZMod (f 1)) hu
      simpa [mdsCompletion, rightIndex, toZMod_ofZMod] using h
    have hab_eq : ab = ab' := by
      have hA := (mdsCoord_eq_iff_mdsSolve hodd h23 ab (mdsCoord (π.symm 2) ab') (mdsCoord (π.symm 3) ab')).1 ⟨hk0, hk1⟩
      have hB := (mdsCoord_eq_iff_mdsSolve hodd h23 ab' (mdsCoord (π.symm 2) ab') (mdsCoord (π.symm 3) ab')).1 ⟨rfl, rfl⟩
      exact hA.trans hB.symm
    have hu_eq := (mdsCoord_eq_iff_mdsSolve hodd h01 ab (toZMod (u 0)) (toZMod (u 1))).2 rfl
    have hu'_eq := (mdsCoord_eq_iff_mdsSolve hodd h01 ab' (toZMod (u' 0)) (toZMod (u' 1))).2 rfl
    rw [hab_eq] at hu_eq
    funext k
    apply toZMod_injective
    fin_cases k
    · exact hu_eq.1.symm.trans hu'_eq.1
    · exact hu_eq.2.symm.trans hu'_eq.2
  · rw [card_config]
    push_cast
    simp [star_inv₀]
    ring

theorem ame_4_3_exists : ExistsAME 4 3 :=
  ame_4_odd_exists (by decide) ⟨1, rfl⟩




end OpenQuantumProblem35
end
