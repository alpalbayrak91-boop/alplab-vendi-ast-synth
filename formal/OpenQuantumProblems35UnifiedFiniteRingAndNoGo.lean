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





/-! ## 2. Higuchi--Sudbery No-Go Theorem (`¬ ExistsAME 4 2`) via Rains Shadow Identity -/

lemma rains_complex_shadow_eval (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : ℂ)
    (h_0_0_0 : (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) = (1 / 4 : ℂ)) (h_0_0_1 : (a0 * b4 + a1 * b5 + a2 * b6 + a3 * b7) = (0 : ℂ)) (h_0_0_2 : (a0 * b8 + a1 * b9 + a2 * b10 + a3 * b11) = (0 : ℂ)) (h_0_0_3 : (a0 * b12 + a1 * b13 + a2 * b14 + a3 * b15) = (0 : ℂ)) (h_0_1_0 : (a4 * b0 + a5 * b1 + a6 * b2 + a7 * b3) = (0 : ℂ)) (h_0_1_1 : (a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7) = (1 / 4 : ℂ)) (h_0_1_2 : (a4 * b8 + a5 * b9 + a6 * b10 + a7 * b11) = (0 : ℂ)) (h_0_1_3 : (a4 * b12 + a5 * b13 + a6 * b14 + a7 * b15) = (0 : ℂ)) (h_0_2_0 : (a8 * b0 + a9 * b1 + a10 * b2 + a11 * b3) = (0 : ℂ)) (h_0_2_1 : (a8 * b4 + a9 * b5 + a10 * b6 + a11 * b7) = (0 : ℂ)) (h_0_2_2 : (a8 * b8 + a9 * b9 + a10 * b10 + a11 * b11) = (1 / 4 : ℂ)) (h_0_2_3 : (a8 * b12 + a9 * b13 + a10 * b14 + a11 * b15) = (0 : ℂ)) (h_0_3_0 : (a12 * b0 + a13 * b1 + a14 * b2 + a15 * b3) = (0 : ℂ)) (h_0_3_1 : (a12 * b4 + a13 * b5 + a14 * b6 + a15 * b7) = (0 : ℂ)) (h_0_3_2 : (a12 * b8 + a13 * b9 + a14 * b10 + a15 * b11) = (0 : ℂ)) (h_0_3_3 : (a12 * b12 + a13 * b13 + a14 * b14 + a15 * b15) = (1 / 4 : ℂ)) (h_1_0_0 : (a0 * b0 + a1 * b1 + a4 * b4 + a5 * b5) = (1 / 4 : ℂ)) (h_1_0_1 : (a0 * b2 + a1 * b3 + a4 * b6 + a5 * b7) = (0 : ℂ)) (h_1_0_2 : (a0 * b8 + a1 * b9 + a4 * b12 + a5 * b13) = (0 : ℂ)) (h_1_0_3 : (a0 * b10 + a1 * b11 + a4 * b14 + a5 * b15) = (0 : ℂ)) (h_1_1_0 : (a2 * b0 + a3 * b1 + a6 * b4 + a7 * b5) = (0 : ℂ)) (h_1_1_1 : (a2 * b2 + a3 * b3 + a6 * b6 + a7 * b7) = (1 / 4 : ℂ)) (h_1_1_2 : (a2 * b8 + a3 * b9 + a6 * b12 + a7 * b13) = (0 : ℂ)) (h_1_1_3 : (a2 * b10 + a3 * b11 + a6 * b14 + a7 * b15) = (0 : ℂ)) (h_1_2_0 : (a8 * b0 + a9 * b1 + a12 * b4 + a13 * b5) = (0 : ℂ)) (h_1_2_1 : (a8 * b2 + a9 * b3 + a12 * b6 + a13 * b7) = (0 : ℂ)) (h_1_2_2 : (a8 * b8 + a9 * b9 + a12 * b12 + a13 * b13) = (1 / 4 : ℂ)) (h_1_2_3 : (a8 * b10 + a9 * b11 + a12 * b14 + a13 * b15) = (0 : ℂ)) (h_1_3_0 : (a10 * b0 + a11 * b1 + a14 * b4 + a15 * b5) = (0 : ℂ)) (h_1_3_1 : (a10 * b2 + a11 * b3 + a14 * b6 + a15 * b7) = (0 : ℂ)) (h_1_3_2 : (a10 * b8 + a11 * b9 + a14 * b12 + a15 * b13) = (0 : ℂ)) (h_1_3_3 : (a10 * b10 + a11 * b11 + a14 * b14 + a15 * b15) = (1 / 4 : ℂ)) (h_2_0_0 : (a0 * b0 + a2 * b2 + a4 * b4 + a6 * b6) = (1 / 4 : ℂ)) (h_2_0_1 : (a0 * b1 + a2 * b3 + a4 * b5 + a6 * b7) = (0 : ℂ)) (h_2_0_2 : (a0 * b8 + a2 * b10 + a4 * b12 + a6 * b14) = (0 : ℂ)) (h_2_0_3 : (a0 * b9 + a2 * b11 + a4 * b13 + a6 * b15) = (0 : ℂ)) (h_2_1_0 : (a1 * b0 + a3 * b2 + a5 * b4 + a7 * b6) = (0 : ℂ)) (h_2_1_1 : (a1 * b1 + a3 * b3 + a5 * b5 + a7 * b7) = (1 / 4 : ℂ)) (h_2_1_2 : (a1 * b8 + a3 * b10 + a5 * b12 + a7 * b14) = (0 : ℂ)) (h_2_1_3 : (a1 * b9 + a3 * b11 + a5 * b13 + a7 * b15) = (0 : ℂ)) (h_2_2_0 : (a8 * b0 + a10 * b2 + a12 * b4 + a14 * b6) = (0 : ℂ)) (h_2_2_1 : (a8 * b1 + a10 * b3 + a12 * b5 + a14 * b7) = (0 : ℂ)) (h_2_2_2 : (a8 * b8 + a10 * b10 + a12 * b12 + a14 * b14) = (1 / 4 : ℂ)) (h_2_2_3 : (a8 * b9 + a10 * b11 + a12 * b13 + a14 * b15) = (0 : ℂ)) (h_2_3_0 : (a9 * b0 + a11 * b2 + a13 * b4 + a15 * b6) = (0 : ℂ)) (h_2_3_1 : (a9 * b1 + a11 * b3 + a13 * b5 + a15 * b7) = (0 : ℂ)) (h_2_3_2 : (a9 * b8 + a11 * b10 + a13 * b12 + a15 * b14) = (0 : ℂ)) (h_2_3_3 : (a9 * b9 + a11 * b11 + a13 * b13 + a15 * b15) = (1 / 4 : ℂ)) :
    (2 * ((a0 * a15) + -(a1 * a14) + -(a2 * a13) + (a3 * a12) + -(a4 * a11) + (a5 * a10) + (a6 * a9) + -(a7 * a8))) * (2 * ((b0 * b15) + -(b1 * b14) + -(b2 * b13) + (b3 * b12) + -(b4 * b11) + (b5 * b10) + (b6 * b9) + -(b7 * b8))) = (-(1 / 2) : ℂ) := by
  let g0_00 : ℂ := (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3)
  let g0_01 : ℂ := (a0 * b4 + a1 * b5 + a2 * b6 + a3 * b7)
  let g0_02 : ℂ := (a0 * b8 + a1 * b9 + a2 * b10 + a3 * b11)
  let g0_03 : ℂ := (a0 * b12 + a1 * b13 + a2 * b14 + a3 * b15)
  let g0_10 : ℂ := (a4 * b0 + a5 * b1 + a6 * b2 + a7 * b3)
  let g0_11 : ℂ := (a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7)
  let g0_12 : ℂ := (a4 * b8 + a5 * b9 + a6 * b10 + a7 * b11)
  let g0_13 : ℂ := (a4 * b12 + a5 * b13 + a6 * b14 + a7 * b15)
  let g0_20 : ℂ := (a8 * b0 + a9 * b1 + a10 * b2 + a11 * b3)
  let g0_21 : ℂ := (a8 * b4 + a9 * b5 + a10 * b6 + a11 * b7)
  let g0_22 : ℂ := (a8 * b8 + a9 * b9 + a10 * b10 + a11 * b11)
  let g0_23 : ℂ := (a8 * b12 + a9 * b13 + a10 * b14 + a11 * b15)
  let g0_30 : ℂ := (a12 * b0 + a13 * b1 + a14 * b2 + a15 * b3)
  let g0_31 : ℂ := (a12 * b4 + a13 * b5 + a14 * b6 + a15 * b7)
  let g0_32 : ℂ := (a12 * b8 + a13 * b9 + a14 * b10 + a15 * b11)
  let g0_33 : ℂ := (a12 * b12 + a13 * b13 + a14 * b14 + a15 * b15)
  let g1_00 : ℂ := (a0 * b0 + a1 * b1 + a4 * b4 + a5 * b5)
  let g1_01 : ℂ := (a0 * b2 + a1 * b3 + a4 * b6 + a5 * b7)
  let g1_02 : ℂ := (a0 * b8 + a1 * b9 + a4 * b12 + a5 * b13)
  let g1_03 : ℂ := (a0 * b10 + a1 * b11 + a4 * b14 + a5 * b15)
  let g1_10 : ℂ := (a2 * b0 + a3 * b1 + a6 * b4 + a7 * b5)
  let g1_11 : ℂ := (a2 * b2 + a3 * b3 + a6 * b6 + a7 * b7)
  let g1_12 : ℂ := (a2 * b8 + a3 * b9 + a6 * b12 + a7 * b13)
  let g1_13 : ℂ := (a2 * b10 + a3 * b11 + a6 * b14 + a7 * b15)
  let g1_20 : ℂ := (a8 * b0 + a9 * b1 + a12 * b4 + a13 * b5)
  let g1_21 : ℂ := (a8 * b2 + a9 * b3 + a12 * b6 + a13 * b7)
  let g1_22 : ℂ := (a8 * b8 + a9 * b9 + a12 * b12 + a13 * b13)
  let g1_23 : ℂ := (a8 * b10 + a9 * b11 + a12 * b14 + a13 * b15)
  let g1_30 : ℂ := (a10 * b0 + a11 * b1 + a14 * b4 + a15 * b5)
  let g1_31 : ℂ := (a10 * b2 + a11 * b3 + a14 * b6 + a15 * b7)
  let g1_32 : ℂ := (a10 * b8 + a11 * b9 + a14 * b12 + a15 * b13)
  let g1_33 : ℂ := (a10 * b10 + a11 * b11 + a14 * b14 + a15 * b15)
  let g2_00 : ℂ := (a0 * b0 + a2 * b2 + a4 * b4 + a6 * b6)
  let g2_01 : ℂ := (a0 * b1 + a2 * b3 + a4 * b5 + a6 * b7)
  let g2_02 : ℂ := (a0 * b8 + a2 * b10 + a4 * b12 + a6 * b14)
  let g2_03 : ℂ := (a0 * b9 + a2 * b11 + a4 * b13 + a6 * b15)
  let g2_10 : ℂ := (a1 * b0 + a3 * b2 + a5 * b4 + a7 * b6)
  let g2_11 : ℂ := (a1 * b1 + a3 * b3 + a5 * b5 + a7 * b7)
  let g2_12 : ℂ := (a1 * b8 + a3 * b10 + a5 * b12 + a7 * b14)
  let g2_13 : ℂ := (a1 * b9 + a3 * b11 + a5 * b13 + a7 * b15)
  let g2_20 : ℂ := (a8 * b0 + a10 * b2 + a12 * b4 + a14 * b6)
  let g2_21 : ℂ := (a8 * b1 + a10 * b3 + a12 * b5 + a14 * b7)
  let g2_22 : ℂ := (a8 * b8 + a10 * b10 + a12 * b12 + a14 * b14)
  let g2_23 : ℂ := (a8 * b9 + a10 * b11 + a12 * b13 + a14 * b15)
  let g2_30 : ℂ := (a9 * b0 + a11 * b2 + a13 * b4 + a15 * b6)
  let g2_31 : ℂ := (a9 * b1 + a11 * b3 + a13 * b5 + a15 * b7)
  let g2_32 : ℂ := (a9 * b8 + a11 * b10 + a13 * b12 + a15 * b14)
  let g2_33 : ℂ := (a9 * b9 + a11 * b11 + a13 * b13 + a15 * b15)
  have hid : (2 * ((a0 * a15) + -(a1 * a14) + -(a2 * a13) + (a3 * a12) + -(a4 * a11) + (a5 * a10) + (a6 * a9) + -(a7 * a8))) * (2 * ((b0 * b15) + -(b1 * b14) + -(b2 * b13) + (b3 * b12) + -(b4 * b11) + (b5 * b10) + (b6 * b9) + -(b7 * b8))) =
      2 * (g0_00 + g0_11 + g0_22 + g0_33) ^ 2 - 2 * (((g0_00 + g0_11) * (g0_00 + g0_11) + (g0_02 + g0_13) * (g0_20 + g0_31) + (g0_20 + g0_31) * (g0_02 + g0_13) + (g0_22 + g0_33) * (g0_22 + g0_33)) + ((g0_00 + g0_22) * (g0_00 + g0_22) + (g0_01 + g0_23) * (g0_10 + g0_32) + (g0_10 + g0_32) * (g0_01 + g0_23) + (g0_11 + g0_33) * (g0_11 + g0_33)) + ((g1_00 + g1_22) * (g1_00 + g1_22) + (g1_01 + g1_23) * (g1_10 + g1_32) + (g1_10 + g1_32) * (g1_01 + g1_23) + (g1_11 + g1_33) * (g1_11 + g1_33)) + ((g2_00 + g2_22) * (g2_00 + g2_22) + (g2_01 + g2_23) * (g2_10 + g2_32) + (g2_10 + g2_32) * (g2_01 + g2_23) + (g2_11 + g2_33) * (g2_11 + g2_33))) +
        2 * ((g0_00 * g0_00 + g0_01 * g0_10 + g0_02 * g0_20 + g0_03 * g0_30 + g0_10 * g0_01 + g0_11 * g0_11 + g0_12 * g0_21 + g0_13 * g0_31 + g0_20 * g0_02 + g0_21 * g0_12 + g0_22 * g0_22 + g0_23 * g0_32 + g0_30 * g0_03 + g0_31 * g0_13 + g0_32 * g0_23 + g0_33 * g0_33) + (g1_00 * g1_00 + g1_01 * g1_10 + g1_02 * g1_20 + g1_03 * g1_30 + g1_10 * g1_01 + g1_11 * g1_11 + g1_12 * g1_21 + g1_13 * g1_31 + g1_20 * g1_02 + g1_21 * g1_12 + g1_22 * g1_22 + g1_23 * g1_32 + g1_30 * g1_03 + g1_31 * g1_13 + g1_32 * g1_23 + g1_33 * g1_33) + (g2_00 * g2_00 + g2_01 * g2_10 + g2_02 * g2_20 + g2_03 * g2_30 + g2_10 * g2_01 + g2_11 * g2_11 + g2_12 * g2_21 + g2_13 * g2_31 + g2_20 * g2_02 + g2_21 * g2_12 + g2_22 * g2_22 + g2_23 * g2_32 + g2_30 * g2_03 + g2_31 * g2_13 + g2_32 * g2_23 + g2_33 * g2_33)) := by
    dsimp only [g0_00, g0_01, g0_02, g0_03, g0_10, g0_11, g0_12, g0_13, g0_20, g0_21, g0_22, g0_23, g0_30, g0_31, g0_32, g0_33,
      g1_00, g1_01, g1_02, g1_03, g1_10, g1_11, g1_12, g1_13, g1_20, g1_21, g1_22, g1_23, g1_30, g1_31, g1_32, g1_33,
      g2_00, g2_01, g2_02, g2_03, g2_10, g2_11, g2_12, g2_13, g2_20, g2_21, g2_22, g2_23, g2_30, g2_31, g2_32, g2_33]
    ring
  have hg0_00 : g0_00 = (1 / 4 : ℂ) := h_0_0_0
  have hg0_01 : g0_01 = (0 : ℂ) := h_0_0_1
  have hg0_02 : g0_02 = (0 : ℂ) := h_0_0_2
  have hg0_03 : g0_03 = (0 : ℂ) := h_0_0_3
  have hg0_10 : g0_10 = (0 : ℂ) := h_0_1_0
  have hg0_11 : g0_11 = (1 / 4 : ℂ) := h_0_1_1
  have hg0_12 : g0_12 = (0 : ℂ) := h_0_1_2
  have hg0_13 : g0_13 = (0 : ℂ) := h_0_1_3
  have hg0_20 : g0_20 = (0 : ℂ) := h_0_2_0
  have hg0_21 : g0_21 = (0 : ℂ) := h_0_2_1
  have hg0_22 : g0_22 = (1 / 4 : ℂ) := h_0_2_2
  have hg0_23 : g0_23 = (0 : ℂ) := h_0_2_3
  have hg0_30 : g0_30 = (0 : ℂ) := h_0_3_0
  have hg0_31 : g0_31 = (0 : ℂ) := h_0_3_1
  have hg0_32 : g0_32 = (0 : ℂ) := h_0_3_2
  have hg0_33 : g0_33 = (1 / 4 : ℂ) := h_0_3_3
  have hg1_00 : g1_00 = (1 / 4 : ℂ) := h_1_0_0
  have hg1_01 : g1_01 = (0 : ℂ) := h_1_0_1
  have hg1_02 : g1_02 = (0 : ℂ) := h_1_0_2
  have hg1_03 : g1_03 = (0 : ℂ) := h_1_0_3
  have hg1_10 : g1_10 = (0 : ℂ) := h_1_1_0
  have hg1_11 : g1_11 = (1 / 4 : ℂ) := h_1_1_1
  have hg1_12 : g1_12 = (0 : ℂ) := h_1_1_2
  have hg1_13 : g1_13 = (0 : ℂ) := h_1_1_3
  have hg1_20 : g1_20 = (0 : ℂ) := h_1_2_0
  have hg1_21 : g1_21 = (0 : ℂ) := h_1_2_1
  have hg1_22 : g1_22 = (1 / 4 : ℂ) := h_1_2_2
  have hg1_23 : g1_23 = (0 : ℂ) := h_1_2_3
  have hg1_30 : g1_30 = (0 : ℂ) := h_1_3_0
  have hg1_31 : g1_31 = (0 : ℂ) := h_1_3_1
  have hg1_32 : g1_32 = (0 : ℂ) := h_1_3_2
  have hg1_33 : g1_33 = (1 / 4 : ℂ) := h_1_3_3
  have hg2_00 : g2_00 = (1 / 4 : ℂ) := h_2_0_0
  have hg2_01 : g2_01 = (0 : ℂ) := h_2_0_1
  have hg2_02 : g2_02 = (0 : ℂ) := h_2_0_2
  have hg2_03 : g2_03 = (0 : ℂ) := h_2_0_3
  have hg2_10 : g2_10 = (0 : ℂ) := h_2_1_0
  have hg2_11 : g2_11 = (1 / 4 : ℂ) := h_2_1_1
  have hg2_12 : g2_12 = (0 : ℂ) := h_2_1_2
  have hg2_13 : g2_13 = (0 : ℂ) := h_2_1_3
  have hg2_20 : g2_20 = (0 : ℂ) := h_2_2_0
  have hg2_21 : g2_21 = (0 : ℂ) := h_2_2_1
  have hg2_22 : g2_22 = (1 / 4 : ℂ) := h_2_2_2
  have hg2_23 : g2_23 = (0 : ℂ) := h_2_2_3
  have hg2_30 : g2_30 = (0 : ℂ) := h_2_3_0
  have hg2_31 : g2_31 = (0 : ℂ) := h_2_3_1
  have hg2_32 : g2_32 = (0 : ℂ) := h_2_3_2
  have hg2_33 : g2_33 = (1 / 4 : ℂ) := h_2_3_3
  rw [hid, hg0_00, hg0_01, hg0_02, hg0_03, hg0_10, hg0_11, hg0_12, hg0_13, hg0_20, hg0_21, hg0_22, hg0_23, hg0_30, hg0_31, hg0_32, hg0_33, hg1_00, hg1_01, hg1_02, hg1_03, hg1_10, hg1_11, hg1_12, hg1_13, hg1_20, hg1_21, hg1_22, hg1_23, hg1_30, hg1_31, hg1_32, hg1_33, hg2_00, hg2_01, hg2_02, hg2_03, hg2_10, hg2_11, hg2_12, hg2_13, hg2_20, hg2_21, hg2_22, hg2_23, hg2_30, hg2_31, hg2_32, hg2_33]
  norm_num

def cfg2 (b0 b1 : Fin 2) : Config 2 2 :=
  fun k => if k.1 = 0 then b0 else b1

def cfg4 (b0 b1 b2 b3 : Fin 2) : Config 4 2 :=
  fun k => if k.1 = 0 then b0 else if k.1 = 1 then b1 else if k.1 = 2 then b2 else b3

lemma sum_config2 (f : Config (4 - 2) 2 → ℂ) :
    (∑ z : Config (4 - 2) 2, f z) =
      f (cfg2 0 0) + f (cfg2 0 1) + f (cfg2 1 0) + f (cfg2 1 1) := by
  let e : (Fin 2 × Fin 2) ≃ Config (4 - 2) 2 :=
    { toFun := fun p => cfg2 p.1 p.2
      invFun := fun z => (z 0, z 1)
      left_inv := fun ⟨a, b⟩ => by simp [cfg2]
      right_inv := fun z => by funext k; fin_cases k <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_mk]
  ring

lemma perm0_combine (u0 u1 z0 z1 : Fin 2) :
    permuteConfig (Equiv.refl (Fin 4))
      (combineFirst (n := 4) (d := 2) 2 (by decide) (cfg2 u0 u1) (cfg2 z0 z1)) =
      cfg4 u0 u1 z0 z1 := by
  funext k; fin_cases k <;> rfl

def perm1 : Equiv.Perm (Fin 4) :=
  { toFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 3
    invFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 3
    left_inv := fun k => by fin_cases k <;> rfl
    right_inv := fun k => by fin_cases k <;> rfl }

def perm2 : Equiv.Perm (Fin 4) :=
  { toFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 2 else if k.1 = 2 then 3 else 1
    invFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 3 else if k.1 = 2 then 1 else 2
    left_inv := fun k => by fin_cases k <;> rfl
    right_inv := fun k => by fin_cases k <;> rfl }

lemma perm1_combine (u0 u1 z0 z1 : Fin 2) :
    permuteConfig perm1
      (combineFirst (n := 4) (d := 2) 2 (by decide) (cfg2 u0 u1) (cfg2 z0 z1)) =
      cfg4 u0 z0 u1 z1 := by
  funext k; fin_cases k <;> rfl

lemma perm2_combine (u0 u1 z0 z1 : Fin 2) :
    permuteConfig perm2
      (combineFirst (n := 4) (d := 2) 2 (by decide) (cfg2 u0 u1) (cfg2 z0 z1)) =
      cfg4 u0 z0 z1 u1 := by
  funext k; fin_cases k <;> rfl

lemma cfg2_eq_iff (a0 a1 b0 b1 : Fin 2) : cfg2 a0 a1 = cfg2 b0 b1 ↔ (a0 = b0 ∧ a1 = b1) := by
  constructor
  · intro h; exact ⟨congrArg (fun f => f 0) h, congrArg (fun f => f 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma mm_diag (u0 u1 : Fin 2) : maximallyMixed 2 2 (cfg2 u0 u1) (cfg2 u0 u1) = (1 / 4 : ℂ) := by
  simp [maximallyMixed]

lemma mm_off {u0 u1 v0 v1 : Fin 2} (h : ¬(u0 = v0 ∧ u1 = v1)) :
    maximallyMixed 2 2 (cfg2 u0 u1) (cfg2 v0 v1) = 0 := by
  have hc : cfg2 u0 u1 ≠ cfg2 v0 v1 := mt (cfg2_eq_iff u0 u1 v0 v1).1 h
  simp [maximallyMixed, hc]

lemma extract_red0_diag (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState (Equiv.refl (Fin 4)) ψ))
    (u0 u1 : Fin 2) :
    ψ (cfg4 u0 u1 0 0) * star (ψ (cfg4 u0 u1 0 0)) +
      ψ (cfg4 u0 u1 0 1) * star (ψ (cfg4 u0 u1 0 1)) +
      ψ (cfg4 u0 u1 1 0) * star (ψ (cfg4 u0 u1 1 0)) +
      ψ (cfg4 u0 u1 1 1) * star (ψ (cfg4 u0 u1 1 1)) = (1 / 4 : ℂ) := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 u0 u1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm0_combine] at heq
  exact heq.trans (mm_diag u0 u1)

lemma extract_red0_off (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState (Equiv.refl (Fin 4)) ψ))
    (u0 u1 v0 v1 : Fin 2) (hne : ¬(u0 = v0 ∧ u1 = v1)) :
    ψ (cfg4 u0 u1 0 0) * star (ψ (cfg4 v0 v1 0 0)) +
      ψ (cfg4 u0 u1 0 1) * star (ψ (cfg4 v0 v1 0 1)) +
      ψ (cfg4 u0 u1 1 0) * star (ψ (cfg4 v0 v1 1 0)) +
      ψ (cfg4 u0 u1 1 1) * star (ψ (cfg4 v0 v1 1 1)) = 0 := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 v0 v1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm0_combine] at heq
  exact heq.trans (mm_off hne)

lemma extract_red1_diag (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm1 ψ))
    (u0 u1 : Fin 2) :
    ψ (cfg4 u0 0 u1 0) * star (ψ (cfg4 u0 0 u1 0)) +
      ψ (cfg4 u0 0 u1 1) * star (ψ (cfg4 u0 0 u1 1)) +
      ψ (cfg4 u0 1 u1 0) * star (ψ (cfg4 u0 1 u1 0)) +
      ψ (cfg4 u0 1 u1 1) * star (ψ (cfg4 u0 1 u1 1)) = (1 / 4 : ℂ) := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 u0 u1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm1_combine] at heq
  exact heq.trans (mm_diag u0 u1)

lemma extract_red1_off (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm1 ψ))
    (u0 u1 v0 v1 : Fin 2) (hne : ¬(u0 = v0 ∧ u1 = v1)) :
    ψ (cfg4 u0 0 u1 0) * star (ψ (cfg4 v0 0 v1 0)) +
      ψ (cfg4 u0 0 u1 1) * star (ψ (cfg4 v0 0 v1 1)) +
      ψ (cfg4 u0 1 u1 0) * star (ψ (cfg4 v0 1 v1 0)) +
      ψ (cfg4 u0 1 u1 1) * star (ψ (cfg4 v0 1 v1 1)) = 0 := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 v0 v1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm1_combine] at heq
  exact heq.trans (mm_off hne)

lemma extract_red2_diag (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm2 ψ))
    (u0 u1 : Fin 2) :
    ψ (cfg4 u0 0 0 u1) * star (ψ (cfg4 u0 0 0 u1)) +
      ψ (cfg4 u0 0 1 u1) * star (ψ (cfg4 u0 0 1 u1)) +
      ψ (cfg4 u0 1 0 u1) * star (ψ (cfg4 u0 1 0 u1)) +
      ψ (cfg4 u0 1 1 u1) * star (ψ (cfg4 u0 1 1 u1)) = (1 / 4 : ℂ) := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 u0 u1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm2_combine] at heq
  exact heq.trans (mm_diag u0 u1)

lemma extract_red2_off (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm2 ψ))
    (u0 u1 v0 v1 : Fin 2) (hne : ¬(u0 = v0 ∧ u1 = v1)) :
    ψ (cfg4 u0 0 0 u1) * star (ψ (cfg4 v0 0 0 v1)) +
      ψ (cfg4 u0 0 1 u1) * star (ψ (cfg4 v0 0 1 v1)) +
      ψ (cfg4 u0 1 0 u1) * star (ψ (cfg4 v0 1 0 v1)) +
      ψ (cfg4 u0 1 1 u1) * star (ψ (cfg4 v0 1 1 v1)) = 0 := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 v0 v1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm2_combine] at heq
  exact heq.trans (mm_off hne)

theorem ame_4_2_not_exists : ¬ ExistsAME 4 2 := by
  rintro ⟨ψ, hAME⟩
  have hr0 := hAME.2 (Equiv.refl (Fin 4))
  have hr1 := hAME.2 perm1
  have hr2 := hAME.2 perm2
  have hprod := rains_complex_shadow_eval (ψ (cfg4 0 0 0 0)) (ψ (cfg4 0 0 0 1)) (ψ (cfg4 0 0 1 0)) (ψ (cfg4 0 0 1 1)) (ψ (cfg4 0 1 0 0)) (ψ (cfg4 0 1 0 1)) (ψ (cfg4 0 1 1 0)) (ψ (cfg4 0 1 1 1)) (ψ (cfg4 1 0 0 0)) (ψ (cfg4 1 0 0 1)) (ψ (cfg4 1 0 1 0)) (ψ (cfg4 1 0 1 1)) (ψ (cfg4 1 1 0 0)) (ψ (cfg4 1 1 0 1)) (ψ (cfg4 1 1 1 0)) (ψ (cfg4 1 1 1 1)) (star (ψ (cfg4 0 0 0 0))) (star (ψ (cfg4 0 0 0 1))) (star (ψ (cfg4 0 0 1 0))) (star (ψ (cfg4 0 0 1 1))) (star (ψ (cfg4 0 1 0 0))) (star (ψ (cfg4 0 1 0 1))) (star (ψ (cfg4 0 1 1 0))) (star (ψ (cfg4 0 1 1 1))) (star (ψ (cfg4 1 0 0 0))) (star (ψ (cfg4 1 0 0 1))) (star (ψ (cfg4 1 0 1 0))) (star (ψ (cfg4 1 0 1 1))) (star (ψ (cfg4 1 1 0 0))) (star (ψ (cfg4 1 1 0 1))) (star (ψ (cfg4 1 1 1 0))) (star (ψ (cfg4 1 1 1 1))) (extract_red0_diag ψ hr0 0 0) (extract_red0_off ψ hr0 0 0 0 1 (by decide)) (extract_red0_off ψ hr0 0 0 1 0 (by decide)) (extract_red0_off ψ hr0 0 0 1 1 (by decide)) (extract_red0_off ψ hr0 0 1 0 0 (by decide)) (extract_red0_diag ψ hr0 0 1) (extract_red0_off ψ hr0 0 1 1 0 (by decide)) (extract_red0_off ψ hr0 0 1 1 1 (by decide)) (extract_red0_off ψ hr0 1 0 0 0 (by decide)) (extract_red0_off ψ hr0 1 0 0 1 (by decide)) (extract_red0_diag ψ hr0 1 0) (extract_red0_off ψ hr0 1 0 1 1 (by decide)) (extract_red0_off ψ hr0 1 1 0 0 (by decide)) (extract_red0_off ψ hr0 1 1 0 1 (by decide)) (extract_red0_off ψ hr0 1 1 1 0 (by decide)) (extract_red0_diag ψ hr0 1 1) (extract_red1_diag ψ hr1 0 0) (extract_red1_off ψ hr1 0 0 0 1 (by decide)) (extract_red1_off ψ hr1 0 0 1 0 (by decide)) (extract_red1_off ψ hr1 0 0 1 1 (by decide)) (extract_red1_off ψ hr1 0 1 0 0 (by decide)) (extract_red1_diag ψ hr1 0 1) (extract_red1_off ψ hr1 0 1 1 0 (by decide)) (extract_red1_off ψ hr1 0 1 1 1 (by decide)) (extract_red1_off ψ hr1 1 0 0 0 (by decide)) (extract_red1_off ψ hr1 1 0 0 1 (by decide)) (extract_red1_diag ψ hr1 1 0) (extract_red1_off ψ hr1 1 0 1 1 (by decide)) (extract_red1_off ψ hr1 1 1 0 0 (by decide)) (extract_red1_off ψ hr1 1 1 0 1 (by decide)) (extract_red1_off ψ hr1 1 1 1 0 (by decide)) (extract_red1_diag ψ hr1 1 1) (extract_red2_diag ψ hr2 0 0) (extract_red2_off ψ hr2 0 0 0 1 (by decide)) (extract_red2_off ψ hr2 0 0 1 0 (by decide)) (extract_red2_off ψ hr2 0 0 1 1 (by decide)) (extract_red2_off ψ hr2 0 1 0 0 (by decide)) (extract_red2_diag ψ hr2 0 1) (extract_red2_off ψ hr2 0 1 1 0 (by decide)) (extract_red2_off ψ hr2 0 1 1 1 (by decide)) (extract_red2_off ψ hr2 1 0 0 0 (by decide)) (extract_red2_off ψ hr2 1 0 0 1 (by decide)) (extract_red2_diag ψ hr2 1 0) (extract_red2_off ψ hr2 1 0 1 1 (by decide)) (extract_red2_off ψ hr2 1 1 0 0 (by decide)) (extract_red2_off ψ hr2 1 1 0 1 (by decide)) (extract_red2_off ψ hr2 1 1 1 0 (by decide)) (extract_red2_diag ψ hr2 1 1)
  let Z : ℂ := 2 * (
    (ψ (cfg4 0 0 0 0) * ψ (cfg4 1 1 1 1)) +
    -(ψ (cfg4 0 0 0 1) * ψ (cfg4 1 1 1 0)) +
    -(ψ (cfg4 0 0 1 0) * ψ (cfg4 1 1 0 1)) +
    (ψ (cfg4 0 0 1 1) * ψ (cfg4 1 1 0 0)) +
    -(ψ (cfg4 0 1 0 0) * ψ (cfg4 1 0 1 1)) +
    (ψ (cfg4 0 1 0 1) * ψ (cfg4 1 0 1 0)) +
    (ψ (cfg4 0 1 1 0) * ψ (cfg4 1 0 0 1)) +
    -(ψ (cfg4 0 1 1 1) * ψ (cfg4 1 0 0 0)))
  have hstarZ : star Z = 2 * (
    (star (ψ (cfg4 0 0 0 0)) * star (ψ (cfg4 1 1 1 1))) +
    -(star (ψ (cfg4 0 0 0 1)) * star (ψ (cfg4 1 1 1 0))) +
    -(star (ψ (cfg4 0 0 1 0)) * star (ψ (cfg4 1 1 0 1))) +
    (star (ψ (cfg4 0 0 1 1)) * star (ψ (cfg4 1 1 0 0))) +
    -(star (ψ (cfg4 0 1 0 0)) * star (ψ (cfg4 1 0 1 1))) +
    (star (ψ (cfg4 0 1 0 1)) * star (ψ (cfg4 1 0 1 0))) +
    (star (ψ (cfg4 0 1 1 0)) * star (ψ (cfg4 1 0 0 1))) +
    -(star (ψ (cfg4 0 1 1 1)) * star (ψ (cfg4 1 0 0 0)))) := by
    change star (2 * (
    (ψ (cfg4 0 0 0 0) * ψ (cfg4 1 1 1 1)) +
    -(ψ (cfg4 0 0 0 1) * ψ (cfg4 1 1 1 0)) +
    -(ψ (cfg4 0 0 1 0) * ψ (cfg4 1 1 0 1)) +
    (ψ (cfg4 0 0 1 1) * ψ (cfg4 1 1 0 0)) +
    -(ψ (cfg4 0 1 0 0) * ψ (cfg4 1 0 1 1)) +
    (ψ (cfg4 0 1 0 1) * ψ (cfg4 1 0 1 0)) +
    (ψ (cfg4 0 1 1 0) * ψ (cfg4 1 0 0 1)) +
    -(ψ (cfg4 0 1 1 1) * ψ (cfg4 1 0 0 0)))) = _
    simp only [star_mul, star_add, star_neg, star_ofNat]
    ring
  have hZ : Z * star Z = (-(1 / 2) : ℂ) := by
    rw [hstarZ]
    exact hprod
  have hre0 : 0 ≤ (Z * star Z).re := by
    have : Z * star Z = (Complex.normSq Z : ℂ) := Complex.mul_conj Z
    rw [this, Complex.ofReal_re]
    exact Complex.normSq_nonneg Z
  have hre_neg : (Z * star Z).re = -(1 / 2 : ℝ) := by
    rw [hZ]
    norm_num
  linarith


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

theorem ame_4_3_exists_explicit : ExistsAME 4 3 := by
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



#print axioms ame_4_3_exists
#print axioms ame_4_3_exists_explicit
#print axioms ame_4_odd_exists
#print axioms ame_5_2_exists
#print axioms ame_6_2_exists
#print axioms ame_4_2_not_exists

end OpenQuantumProblem35
end
