-- SPDX-License-Identifier: MIT
import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace OpenQuantumProblem23

abbrev StateVector (d : ℕ) := EuclideanSpace ℂ (Fin d)

abbrev mkStateVector {d : ℕ} (ψ : Fin d → ℂ) : StateVector d := WithLp.toLp 2 ψ

instance {d : ℕ} :
    CoeFun (StateVector d) (fun _ => Fin d → ℂ) where
  coe ψ := ψ.ofLp

def IsNormalized {d : ℕ} (ψ : StateVector d) : Prop := ‖ψ‖ = 1

def overlapSq {d : ℕ} (φ ψ : StateVector d) : ℝ :=
  Complex.normSq (∑ i : Fin d, star (φ i) * ψ i)

def HasConstantOverlapSq {d N : ℕ} (c : ℝ) (Φ : Fin N → StateVector d) : Prop :=
  Pairwise fun i j => overlapSq (Φ i) (Φ j) = c

def sicOverlapSq (d : ℕ) : ℝ := (d + 1 : ℝ)⁻¹

def IsSICFamily (d : ℕ) (Φ : Fin (d ^ 2) → StateVector d) : Prop :=
  (∀ i, IsNormalized (Φ i)) ∧ HasConstantOverlapSq (sicOverlapSq d) Φ

def HasSICPOVM (d : ℕ) : Prop :=
  ∃ Φ : Fin (d ^ 2) → StateVector d, IsSICFamily d Φ

def ω : ℂ :=
  ((-(1 : ℝ) / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

def hesseS : ℝ := Real.sqrt (1 / 2)

def vec3 (z₀ z₁ z₂ : ℂ) : StateVector 3 := mkStateVector ![z₀, z₁, z₂]

def hesseFamily : Fin 9 → StateVector 3
  | 0 => vec3 0 (hesseS : ℂ) (-(hesseS : ℂ))
  | 1 => vec3 0 (hesseS : ℂ) (-((hesseS : ℂ) * ω))
  | 2 => vec3 0 (hesseS : ℂ) (-((hesseS : ℂ) * (ω ^ 2)))
  | 3 => vec3 (-(hesseS : ℂ)) 0 (hesseS : ℂ)
  | 4 => vec3 (-((hesseS : ℂ) * ω)) 0 (hesseS : ℂ)
  | 5 => vec3 (-((hesseS : ℂ) * (ω ^ 2))) 0 (hesseS : ℂ)
  | 6 => vec3 (hesseS : ℂ) (-(hesseS : ℂ)) 0
  | 7 => vec3 (hesseS : ℂ) (-((hesseS : ℂ) * ω)) 0
  | _ => vec3 (hesseS : ℂ) (-((hesseS : ℂ) * (ω ^ 2))) 0

lemma sicOverlapSq_three : sicOverlapSq 3 = (1 / 4 : ℝ) := by
  simp [sicOverlapSq]; norm_num

private lemma omega_norm : ‖ω‖ = 1 := by
  rw [Complex.norm_def, ω]
  simp [Complex.normSq_apply]
  have : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [show (-1 / 2 : ℝ) * (-1 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1
    from by nlinarith]

lemma hesseFamily_normalized (i : Fin 9) :
    IsNormalized (hesseFamily i) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sqrt2_pos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have omega2_norm : ‖ω ^ 2‖ = 1 := by rw [norm_pow, omega_norm]; ring
  fin_cases i <;>
    simp [IsNormalized, hesseFamily, vec3, mkStateVector,
      EuclideanSpace.norm_eq, Fin.sum_univ_three, hesseS,
      omega_norm, omega2_norm, abs_of_pos sqrt2_pos]
  all_goals (try (field_simp; linarith [h2]))

private lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sqrt3_pow4 : Real.sqrt 3 ^ 4 = 9 := by
  calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
  _ = 3 ^ 2 := by rw [sqrt3_sq]
  _ = 9 := by norm_num

private lemma hesseS_sq : hesseS ^ 2 = (1 / 2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

private lemma hesseS_pow4 : hesseS ^ 4 = (1 / 4 : ℝ) := by
  calc hesseS ^ 4 = (hesseS ^ 2) ^ 2 := by ring
    _ = (1 / 2 : ℝ) ^ 2 := by rw [hesseS_sq]
    _ = 1 / 4 := by norm_num

private lemma omega_re : ω.re = (-1 / 2 : ℝ) := by simp [ω]
private lemma omega_im : ω.im = Real.sqrt 3 / 2 := by simp [ω]
private lemma omega_sq_re : (ω ^ 2).re = (-1 / 2 : ℝ) := by
  simp [ω, sq, Complex.mul_re]
  ring_nf
  rw [sqrt3_sq]
  norm_num
private lemma omega_sq_im : (ω ^ 2).im = -(Real.sqrt 3 / 2) := by
  simp [ω, sq, Complex.mul_im]
  ring

private lemma overlapSq_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    overlapSq (vec3 a₀ a₁ a₂) (vec3 b₀ b₁ b₂) =
      ((a₀.re * b₀.re + a₀.im * b₀.im) +
        (a₁.re * b₁.re + a₁.im * b₁.im) +
        (a₂.re * b₂.re + a₂.im * b₂.im)) ^ 2 +
      ((a₀.re * b₀.im - a₀.im * b₀.re) +
        (a₁.re * b₁.im - a₁.im * b₁.re) +
        (a₂.re * b₂.im - a₂.im * b₂.re)) ^ 2 := by
  unfold overlapSq vec3 mkStateVector
  rw [Fin.sum_univ_three]
  simp [Complex.normSq_apply, sq]
  ring

private lemma overlapSq_vec3_rot (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    overlapSq (vec3 a₀ a₁ a₂) (vec3 b₀ b₁ b₂) =
      overlapSq (vec3 a₁ a₂ a₀) (vec3 b₁ b₂ b₀) := by
  rw [overlapSq_vec3, overlapSq_vec3]
  ring

private lemma overlapSq_vec3_symm (a₀ a₁ a₂ b₀ b₁ b₂ : ℂ) :
    overlapSq (vec3 a₀ a₁ a₂) (vec3 b₀ b₁ b₂) =
      overlapSq (vec3 b₀ b₁ b₂) (vec3 a₀ a₁ a₂) := by
  rw [overlapSq_vec3, overlapSq_vec3]
  ring

private def hesseTerm (u : Fin 3) : ℂ :=
  match u.val with
  | 0 => -(hesseS : ℂ)
  | 1 => -((hesseS : ℂ) * ω)
  | _ => -((hesseS : ℂ) * (ω ^ 2))

private def hesseBlockVec (b u : Fin 3) : StateVector 3 :=
  match b.val with
  | 0 => vec3 0 (hesseS : ℂ) (hesseTerm u)
  | 1 => vec3 (hesseTerm u) 0 (hesseS : ℂ)
  | _ => vec3 (hesseS : ℂ) (hesseTerm u) 0

private lemma hesseFamily_eq_blockVec (i : Fin 9) :
    hesseFamily i =
      hesseBlockVec ⟨i.val / 3, by omega⟩ ⟨i.val % 3, by omega⟩ := by
  fin_cases i <;> simp [hesseFamily, hesseBlockVec, hesseTerm]

private lemma overlapSq_hesse_intra0 (u v : Fin 3) (huv : u ≠ v) :
    overlapSq (hesseBlockVec 0 u) (hesseBlockVec 0 v) = (1 / 4 : ℝ) := by
  fin_cases u <;> fin_cases v <;>
    (try exact False.elim (huv rfl)) <;>
    ( simp [hesseBlockVec, hesseTerm, overlapSq_vec3, Complex.mul_re, Complex.mul_im,
        omega_re, omega_im, omega_sq_re, omega_sq_im]
      ring_nf
      repeat (first | rw [hesseS_pow4] | rw [hesseS_sq] | rw [sqrt3_pow4] | rw [sqrt3_sq])
      try norm_num )

private lemma overlapSq_hesse_inter01 (u v : Fin 3) :
    overlapSq (hesseBlockVec 0 u) (hesseBlockVec 1 v) = (1 / 4 : ℝ) := by
  fin_cases u <;> fin_cases v <;>
    ( simp [hesseBlockVec, hesseTerm, overlapSq_vec3, Complex.mul_re, Complex.mul_im,
        omega_re, omega_im, omega_sq_re, omega_sq_im]
      ring_nf
      repeat (first | rw [hesseS_pow4] | rw [hesseS_sq] | rw [sqrt3_pow4] | rw [sqrt3_sq])
      try norm_num )

lemma hesseFamily_pairwise :
    HasConstantOverlapSq (sicOverlapSq 3) hesseFamily := by
  intro i j hij
  rw [sicOverlapSq_three, hesseFamily_eq_blockVec i, hesseFamily_eq_blockVec j]
  generalize hbi : (⟨i.val / 3, by omega⟩ : Fin 3) = bi
  generalize hui : (⟨i.val % 3, by omega⟩ : Fin 3) = ui
  generalize hbj : (⟨j.val / 3, by omega⟩ : Fin 3) = bj
  generalize huj : (⟨j.val % 3, by omega⟩ : Fin 3) = uj
  have hne_u : bi = bj → ui ≠ uj := by
    intro hb hu
    have hdiv : i.val / 3 = j.val / 3 := by
      have := congrArg Fin.val (hbi.trans (hb.trans hbj.symm))
      simpa using this
    have hmod : i.val % 3 = j.val % 3 := by
      have := congrArg Fin.val (hui.trans (hu.trans huj.symm))
      simpa using this
    exact hij (Fin.ext (by omega))
  clear hbi hui hbj huj hij i j
  fin_cases bi <;> fin_cases bj
  · exact overlapSq_hesse_intra0 ui uj (hne_u rfl)
  · exact overlapSq_hesse_inter01 ui uj
  · simp only [hesseBlockVec]
    rw [overlapSq_vec3_symm, ← overlapSq_vec3_rot]
    exact overlapSq_hesse_inter01 uj ui
  · simp only [hesseBlockVec]
    rw [overlapSq_vec3_symm]
    exact overlapSq_hesse_inter01 uj ui
  · simp only [hesseBlockVec]
    rw [← overlapSq_vec3_rot, ← overlapSq_vec3_rot]
    exact overlapSq_hesse_intra0 ui uj (hne_u rfl)
  · simp only [hesseBlockVec]
    rw [← overlapSq_vec3_rot, ← overlapSq_vec3_rot]
    exact overlapSq_hesse_inter01 ui uj
  · simp only [hesseBlockVec]
    rw [← overlapSq_vec3_rot]
    exact overlapSq_hesse_inter01 ui uj
  · simp only [hesseBlockVec]
    rw [overlapSq_vec3_symm, ← overlapSq_vec3_rot, ← overlapSq_vec3_rot]
    exact overlapSq_hesse_inter01 uj ui
  · simp only [hesseBlockVec]
    rw [← overlapSq_vec3_rot]
    exact overlapSq_hesse_intra0 ui uj (hne_u rfl)

theorem hasSICPOVM_three : HasSICPOVM 3 :=
  ⟨hesseFamily, hesseFamily_normalized, hesseFamily_pairwise⟩

end OpenQuantumProblem23
end
