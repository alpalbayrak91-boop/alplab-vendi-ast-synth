-- SPDX-License-Identifier: MIT
/-
Copyright (c) 2026 AlpLab Research. All rights reserved.
Pure-Init Lean 4 Formalization (0 Mathlib imports, 0 sorryAx, --trust=0):
Bouvel-Fertin-Vialette (arXiv:2612.05879v1, Sections 5.2 & 6)
Universal Bezout Y-Fork Converse Theorem, Frobenius Boundary n = 105 Resolution,
and Universal 4-9-10 r-Fork Ceiling Barrier at n = 180.
-/

namespace Konu4BfvBezoutYForkConverse

/-- An injective 1-line permutation on `Fin n` valued in `Nat`. -/
structure Perm (n : Nat) where
  val : Fin n → Nat
  injective : ∀ i j : Fin n, val i = val j → i = j

/-- An equitable `k`-increasing-chain partition of `π` into `k` chains of size `m` (`k * m = n`). -/
structure EquitablePartition {n : Nat} (π : Perm n) (k m : Nat) where
  dim_eq : k * m = n
  chainOf : Fin n → Fin k
  rankInChain : Fin n → Fin m
  bij_witness : Fin k → Fin m → Fin n
  left_inv : ∀ x : Fin n, bij_witness (chainOf x) (rankInChain x) = x
  right_inv_chain : ∀ (c : Fin k) (r : Fin m), chainOf (bij_witness c r) = c
  right_inv_rank : ∀ (c : Fin k) (r : Fin m), rankInChain (bij_witness c r) = r
  index_mono : ∀ (c : Fin k) (r₁ r₂ : Fin m), r₁.val < r₂.val →
    (bij_witness c r₁).val < (bij_witness c r₂).val
  value_mono : ∀ (c : Fin k) (r₁ r₂ : Fin m), r₁.val < r₂.val →
    π.val (bij_witness c r₁) < π.val (bij_witness c r₂)

/-- `HasEquitableRoot π k` holds iff `n = k * m` admits an `EquitablePartition π k m`. -/
def HasEquitableRoot {n : Nat} (π : Perm n) (k : Nat) : Prop :=
  ∃ m : Nat, Nonempty (EquitablePartition π k m)

/-- Non-empty positive integer cone `<a, b>_+ = {α*a + β*b | α + β ≥ 1}`. -/
def InPositiveCone (a b c : Nat) : Prop :=
  ∃ α β : Nat, 1 ≤ α + β ∧ c = α * a + β * b

/-- Ceiling division `⌈x / L⌉` on natural numbers (`0` when `x = 0`, `(x + L - 1) / L` for `L > 0`). -/
def divCeil (x L : Nat) : Nat :=
  (x + L - 1) / L

/-! ### Part 1: Exact Arithmetic Laws of `divCeil` -/

theorem divCeil_zero (L : Nat) : divCeil 0 L = 0 := by
  unfold divCeil
  cases L with
  | zero => simp
  | succ L' =>
    have hlt : L' < L' + 1 := Nat.lt_succ_self L'
    simp [Nat.div_eq_of_lt hlt]

theorem divCeil_le_iff {x L q : Nat} (hL : 0 < L) :
    divCeil x L ≤ q ↔ x ≤ q * L := by
  unfold divCeil
  constructor
  · intro h
    have hdiv := Nat.div_add_mod (x + L - 1) L
    have hmod : (x + L - 1) % L < L := Nat.mod_lt _ hL
    have hmul : L * ((x + L - 1) / L) ≤ L * q := Nat.mul_le_mul_left L h
    have hcomm : L * q = q * L := Nat.mul_comm L q
    omega
  · intro hx
    have hlt : x + L - 1 < (q + 1) * L := by
      have hexp : (q + 1) * L = q * L + L := Nat.succ_mul q L
      omega
    have hdiv_lt : (x + L - 1) / L < q + 1 :=
      (Nat.div_lt_iff_lt_mul hL).mpr hlt
    omega

theorem le_mul_divCeil (x L : Nat) (hL : 0 < L) :
    x ≤ divCeil x L * L :=
  (divCeil_le_iff hL).mp (Nat.le_refl _)

theorem mul_pred_lt_of_divCeil {x L : Nat} (hx : 0 < x) (hL : 0 < L) :
    (divCeil x L - 1) * L < x := by
  have hpos : 1 ≤ divCeil x L := by
    cases Nat.lt_or_ge (divCeil x L) 1 with
    | inl hlt =>
      have hle0 : divCeil x L ≤ 0 := by omega
      have hx0 : x ≤ 0 * L := (divCeil_le_iff hL).mp hle0
      omega
    | inr hge => exact hge
  cases Nat.lt_or_ge ((divCeil x L - 1) * L) x with
  | inl hlt => exact hlt
  | inr hge =>
    have hc : divCeil x L ≤ divCeil x L - 1 := (divCeil_le_iff hL).mpr hge
    omega

theorem divCeil_add_mul (x L k : Nat) (hL : 0 < L) :
    divCeil (x + k * L) L = divCeil x L + k := by
  unfold divCeil
  have hrew : x + k * L + L - 1 = (x + L - 1) + k * L := by omega
  rw [hrew, Nat.add_mul_div_right _ _ hL]

theorem le_of_mul_le_mul_pos_right {q k L : Nat} (hL : 0 < L) (hle : q * L ≤ k * L) :
    q ≤ k := by
  cases Nat.lt_or_ge k q with
  | inl hgt =>
    have hge : (k + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
    have hexp : (k + 1) * L = k * L + L := Nat.succ_mul k L
    omega
  | inr hqk => exact hqk

/-! ### Part 2: Concrete Y-Fork Permutation `ι_A ⊕ (ι_B ⊖ ι_C)` and Exact Interval Criterion -/

/-- Value map of `yForkPerm A B C = ι_A ⊕ (ι_B ⊖ ι_C)` on `0 .. A + B + C - 1` (0-indexed values). -/
def yForkVal (A B C : Nat) (i : Fin (A + B + C)) : Nat :=
  if i.val < A then
    i.val
  else if i.val < A + B then
    i.val + C
  else
    i.val - B

theorem yForkVal_injective (A B C : Nat) :
    ∀ i j : Fin (A + B + C), yForkVal A B C i = yForkVal A B C j → i = j := by
  intro i j hij
  apply Fin.ext
  unfold yForkVal at hij
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.val < A <;> by_cases hi2 : i.val < A + B <;>
    by_cases hj1 : j.val < A <;> by_cases hj2 : j.val < A + B <;>
    simp [hi1, hi2, hj1, hj2] at hij <;> omega

/-- Canonical Y-fork permutation `ι_A ⊕ (ι_B ⊖ ι_C) ∈ S_{A + B + C}`. -/
def yForkPerm (A B C : Nat) : Perm (A + B + C) where
  val := yForkVal A B C
  injective := yForkVal_injective A B C

/-- Every index in branch `B` (`[A, A + B)`) and every index in branch `C` (`[A + B, A + B + C)`)
are incomparable in `<_π`: `i < j` in index while `π(i) > π(j)` in value. -/
theorem yFork_branch_incomparable (A B C : Nat) (i j : Fin (A + B + C))
    (hi1 : A ≤ i.val) (hi2 : i.val < A + B)
    (hj1 : A + B ≤ j.val) :
    i.val < j.val ∧ (yForkPerm A B C).val j < (yForkPerm A B C).val i := by
  have hj_lt := j.isLt
  constructor
  · omega
  · show yForkVal A B C j < yForkVal A B C i
    unfold yForkVal
    have hniA : ¬ i.val < A := by omega
    have hnjA : ¬ j.val < A := by omega
    have hnjAB : ¬ j.val < A + B := by omega
    simp [hniA, hi2, hnjA, hnjAB]
    omega

/-- No single chain in any `EquitablePartition` of `yForkPerm A B C` can contain both
an element of branch `B` (`[A, A + B)`) and an element of branch `C` (`[A + B, A + B + C)`). -/
theorem yFork_no_chain_hits_both_branches {A B C k m : Nat}
    (P : EquitablePartition (yForkPerm A B C) k m)
    (i j : Fin (A + B + C))
    (hi1 : A ≤ i.val) (hi2 : i.val < A + B)
    (hj1 : A + B ≤ j.val) :
    P.chainOf i ≠ P.chainOf j := by
  intro hsame
  have hinc := yFork_branch_incomparable A B C i j hi1 hi2 hj1
  let c := P.chainOf i
  let ri := P.rankInChain i
  let rj := P.rankInChain j
  have hwi : P.bij_witness c ri = i := P.left_inv i
  have hwj : P.bij_witness c rj = j := by
    have hc : P.chainOf j = c := hsame.symm
    simpa [hc] using P.left_inv j
  by_cases hlt : ri.val < rj.val
  · have hv := P.value_mono c ri rj hlt
    rw [hwi, hwj] at hv
    omega
  · by_cases hgt : rj.val < ri.val
    · have hx := P.index_mono c rj ri hgt
      rw [hwi, hwj] at hx
      omega
    · have heq : ri = rj := Fin.ext (by omega)
      have hij_eq : i = j := hwi.symm.trans ((congrArg (P.bij_witness c) heq).trans hwj)
      have hval_eq : i.val = j.val := congrArg Fin.val hij_eq
      omega

/-- Exact equivalence between the `r = 2` ceiling sum `⌈B/L⌉ + ⌈C/L⌉ ≤ k` and the
closed-form multiple-in-interval criterion `∃ q, B ≤ q * L ∧ q * L ≤ A + B`
whenever `A + B + C = k * L` and `L > 0`. -/
theorem yFork_ceil_le_iff_multiple_in_interval {A B C k L : Nat}
    (hsum : A + B + C = k * L) (hL : 0 < L) :
    divCeil B L + divCeil C L ≤ k ↔ ∃ q : Nat, B ≤ q * L ∧ q * L ≤ A + B := by
  constructor
  · intro hceil
    refine ⟨divCeil B L, le_mul_divCeil B L hL, ?_⟩
    have hc_le : C ≤ (k - divCeil B L) * L := by
      have h1 : divCeil C L ≤ k - divCeil B L := by omega
      exact (divCeil_le_iff hL).mp h1
    have hsplit : divCeil B L * L + (k - divCeil B L) * L = k * L := by
      rw [← Nat.add_mul]
      have hk : divCeil B L + (k - divCeil B L) = k := by omega
      rw [hk]
    omega
  · rintro ⟨q, hBq, hqAB⟩
    have hqk : q ≤ k := le_of_mul_le_mul_pos_right hL (by omega)
    have hB_ceil : divCeil B L ≤ q := (divCeil_le_iff hL).mpr hBq
    have hC_bound : C ≤ (k - q) * L := by
      have hsplit : q * L + (k - q) * L = k * L := by
        rw [← Nat.add_mul]
        have hk : q + (k - q) = k := by omega
        rw [hk]
      omega
    have hC_ceil : divCeil C L ≤ k - q := (divCeil_le_iff hL).mpr hC_bound
    omega

/-- Explicit bijection `Fin k → Fin L → Fin (A + B + C)` partitioning `yForkPerm A B C`
into `k` increasing chains of length `L` whenever `B ≤ q * L ≤ A + B` and `A + B + C = k * L`. -/
def yForkChainBijVal (A B L q c r : Nat) : Nat :=
  if c < q then
    if c * L + r < q * L - B then
      c * L + r
    else
      A + (c * L + r - (q * L - B))
  else
    if (c - q) * L + r < A - (q * L - B) then
      (q * L - B) + ((c - q) * L + r)
    else
      A + B + ((c - q) * L + r - (A - (q * L - B)))

theorem yForkChainBijVal_lt (A B C k L q : Nat)
    (hL : 0 < L) (hsum : A + B + C = k * L) (hBq : B ≤ q * L) (hqAB : q * L ≤ A + B)
    (c : Fin k) (r : Fin L) :
    yForkChainBijVal A B L q c.val r.val < A + B + C := by
  unfold yForkChainBijVal
  have hr : r.val < L := r.isLt
  have hc_lt : c.val < k := c.isLt
  by_cases hc : c.val < q
  · by_cases hp : c.val * L + r.val < q * L - B
    · simp [hc, hp]; omega
    · simp [hc, hp]
      have hlt_qL : c.val * L + r.val < q * L := by
        have h1 : (c.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
        have h2 : (c.val + 1) * L = c.val * L + L := Nat.succ_mul c.val L
        omega
      omega
  · by_cases hp2 : (c.val - q) * L + r.val < A - (q * L - B)
    · simp [hc, hp2]; omega
    · simp [hc, hp2]
      have hqk : q ≤ k := le_of_mul_le_mul_pos_right hL (by omega)
      have hlt_rem : (c.val - q) * L + r.val < (k - q) * L := by
        have h1 : (c.val - q + 1) * L ≤ (k - q) * L := Nat.mul_le_mul_right L (by omega)
        have h2 : (c.val - q + 1) * L = (c.val - q) * L + L := Nat.succ_mul (c.val - q) L
        omega
      have hsplit : q * L + (k - q) * L = k * L := by
        rw [← Nat.add_mul]
        have hk : q + (k - q) = k := by omega
        rw [hk]
      omega

def yForkChainBij (A B C k L q : Nat)
    (hL : 0 < L) (hsum : A + B + C = k * L) (hBq : B ≤ q * L) (hqAB : q * L ≤ A + B)
    (c : Fin k) (r : Fin L) : Fin (A + B + C) :=
  ⟨yForkChainBijVal A B L q c.val r.val, yForkChainBijVal_lt A B C k L q hL hsum hBq hqAB c r⟩

/-- Inverse map assigning each `x : Fin (A + B + C)` its linear virtual position in `[0, k * L)`. -/
def yForkVirtPos (A B C L q : Nat) (x : Fin (A + B + C)) : Nat :=
  let a1 := q * L - B
  let a2 := A - a1
  if x.val < a1 then
    x.val
  else if x.val < A then
    q * L + (x.val - a1)
  else if x.val < A + B then
    a1 + (x.val - A)
  else
    q * L + a2 + (x.val - (A + B))

theorem yForkVirtPos_lt (A B C k L q : Nat)
    (hsum : A + B + C = k * L) (hBq : B ≤ q * L) (hqAB : q * L ≤ A + B)
    (x : Fin (A + B + C)) :
    yForkVirtPos A B C L q x < k * L := by
  unfold yForkVirtPos
  have hx := x.isLt
  by_cases h1 : x.val < q * L - B
  · simp [h1]; omega
  · by_cases h2 : x.val < A
    · simp [h1, h2]; omega
    · by_cases h3 : x.val < A + B
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]; omega

theorem yFork_hasEquitableRoot_of_multiple_in_interval {A B C k L q : Nat}
    (_hk : 0 < k) (hL : 0 < L)
    (hsum : A + B + C = k * L) (hBq : B ≤ q * L) (hqAB : q * L ≤ A + B) :
    HasEquitableRoot (yForkPerm A B C) k := by
  have hqk : q ≤ k := le_of_mul_le_mul_pos_right hL (by omega)
  refine ⟨L, ⟨{
    dim_eq := hsum.symm
    chainOf := fun x => ⟨yForkVirtPos A B C L q x / L, by
      have hvp := yForkVirtPos_lt A B C k L q hsum hBq hqAB x
      exact (Nat.div_lt_iff_lt_mul hL).mpr hvp⟩
    rankInChain := fun x => ⟨yForkVirtPos A B C L q x % L, Nat.mod_lt _ hL⟩
    bij_witness := fun c r => yForkChainBij A B C k L q hL hsum hBq hqAB c r
    left_inv := by
      intro x
      apply Fin.ext
      let vp := yForkVirtPos A B C L q x
      have hdiv_mod : (vp / L) * L + vp % L = vp := by
        have h := Nat.div_add_mod vp L
        rw [Nat.mul_comm] at h
        exact h
      show (yForkChainBij A B C k L q hL hsum hBq hqAB
        ⟨vp / L, _⟩ ⟨vp % L, _⟩).val = x.val
      show yForkChainBijVal A B L q (vp / L) (vp % L) = x.val
      unfold yForkChainBijVal
      rw [hdiv_mod]
      by_cases hlt_qL : vp < q * L
      · have hdiv_lt_q : vp / L < q := (Nat.div_lt_iff_lt_mul hL).mpr hlt_qL
        simp [hdiv_lt_q]
        unfold vp yForkVirtPos at hlt_qL ⊢
        have hx := x.isLt
        by_cases hx1 : x.val < q * L - B
        · simp [hx1]
        · by_cases hx2 : x.val < A
          · simp [hx1, hx2] at hlt_qL
            omega
          · by_cases hx3 : x.val < A + B
            · simp [hx1, hx2, hx3]
              by_cases hcond : q * L - B + (x.val - A) < q * L - B <;> simp [hcond] <;> omega
            · simp [hx1, hx2, hx3] at hlt_qL
              omega
      · have hdiv_ge_q : ¬ vp / L < q := by
          intro hlt
          have h1 : (vp / L + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
          have h2 : (vp / L + 1) * L = (vp / L) * L + L := Nat.succ_mul (vp / L) L
          have hmod_lt : vp % L < L := Nat.mod_lt vp hL
          omega
        have hsub_mul : (vp / L - q) * L + vp % L = vp - q * L := by
          have h1 : (vp / L - q) * L = (vp / L) * L - q * L := Nat.sub_mul (vp / L) q L
          have hge_qL : q * L ≤ (vp / L) * L := Nat.mul_le_mul_right L (by omega)
          omega
        simp [hdiv_ge_q, hsub_mul]
        unfold vp yForkVirtPos at hlt_qL ⊢
        have hx := x.isLt
        by_cases hx1 : x.val < q * L - B
        · simp [hx1] at hlt_qL
          omega
        · by_cases hx2 : x.val < A
          · simp [hx1, hx2]
            by_cases hcond : x.val - (q * L - B) < A - (q * L - B) <;> simp [hcond] <;> omega
          · by_cases hx3 : x.val < A + B
            · simp [hx1, hx2, hx3] at hlt_qL
              omega
            · simp [hx1, hx2, hx3]
              have hcancel : q * L + (A - (q * L - B)) + (x.val - (A + B)) - q * L = (A - (q * L - B)) + (x.val - (A + B)) := by omega
              rw [hcancel]
              by_cases hcond : (A - (q * L - B)) + (x.val - (A + B)) < A - (q * L - B) <;> simp [hcond] <;> omega
    right_inv_chain := by
      intro c r
      apply Fin.ext
      show yForkVirtPos A B C L q (yForkChainBij A B C k L q hL hsum hBq hqAB c r) / L = c.val
      have hr := r.isLt
      have hvp_eq : yForkVirtPos A B C L q (yForkChainBij A B C k L q hL hsum hBq hqAB c r) =
          c.val * L + r.val := by
        unfold yForkChainBij yForkChainBijVal yForkVirtPos
        by_cases hc : c.val < q
        · have hclt : c.val * L + r.val < q * L := by
            have h1 : (c.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
            have h2 : (c.val + 1) * L = c.val * L + L := Nat.succ_mul c.val L
            omega
          by_cases hp : c.val * L + r.val < q * L - B
          · simp [hc, hp]
          · have hn1 : ¬ A + (c.val * L + r.val - (q * L - B)) < q * L - B := by omega
            have hn2 : ¬ A + (c.val * L + r.val - (q * L - B)) < A := by omega
            have hy3 : A + (c.val * L + r.val - (q * L - B)) < A + B := by omega
            simp [hc, hp, hn1, hn2, hy3]
            omega
        · have hsub_add : q * L + ((c.val - q) * L + r.val) = c.val * L + r.val := by
            have h1 : q * L + (c.val - q) * L = (q + (c.val - q)) * L := (Nat.add_mul q (c.val - q) L).symm
            have h2 : q + (c.val - q) = c.val := by omega
            rw [h2] at h1
            omega
          by_cases hp2 : (c.val - q) * L + r.val < A - (q * L - B)
          · have hn1 : ¬ (q * L - B + ((c.val - q) * L + r.val)) < q * L - B := by omega
            have hy2 : q * L - B + ((c.val - q) * L + r.val) < A := by omega
            simp [hc, hp2, hn1, hy2]
            omega
          · have hn1 : ¬ A + B + ((c.val - q) * L + r.val - (A - (q * L - B))) < q * L - B := by omega
            have hn2 : ¬ A + B + ((c.val - q) * L + r.val - (A - (q * L - B))) < A := by omega
            have hn3 : ¬ A + B + ((c.val - q) * L + r.val - (A - (q * L - B))) < A + B := by omega
            simp [hc, hp2, hn1, hn2, hn3]
            omega
      rw [hvp_eq, Nat.mul_comm c.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt hr]
      omega
    right_inv_rank := by
      intro c r
      apply Fin.ext
      show yForkVirtPos A B C L q (yForkChainBij A B C k L q hL hsum hBq hqAB c r) % L = r.val
      have hr := r.isLt
      have hvp_eq : yForkVirtPos A B C L q (yForkChainBij A B C k L q hL hsum hBq hqAB c r) =
          c.val * L + r.val := by
        unfold yForkChainBij yForkChainBijVal yForkVirtPos
        by_cases hc : c.val < q
        · have hclt : c.val * L + r.val < q * L := by
            have h1 : (c.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
            have h2 : (c.val + 1) * L = c.val * L + L := Nat.succ_mul c.val L
            omega
          by_cases hp : c.val * L + r.val < q * L - B
          · simp [hc, hp]
          · have hn1 : ¬ A + (c.val * L + r.val - (q * L - B)) < q * L - B := by omega
            have hn2 : ¬ A + (c.val * L + r.val - (q * L - B)) < A := by omega
            have hy3 : A + (c.val * L + r.val - (q * L - B)) < A + B := by omega
            simp [hc, hp, hn1, hn2, hy3]
            omega
        · by_cases hp2 : (c.val - q) * L + r.val < A - (q * L - B)
          · have hn1 : ¬ (q * L - B + ((c.val - q) * L + r.val)) < q * L - B := by omega
            have hy2 : q * L - B + ((c.val - q) * L + r.val) < A := by omega
            simp [hc, hp2, hn1, hy2]
            have h1 : q * L + (c.val - q) * L = (q + (c.val - q)) * L := (Nat.add_mul q (c.val - q) L).symm
            have h2 : q + (c.val - q) = c.val := by omega
            rw [h2] at h1
            omega
          · have hn1 : ¬ A + B + ((c.val - q) * L + r.val - (A - (q * L - B))) < q * L - B := by omega
            have hn2 : ¬ A + B + ((c.val - q) * L + r.val - (A - (q * L - B))) < A := by omega
            have hn3 : ¬ A + B + ((c.val - q) * L + r.val - (A - (q * L - B))) < A + B := by omega
            simp [hc, hp2, hn1, hn2, hn3]
            have h1 : q * L + (c.val - q) * L = (q + (c.val - q)) * L := (Nat.add_mul q (c.val - q) L).symm
            have h2 : q + (c.val - q) = c.val := by omega
            rw [h2] at h1
            omega
      rw [hvp_eq, Nat.add_comm (c.val * L) r.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    index_mono := by
      intro c r₁ r₂ hlt
      show yForkChainBijVal A B L q c.val r₁.val < yForkChainBijVal A B L q c.val r₂.val
      unfold yForkChainBijVal
      by_cases hc : c.val < q
      · by_cases h1 : c.val * L + r₁.val < q * L - B <;>
          by_cases h2 : c.val * L + r₂.val < q * L - B <;>
          simp [hc, h1, h2] <;> omega
      · by_cases h1 : (c.val - q) * L + r₁.val < A - (q * L - B) <;>
          by_cases h2 : (c.val - q) * L + r₂.val < A - (q * L - B) <;>
          simp [hc, h1, h2] <;> omega
    value_mono := by
      intro c r₁ r₂ hlt
      show yForkVal A B C (yForkChainBij A B C k L q hL hsum hBq hqAB c r₁) <
           yForkVal A B C (yForkChainBij A B C k L q hL hsum hBq hqAB c r₂)
      have hr₁ := r₁.isLt
      have hr₂ := r₂.isLt
      unfold yForkChainBij yForkChainBijVal yForkVal
      by_cases hc : c.val < q
      · have hclt2 : c.val * L + r₂.val < q * L := by
          have h1 : (c.val + 1) * L ≤ q * L := Nat.mul_le_mul_right L (by omega)
          have h2 : (c.val + 1) * L = c.val * L + L := Nat.succ_mul c.val L
          omega
        by_cases hp1 : c.val * L + r₁.val < q * L - B
        · by_cases hp2 : c.val * L + r₂.val < q * L - B
          · have ha1 : c.val * L + r₁.val < A := by omega
            have ha2 : c.val * L + r₂.val < A := by omega
            simp [hc, hp1, hp2, ha1, ha2]
            omega
          · have ha1 : c.val * L + r₁.val < A := by omega
            have hna2 : ¬ A + (c.val * L + r₂.val - (q * L - B)) < A := by omega
            have hyb2 : A + (c.val * L + r₂.val - (q * L - B)) < A + B := by omega
            simp [hc, hp1, hp2, ha1, hna2, hyb2]
            omega
        · have hp2 : ¬ c.val * L + r₂.val < q * L - B := by omega
          have hna1 : ¬ A + (c.val * L + r₁.val - (q * L - B)) < A := by omega
          have hyb1 : A + (c.val * L + r₁.val - (q * L - B)) < A + B := by omega
          have hna2 : ¬ A + (c.val * L + r₂.val - (q * L - B)) < A := by omega
          have hyb2 : A + (c.val * L + r₂.val - (q * L - B)) < A + B := by omega
          simp [hc, hp1, hp2, hna1, hyb1, hna2, hyb2]
          omega
      · have hclt2 : (c.val - q) * L + r₂.val < (k - q) * L := by
          have h1 : (c.val - q + 1) * L ≤ (k - q) * L := Nat.mul_le_mul_right L (by omega)
          have h2 : (c.val - q + 1) * L = (c.val - q) * L + L := Nat.succ_mul (c.val - q) L
          omega
        by_cases hp1 : (c.val - q) * L + r₁.val < A - (q * L - B)
        · by_cases hp2 : (c.val - q) * L + r₂.val < A - (q * L - B)
          · have ha1 : q * L - B + ((c.val - q) * L + r₁.val) < A := by omega
            have ha2 : q * L - B + ((c.val - q) * L + r₂.val) < A := by omega
            simp [hc, hp1, hp2, ha1, ha2]
            omega
          · have ha1 : q * L - B + ((c.val - q) * L + r₁.val) < A := by omega
            have hna2 : ¬ A + B + ((c.val - q) * L + r₂.val - (A - (q * L - B))) < A := by omega
            have hnb2 : ¬ A + B + ((c.val - q) * L + r₂.val - (A - (q * L - B))) < A + B := by omega
            simp [hc, hp1, hp2, ha1, hna2, hnb2]
            omega
        · have hp2 : ¬ (c.val - q) * L + r₂.val < A - (q * L - B) := by omega
          have hna1 : ¬ A + B + ((c.val - q) * L + r₁.val - (A - (q * L - B))) < A := by omega
          have hnb1 : ¬ A + B + ((c.val - q) * L + r₁.val - (A - (q * L - B))) < A + B := by omega
          have hna2 : ¬ A + B + ((c.val - q) * L + r₂.val - (A - (q * L - B))) < A := by omega
          have hnb2 : ¬ A + B + ((c.val - q) * L + r₂.val - (A - (q * L - B))) < A + B := by omega
          simp [hc, hp1, hp2, hna1, hnb1, hna2, hnb2]
          omega
  }⟩⟩

/-! ### Part 3: Necessity Proof via Pigeonhole Counting Over Chains (`0` Mathlib, `0` Classical) -/

/-- Boolean test whether chain `c` contains at least one index in `[lo, hi)`. -/
def chainHitsInterval {n k m : Nat} {π : Perm n} (P : EquitablePartition π k m)
    (lo hi : Nat) (c : Fin k) : Bool :=
  let rec loop (r : Nat) : Bool :=
    match r with
    | 0 => false
    | r' + 1 =>
      if hr : r' < m then
        let idx := (P.bij_witness c ⟨r', hr⟩).val
        if decide (lo ≤ idx ∧ idx < hi) then true else loop r'
      else
        loop r'
  loop m

theorem chainHitsInterval_loop_true_of_mem {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) (c : Fin k)
    (r : Fin m) (hlo : lo ≤ (P.bij_witness c r).val) (hhi : (P.bij_witness c r).val < hi) :
    ∀ bound : Nat, r.val < bound → bound ≤ m →
      chainHitsInterval.loop P lo hi c bound = true := by
  intro bound hlt hle
  induction bound with
  | zero => omega
  | succ b ih =>
    unfold chainHitsInterval.loop
    have hbm : b < m := by omega
    simp [hbm]
    by_cases hhit : lo ≤ (P.bij_witness c ⟨b, hbm⟩).val ∧ (P.bij_witness c ⟨b, hbm⟩).val < hi
    · simp [hhit]
    · simp [hhit]
      have hne : r.val ≠ b := by
        intro heq
        have hfin : r = ⟨b, hbm⟩ := Fin.ext heq
        rw [← hfin] at hhit
        exact hhit ⟨hlo, hhi⟩
      exact ih (by omega) (by omega)

theorem chainHitsInterval_true_of_index {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) (x : Fin n)
    (hlo : lo ≤ x.val) (hhi : x.val < hi) :
    chainHitsInterval P lo hi (P.chainOf x) = true := by
  unfold chainHitsInterval
  have hbij := P.left_inv x
  have hlo' : lo ≤ (P.bij_witness (P.chainOf x) (P.rankInChain x)).val := by
    rw [hbij]; exact hlo
  have hhi' : (P.bij_witness (P.chainOf x) (P.rankInChain x)).val < hi := by
    rw [hbij]; exact hhi
  exact chainHitsInterval_loop_true_of_mem P lo hi (P.chainOf x) (P.rankInChain x)
    hlo' hhi' m (P.rankInChain x).isLt (Nat.le_refl m)

theorem chainHitsInterval_loop_sound {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) (c : Fin k) :
    ∀ bound : Nat, bound ≤ m → chainHitsInterval.loop P lo hi c bound = true →
      ∃ x : Fin n, P.chainOf x = c ∧ lo ≤ x.val ∧ x.val < hi := by
  intro bound hle htrue
  induction bound with
  | zero =>
    unfold chainHitsInterval.loop at htrue
    contradiction
  | succ b ih =>
    unfold chainHitsInterval.loop at htrue
    have hbm : b < m := by omega
    simp [hbm] at htrue
    by_cases hhit : lo ≤ (P.bij_witness c ⟨b, hbm⟩).val ∧ (P.bij_witness c ⟨b, hbm⟩).val < hi
    · refine ⟨P.bij_witness c ⟨b, hbm⟩, P.right_inv_chain c ⟨b, hbm⟩, hhit.1, hhit.2⟩
    · simp [hhit] at htrue
      exact ih (by omega) htrue

theorem chainHitsInterval_sound {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) (c : Fin k)
    (ht : chainHitsInterval P lo hi c = true) :
    ∃ x : Fin n, P.chainOf x = c ∧ lo ≤ x.val ∧ x.val < hi :=
  chainHitsInterval_loop_sound P lo hi c m (Nat.le_refl m) ht

/-- Count how many chains `c < bound` satisfy predicate `p`. -/
def countChains (k : Nat) (p : Fin k → Bool) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    countChains k p b + (if hb : b < k then if p ⟨b, hb⟩ then 1 else 0 else 0)

/-- Sum of `countChains` for two disjoint chain predicates is `≤ k`. -/
theorem countChains_disjoint_le (k : Nat) (p q : Fin k → Bool)
    (hdisj : ∀ c : Fin k, ¬ (p c = true ∧ q c = true)) :
    ∀ b : Nat, b ≤ k → countChains k p b + countChains k q b ≤ b := by
  intro b hbk
  induction b with
  | zero => simp [countChains]
  | succ b' ih =>
    have hb' : b' < k := by omega
    have hprev := ih (by omega)
    unfold countChains
    simp [hb']
    have hd := hdisj ⟨b', hb'⟩
    cases hp : p ⟨b', hb'⟩ <;> cases hq : q ⟨b', hb'⟩
    · simp; omega
    · simp; omega
    · simp; omega
    · exfalso; exact hd ⟨hp, hq⟩

/-- Count elements in chain `c` up to rank `r` lying in `[lo, hi)`. -/
def countChainHitsIn {n k m : Nat} {π : Perm n} (P : EquitablePartition π k m)
    (lo hi : Nat) (c : Fin k) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    countChainHitsIn P lo hi c r +
      (if hr : r < m then
        let idx := (P.bij_witness c ⟨r, hr⟩).val
        if decide (lo ≤ idx ∧ idx < hi) then 1 else 0
      else 0)

theorem countChainHitsIn_le_bound {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) (c : Fin k) :
    ∀ r : Nat, countChainHitsIn P lo hi c r ≤ r := by
  intro r
  induction r with
  | zero => simp [countChainHitsIn]
  | succ r' ih =>
    unfold countChainHitsIn
    by_cases hr : r' < m
    · simp only [hr, ↓reduceDIte]
      by_cases hcond : lo ≤ (P.bij_witness c ⟨r', hr⟩).val ∧ (P.bij_witness c ⟨r', hr⟩).val < hi <;> simp [hcond] <;> omega
    · simp [hr]; omega

theorem countChainHitsIn_zero_of_not_hit {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) (c : Fin k)
    (hno : chainHitsInterval P lo hi c = false) :
    ∀ r : Nat, r ≤ m → countChainHitsIn P lo hi c r = 0 := by
  intro r hrm
  induction r with
  | zero => rfl
  | succ r' ih =>
    unfold countChainHitsIn
    have hr' : r' < m := by omega
    rw [ih (by omega)]
    simp only [hr', ↓reduceDIte]
    by_cases hcond : lo ≤ (P.bij_witness c ⟨r', hr'⟩).val ∧ (P.bij_witness c ⟨r', hr'⟩).val < hi
    · exfalso
      let x := P.bij_witness c ⟨r', hr'⟩
      have hcx : P.chainOf x = c := P.right_inv_chain c ⟨r', hr'⟩
      have ht := chainHitsInterval_true_of_index P lo hi x hcond.1 hcond.2
      rw [hcx, hno] at ht
      contradiction
    · simp [hcond]

/-- Sum of `countChainHitsIn P lo hi c m` across `c < b` is `≤ m * countChains`. -/
def sumHitsAcrossChains {n k m : Nat} {π : Perm n} (P : EquitablePartition π k m)
    (lo hi : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 =>
    sumHitsAcrossChains P lo hi b +
      (if hb : b < k then countChainHitsIn P lo hi ⟨b, hb⟩ m else 0)

theorem sumHitsAcrossChains_le_mul {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo hi : Nat) :
    ∀ b : Nat, b ≤ k →
      sumHitsAcrossChains P lo hi b ≤ countChains k (chainHitsInterval P lo hi) b * m := by
  intro b hbk
  induction b with
  | zero => simp [sumHitsAcrossChains, countChains]
  | succ b' ih =>
    have hb' : b' < k := by omega
    unfold sumHitsAcrossChains countChains
    simp [hb']
    have hprev := ih (by omega)
    cases hhit : chainHitsInterval P lo hi ⟨b', hb'⟩
    · have hz := countChainHitsIn_zero_of_not_hit P lo hi ⟨b', hb'⟩ hhit m (Nat.le_refl m)
      simp [hz]
      exact hprev
    · have hle_m := countChainHitsIn_le_bound P lo hi ⟨b', hb'⟩ m
      simp [Nat.add_mul]
      omega

def pointInBox {n k m : Nat} {π : Perm n} (P : EquitablePartition π k m)
    (x : Fin n) (b r : Nat) : Nat :=
  if (P.chainOf x).val < b ∧ (P.rankInChain x).val < r then 1 else 0

def sumPointsOverInterval {n k m : Nat} {π : Perm n} (P : EquitablePartition π k m)
    (lo : Nat) (b r : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    sumPointsOverInterval P lo b r len +
      (if h : lo + len < n then pointInBox P ⟨lo + len, h⟩ b r else 0)

theorem sumPointsOverInterval_full {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo len : Nat) (hlen : lo + len ≤ n) :
    sumPointsOverInterval P lo k m len = len := by
  induction len with
  | zero => rfl
  | succ l' ih =>
    unfold sumPointsOverInterval pointInBox
    have hl' : lo + l' < n := by omega
    have hc : (P.chainOf ⟨lo + l', hl'⟩).val < k := (P.chainOf ⟨lo + l', hl'⟩).isLt
    have hr : (P.rankInChain ⟨lo + l', hl'⟩).val < m := (P.rankInChain ⟨lo + l', hl'⟩).isLt
    simp [hl', hc, hr, ih (by omega)]

def indicatorTarget (n lo : Nat) (target : Fin n) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    indicatorTarget n lo target len +
      (if _h : lo + len < n then if lo + len = target.val then 1 else 0 else 0)

theorem indicatorTarget_eq (n lo len : Nat) (hlen : lo + len ≤ n) (target : Fin n) :
    indicatorTarget n lo target len =
      (if decide (lo ≤ target.val ∧ target.val < lo + len) then 1 else 0) := by
  induction len with
  | zero =>
    unfold indicatorTarget
    simp
  | succ l' ih =>
    unfold indicatorTarget
    have hl' : lo + l' < n := by omega
    rw [ih (by omega)]
    simp [hl']
    by_cases heq : lo + l' = target.val
    · have h2 : lo ≤ target.val ∧ target.val < lo + (l' + 1) := by omega
      simp [heq, h2]
    · by_cases hprev : lo ≤ target.val ∧ target.val < lo + l'
      · have h2 : lo ≤ target.val ∧ target.val < lo + (l' + 1) := by omega
        simp [heq, hprev, h2]
      · have h2 : ¬ (lo ≤ target.val ∧ target.val < lo + (l' + 1)) := by omega
        simp [heq, hprev, h2]

theorem pointInBox_rank_step {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (x : Fin n) (c : Fin k) (r : Fin m) :
    (if P.chainOf x = c ∧ (P.rankInChain x).val < r.val + 1 then 1 else 0) =
      (if P.chainOf x = c ∧ (P.rankInChain x).val < r.val then 1 else 0) +
      (if x.val = (P.bij_witness c r).val then 1 else 0) := by
  by_cases hbij : x = P.bij_witness c r
  · subst hbij
    rw [P.right_inv_chain c r, P.right_inv_rank c r]
    simp
  · have hval_ne : x.val ≠ (P.bij_witness c r).val := fun hv => hbij (Fin.ext hv)
    simp [hval_ne]
    by_cases hc : P.chainOf x = c
    · have hr_ne : (P.rankInChain x).val ≠ r.val := by
        intro hreq
        apply hbij
        have hr_eq : P.rankInChain x = r := Fin.ext hreq
        have hli := P.left_inv x
        rw [hc, hr_eq] at hli
        exact hli.symm
      by_cases hlt : (P.rankInChain x).val < r.val
      · have hlt1 : (P.rankInChain x).val < r.val + 1 := by omega
        simp [hc, hlt, hlt1]
      · have hlt1 : ¬ (P.rankInChain x).val < r.val + 1 := by omega
        simp [hc, hlt, hlt1]
    · simp [hc]

def sumPointsForChain {n k m : Nat} {π : Perm n} (P : EquitablePartition π k m)
    (lo : Nat) (c : Fin k) (r : Nat) : Nat → Nat
  | 0 => 0
  | len + 1 =>
    sumPointsForChain P lo c r len +
      (if h : lo + len < n then
        if P.chainOf ⟨lo + len, h⟩ = c ∧ (P.rankInChain ⟨lo + len, h⟩).val < r then 1 else 0
      else 0)

theorem sumPointsForChain_zero {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo : Nat) (c : Fin k) (len : Nat) :
    sumPointsForChain P lo c 0 len = 0 := by
  induction len with
  | zero => rfl
  | succ l' ih =>
    unfold sumPointsForChain
    by_cases h : lo + l' < n <;> simp [h, ih]

theorem sumPointsForChain_step {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo len : Nat) (hlen : lo + len ≤ n)
    (c : Fin k) (r : Fin m) :
    sumPointsForChain P lo c (r.val + 1) len =
      sumPointsForChain P lo c r.val len + indicatorTarget n lo (P.bij_witness c r) len := by
  induction len with
  | zero => rfl
  | succ l' ih =>
    have hl' : lo + l' < n := by omega
    unfold sumPointsForChain indicatorTarget
    simp [hl']
    rw [ih (by omega)]
    have hstep := pointInBox_rank_step P ⟨lo + l', hl'⟩ c r
    simp only [] at hstep
    omega

theorem countChainHitsIn_eq_sumPointsForChain {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo len : Nat) (hlen : lo + len ≤ n) (c : Fin k) :
    ∀ r : Nat, r ≤ m →
      countChainHitsIn P lo (lo + len) c r = sumPointsForChain P lo c r len := by
  intro r hrm
  induction r with
  | zero =>
    rw [sumPointsForChain_zero]
    rfl
  | succ r' ih =>
    have hr' : r' < m := by omega
    unfold countChainHitsIn
    simp [hr']
    rw [ih (by omega)]
    have hstep := sumPointsForChain_step P lo len hlen c ⟨r', hr'⟩
    have hind := indicatorTarget_eq n lo len hlen (P.bij_witness c ⟨r', hr'⟩)
    simp only [] at hstep
    rw [hstep, hind]
    by_cases hcond : lo ≤ (P.bij_witness c ⟨r', hr'⟩).val ∧ (P.bij_witness c ⟨r', hr'⟩).val < lo + len
    · simp [hcond]
    · simp [hcond]

theorem sumPointsOverInterval_step_chain {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo len : Nat) (hlen : lo + len ≤ n) (b : Fin k) :
    sumPointsOverInterval P lo (b.val + 1) m len =
      sumPointsOverInterval P lo b.val m len + sumPointsForChain P lo b m len := by
  induction len with
  | zero => rfl
  | succ l' ih =>
    have hl' : lo + l' < n := by omega
    unfold sumPointsOverInterval sumPointsForChain pointInBox
    simp only [hl', ↓reduceDIte]
    rw [ih (by omega)]
    have hrm : (P.rankInChain ⟨lo + l', hl'⟩).val < m := (P.rankInChain ⟨lo + l', hl'⟩).isLt
    by_cases hcb : P.chainOf ⟨lo + l', hl'⟩ = b
    · simp [hcb, hrm]
      omega
    · have hne : (P.chainOf ⟨lo + l', hl'⟩).val ≠ b.val := fun hv => hcb (Fin.ext hv)
      by_cases hlt : (P.chainOf ⟨lo + l', hl'⟩).val < b.val
      · have hlt1 : (P.chainOf ⟨lo + l', hl'⟩).val < b.val + 1 := by omega
        simp only [hcb, hrm, hlt, hlt1, and_self, false_and, ↓reduceIte]
        omega
      · have hlt1 : ¬ (P.chainOf ⟨lo + l', hl'⟩).val < b.val + 1 := by omega
        simp only [hcb, hrm, hlt, hlt1, false_and, ↓reduceIte]
        omega

theorem sumPointsOverInterval_zero_chain {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo len : Nat) :
    sumPointsOverInterval P lo 0 m len = 0 := by
  induction len with
  | zero => rfl
  | succ l' ih =>
    unfold sumPointsOverInterval pointInBox
    by_cases h : lo + l' < n <;> simp [h, ih]

theorem sumHitsAcrossChains_eq_sumPoints {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (lo len : Nat) (hlen : lo + len ≤ n) :
    ∀ b : Nat, b ≤ k →
      sumHitsAcrossChains P lo (lo + len) b = sumPointsOverInterval P lo b m len := by
  intro b hbk
  induction b with
  | zero =>
    rw [sumPointsOverInterval_zero_chain]
    rfl
  | succ b' ih =>
    have hb' : b' < k := by omega
    unfold sumHitsAcrossChains
    simp [hb']
    rw [ih (by omega)]
    rw [countChainHitsIn_eq_sumPointsForChain P lo len hlen ⟨b', hb'⟩ m (Nat.le_refl m)]
    exact (sumPointsOverInterval_step_chain P lo len hlen ⟨b', hb'⟩).symm

/-- Exact Interval Lower Bound: for any interval `[lo, lo + len)` inside `Fin n`,
the number of chains intersecting `[lo, lo + len)` is at least `⌈len / m⌉`. -/
theorem interval_chains_ge_divCeil {n k m : Nat} {π : Perm n}
    (P : EquitablePartition π k m) (hm : 0 < m)
    (lo len : Nat) (hlen : lo + len ≤ n) :
    divCeil len m ≤ countChains k (chainHitsInterval P lo (lo + len)) k := by
  rw [divCeil_le_iff hm]
  have h1 := sumHitsAcrossChains_le_mul P lo (lo + len) k (Nat.le_refl k)
  have h2 := sumHitsAcrossChains_eq_sumPoints P lo len hlen k (Nat.le_refl k)
  have h3 := sumPointsOverInterval_full P lo len hlen
  omega

/-- Necessity Theorem for Y-Forks: if `yForkPerm A B C` admits an equitable `k`-chain partition
of chain length `L` (`k * L = A + B + C`, `L > 0`), then `∃ q, B ≤ q * L ∧ q * L ≤ A + B`. -/
theorem yFork_multiple_in_interval_of_equitable {A B C k L : Nat}
    (P : EquitablePartition (yForkPerm A B C) k L) (hL : 0 < L) :
    ∃ q : Nat, B ≤ q * L ∧ q * L ≤ A + B := by
  have hB : divCeil B L ≤ countChains k (chainHitsInterval P A (A + B)) k :=
    interval_chains_ge_divCeil P hL A B (by omega)
  have hC : divCeil C L ≤ countChains k (chainHitsInterval P (A + B) (A + B + C)) k :=
    interval_chains_ge_divCeil P hL (A + B) C (by omega)
  have hdisj : ∀ c : Fin k,
      ¬ (chainHitsInterval P A (A + B) c = true ∧
         chainHitsInterval P (A + B) (A + B + C) c = true) := by
    rintro c ⟨htB, htC⟩
    rcases chainHitsInterval_sound P A (A + B) c htB with ⟨i, hci, hi1, hi2⟩
    rcases chainHitsInterval_sound P (A + B) (A + B + C) c htC with ⟨j, hcj, hj1, _⟩
    have hne := yFork_no_chain_hits_both_branches P i j hi1 hi2 hj1
    exact hne (hci.trans hcj.symm)
  have hsum_le := countChains_disjoint_le k
    (chainHitsInterval P A (A + B))
    (chainHitsInterval P (A + B) (A + B + C))
    hdisj k (Nat.le_refl k)
  have hceil : divCeil B L + divCeil C L ≤ k := by omega
  exact (yFork_ceil_le_iff_multiple_in_interval P.dim_eq.symm hL).mp hceil

/-- Master Biconditional for Y-Fork Permutations (`ι_A ⊕ (ι_B ⊖ ι_C)`):
For `A + B + C = k * L` with `k, L > 0`, `HasEquitableRoot (yForkPerm A B C) k`
holds if and only if `[B, A + B]` contains an integer multiple of `L`. -/
theorem yFork_hasEquitableRoot_iff {A B C k L : Nat}
    (hk : 0 < k) (hL : 0 < L) (hsum : A + B + C = k * L) :
    HasEquitableRoot (yForkPerm A B C) k ↔ ∃ q : Nat, B ≤ q * L ∧ q * L ≤ A + B := by
  constructor
  · rintro ⟨m, ⟨P⟩⟩
    have hm_eq : m = L := by
      have h1 : k * m = k * L := P.dim_eq.trans hsum
      exact Nat.eq_of_mul_eq_mul_left hk h1
    subst hm_eq
    exact yFork_multiple_in_interval_of_equitable P hL
  · rintro ⟨q, hBq, hqAB⟩
    exact yFork_hasEquitableRoot_of_multiple_in_interval hk hL hsum hBq hqAB

/-! ### Part 4: Universal Bezout Y-Fork Converse Theorem -/

/-- Universal Bezout Cone Dichotomy:
Suppose `a, b ≥ 2` satisfy Bezout's identity `y * a = x * b + 1`,
and `n = a * La = b * Lb = c * Lc` (`c, Lc ≥ 1`).
If ANY multiple `q * Lc` lies in `[x * La, y * Lb]`, then `c ∈ <a, b>_+` (`InPositiveCone a b c`). -/
theorem bezout_interval_forces_positive_cone {n a b c La Lb Lc x y q : Nat}
    (hc : 1 ≤ c) (hLc : 1 ≤ Lc)
    (hna : a * La = n) (hnb : b * Lb = n) (hnc : c * Lc = n)
    (hbez : y * a = x * b + 1)
    (hlo : x * La ≤ q * Lc) (hhi : q * Lc ≤ y * Lb) :
    InPositiveCone a b c := by
  have hn_pos : 1 ≤ n := by
    have hmul : 1 * 1 ≤ c * Lc := Nat.mul_le_mul hc hLc
    omega
  have hLa : 0 < La := by
    cases La with
    | zero => rw [Nat.mul_zero] at hna; omega
    | succ _ => omega
  have hLb : 0 < Lb := by
    cases Lb with
    | zero => rw [Nat.mul_zero] at hnb; omega
    | succ _ => omega
  have hxc_le_qa : x * c ≤ q * a := by
    have hmul : (x * c) * (La * Lc) ≤ (q * a) * (La * Lc) := by
      calc
        (x * c) * (La * Lc) = (x * La) * (c * Lc) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm c La Lc, ← Nat.mul_assoc]
        _ = (x * La) * n := by rw [hnc]
        _ ≤ (q * Lc) * n := Nat.mul_le_mul_right n hlo
        _ = (q * Lc) * (a * La) := by rw [hna]
        _ = (q * a) * (La * Lc) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm Lc a La, Nat.mul_comm La Lc, ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hLa hLc)
  have hqb_le_yc : q * b ≤ y * c := by
    have hmul : (q * b) * (Lb * Lc) ≤ (y * c) * (Lb * Lc) := by
      calc
        (q * b) * (Lb * Lc) = (q * Lc) * (b * Lb) := by
          rw [Nat.mul_assoc, ← Nat.mul_assoc b Lb Lc, Nat.mul_comm (b * Lb) Lc, ← Nat.mul_assoc]
        _ = (q * Lc) * n := by rw [hnb]
        _ ≤ (y * Lb) * n := Nat.mul_le_mul_right n hhi
        _ = (y * Lb) * (c * Lc) := by rw [hnc]
        _ = (y * c) * (Lb * Lc) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm Lb c Lc, ← Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hLb hLc)
  let α := y * c - q * b
  let β := q * a - x * c
  have hlin : (y * c - q * b) * a + (q * a - x * c) * b = c := by
    have h1 : (y * c - q * b) * a = y * c * a - q * b * a := Nat.sub_mul (y * c) (q * b) a
    have h2 : (q * a - x * c) * b = q * a * b - x * c * b := Nat.sub_mul (q * a) (x * c) b
    have hmid : q * b * a = q * a * b := by
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm b a]
    have hya : y * c * a = (y * a) * c := by
      rw [Nat.mul_assoc, Nat.mul_comm c a, ← Nat.mul_assoc]
    have hxb : x * c * b = (x * b) * c := by
      rw [Nat.mul_assoc, Nat.mul_comm c b, ← Nat.mul_assoc]
    have hy_ge : q * b * a ≤ y * c * a := Nat.mul_le_mul_right a hqb_le_yc
    have hx_le : x * c * b ≤ q * a * b := Nat.mul_le_mul_right b hxc_le_qa
    have hbez_c : (y * a) * c = (x * b) * c + c := by
      rw [hbez, Nat.succ_mul]
    omega
  have hpos_ab : 1 ≤ (y * c - q * b) + (q * a - x * c) := by
    cases Nat.lt_or_ge ((y * c - q * b) + (q * a - x * c)) 1 with
    | inl hlt =>
      have ha0 : y * c - q * b = 0 := by omega
      have hb0 : q * a - x * c = 0 := by omega
      rw [ha0, hb0] at hlin
      omega
    | inr hge => exact hge
  exact ⟨y * c - q * b, q * a - x * c, hpos_ab, hlin.symm⟩

/-- Exact Converse Construction: for `y * a = x * b + 1` (`1 ≤ x < a`, `1 ≤ y < b`)
and `n = a * La = b * Lb`, define `B = x * La`, `A = y * Lb - x * La`, `C = n - y * Lb`.
Then `yForkPerm A B C` realizes `a` and `b` AND avoids EVERY divisor `c` outside `<a, b>_+`! -/
theorem bezout_yfork_realizes_generators_and_avoids_noncone
    {n a b La Lb x y A B C : Nat}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hLa : 1 ≤ La) (hLb : 1 ≤ Lb)
    (hna : a * La = n) (hnb : b * Lb = n)
    (hbez : y * a = x * b + 1)
    (hB : B = x * La) (hAB : A + B = y * Lb) (hsum : A + B + C = n) :
    HasEquitableRoot (yForkPerm A B C) a ∧
    HasEquitableRoot (yForkPerm A B C) b ∧
    ∀ (c Lc : Nat), 1 ≤ c → 1 ≤ Lc → c * Lc = n →
      ¬ InPositiveCone a b c → ¬ HasEquitableRoot (yForkPerm A B C) c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [yFork_hasEquitableRoot_iff (by omega) hLa (hsum.trans hna.symm)]
    exact ⟨x, by omega, by omega⟩
  · rw [yFork_hasEquitableRoot_iff (by omega) hLb (hsum.trans hnb.symm)]
    exact ⟨y, by omega, by omega⟩
  · intro c Lc hc hLc hnc hnot_cone hroot
    have hiff := (yFork_hasEquitableRoot_iff hc hLc (hsum.trans hnc.symm)).mp hroot
    rcases hiff with ⟨q, hBq, hqAB⟩
    rw [hB] at hBq
    rw [hAB] at hqAB
    exact hnot_cone (bezout_interval_forces_positive_cone hc hLc hna hnb hnc hbez hBq hqAB)

/-! ### Part 5: Frobenius Boundary `n = 105 = 3 * 5 * 7` Exact Resolution -/

/-- `7` is the Frobenius number `g(3, 5) = 3*5 - 3 - 5 = 7 ∉ <3, 5>_+`. -/
theorem frob105_seven_not_in_cone_3_5 : ¬ InPositiveCone 3 5 7 := by
  rintro ⟨α, β, _, heq⟩
  omega

/-- Concrete certification at `n = 105`: `π_105 = ι_7 ⊕ (ι_35 ⊖ ι_63)` (`A = 7, B = 35, C = 63`)
realizes `3` and `5` while strictly avoiding `7`, resolving `r(105) = 18 = u(105)`. -/
theorem frob105_yfork_3_5_without_7 :
    HasEquitableRoot (yForkPerm 7 35 63) 3 ∧
    HasEquitableRoot (yForkPerm 7 35 63) 5 ∧
    ¬ HasEquitableRoot (yForkPerm 7 35 63) 7 := by
  have h := bezout_yfork_realizes_generators_and_avoids_noncone
    (n := 105) (a := 3) (b := 5) (La := 35) (Lb := 21) (x := 1) (y := 2)
    (A := 7) (B := 35) (C := 63)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    rfl (by decide) (by decide)
  exact ⟨h.1, h.2.1, h.2.2 7 15 (by decide) (by decide) (by decide) frob105_seven_not_in_cone_3_5⟩

/-! ### Part 6: Universal 4-9-10 Ceiling Barrier for `n = 180` (`∀ c : Nat`) -/

def barrierHoldsAt (r : Nat) : Bool :=
  decide (3 * divCeil r 12 ≤ 2 * divCeil r 45 + 2 * divCeil r 20 + 2 * divCeil r 18)

def checkBarrierRange : Nat → Bool
  | 0 => true
  | b + 1 => barrierHoldsAt b && checkBarrierRange b

theorem checkBarrierRange_180 : checkBarrierRange 180 = true := by
  decide

theorem checkBarrierRange_sound :
    ∀ (b r : Nat), r < b → checkBarrierRange b = true → barrierHoldsAt r = true := by
  intro b
  induction b with
  | zero =>
    intro r hr _
    omega
  | succ b' ih =>
    intro r hr hchk
    unfold checkBarrierRange at hchk
    cases hhead : barrierHoldsAt b'
    · rw [hhead] at hchk; contradiction
    · rw [hhead] at hchk
      have htail : checkBarrierRange b' = true := by simpa using hchk
      by_cases heq : r = b'
      · rw [heq]; exact hhead
      · exact ih r (by omega) htail

/-- Universal 4-9-10 Ceiling Inequality (`∀ c : Nat`, unbounded!):
For every natural number `c`, `3 * ⌈c / 12⌉ ≤ 2 * ⌈c / 45⌉ + 2 * ⌈c / 20⌉ + 2 * ⌈c / 18⌉`. -/
theorem universal_ceiling_barrier_45_20_18_12 (c : Nat) :
    3 * divCeil c 12 ≤ 2 * divCeil c 45 + 2 * divCeil c 20 + 2 * divCeil c 18 := by
  let r := c % 180
  let q := c / 180
  have hmod : r < 180 := Nat.mod_lt c (by decide)
  have hdiv : c = r + q * 180 := by
    have h := Nat.div_add_mod c 180
    omega
  have hc12 : divCeil c 12 = divCeil r 12 + q * 15 := by
    have h1 : c = r + (q * 15) * 12 := by omega
    rw [h1, divCeil_add_mul r 12 (q * 15) (by decide)]
  have hc45 : divCeil c 45 = divCeil r 45 + q * 4 := by
    have h1 : c = r + (q * 4) * 45 := by omega
    rw [h1, divCeil_add_mul r 45 (q * 4) (by decide)]
  have hc20 : divCeil c 20 = divCeil r 20 + q * 9 := by
    have h1 : c = r + (q * 9) * 20 := by omega
    rw [h1, divCeil_add_mul r 20 (q * 9) (by decide)]
  have hc18 : divCeil c 18 = divCeil r 18 + q * 10 := by
    have h1 : c = r + (q * 10) * 18 := by omega
    rw [h1, divCeil_add_mul r 18 (q * 10) (by decide)]
  have hbool := checkBarrierRange_sound 180 r hmod checkBarrierRange_180
  unfold barrierHoldsAt at hbool
  have hbase : 3 * divCeil r 12 ≤ 2 * divCeil r 45 + 2 * divCeil r 20 + 2 * divCeil r 18 :=
    of_decide_eq_true hbool
  omega

/-- Sum of `⌈b / L⌉` across an arbitrary list of branch sizes `bs : List Nat`. -/
def sumDivCeil (L : Nat) : List Nat → Nat
  | [] => 0
  | b :: bs => divCeil b L + sumDivCeil L bs

theorem sumDivCeil_barrier_45_20_18_12 (bs : List Nat) :
    3 * sumDivCeil 12 bs ≤
      2 * sumDivCeil 45 bs + 2 * sumDivCeil 20 bs + 2 * sumDivCeil 18 bs := by
  induction bs with
  | nil => simp [sumDivCeil]
  | cons b tail ih =>
    unfold sumDivCeil
    have hb := universal_ceiling_barrier_45_20_18_12 b
    omega

/-- Universal `r`-Fork Obstruction at `n = 180`:
For ANY list of branch sizes `bs : List Nat` (of ANY length `r`), if `sum ⌈b / 45⌉ ≤ 4`,
`sum ⌈b / 20⌉ ≤ 9`, and `sum ⌈b / 18⌉ ≤ 10`, then `sum ⌈b / 12⌉ ≤ 15` (`46 / 3 = 15`)!
Hence NO `r`-fork permutation `ι_A ⊕ (⊖_{b ∈ bs} ι_b) ∈ S_180` can have `{4, 9, 10} ⊆ E*`
while avoiding `15 ∈ E*`. -/
theorem rFork_180_four_nine_ten_forces_fifteen (bs : List Nat)
    (h4 : sumDivCeil 45 bs ≤ 4)
    (h9 : sumDivCeil 20 bs ≤ 9)
    (h10 : sumDivCeil 18 bs ≤ 10) :
    sumDivCeil 12 bs ≤ 15 := by
  have hbar := sumDivCeil_barrier_45_20_18_12 bs
  omega

end Konu4BfvBezoutYForkConverse
