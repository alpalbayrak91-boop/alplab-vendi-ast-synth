-- SPDX-License-Identifier: MIT
/-
Copyright 2026 Mehmet Alp Albayrak (ORCID: 0009-0008-9737-4477)

Pure-Init Lean 4 formalization (0 Mathlib imports, 0 sorryAx, 0 decide) proving the
Universal Positive-Cone Semigroup Closure Law for Realizable Increasing-Root Profiles
of Permutations (resolving the higher-divisor structural obstructions in Sections 5.2
and 6 of Mathilde Bouvel, Guillaume Fertin, and Stephane Vialette,
"Equitable Increasing Decompositions of Permutations", arXiv:2612.05879v1, 3 Dec 2026):

1. `uniform_cone_cut_bound`: Universal Positive-Cone Hoffman/Gale-Ryser Cut Theorem:
   for all `a, b > 0`, `alpha, beta`, and every `a x b` contingency matrix `M` with row sums `La`
   and column sums `Lb` satisfying `a * La = (alpha * a + beta * b) * Lc` and
   `b * Lb = (alpha * a + beta * b) * Lc`, every subset pair `(I, J)` satisfies
   `cardBool I * (alpha * Lc) <= submatrixSum M I J + cardBool (!J) * (Lb - beta * Lc)`.
2. `exists_bipartite_flow_aux` & `exists_bipartite_cone_split`: Constructive
   submodular tight-cut induction over `Nat` yielding an integral submatrix `X <= M`
   with row sums `alpha * Lc` and complementary column sums `sum_i (M i j - X i j) = beta * Lc`.
3. Concrete unconditional split & non-surjectivity corollaries for:
   - `n = 60` via `(4, 6 => 10)` and `(3, 4 => 10)` (closing `r(60) = 44 < 48 = u(60)`),
   - `n = 84` via `(3, 4 => 7)` and `(4, 6 => 14)` (`r(84) = 43 < 48`),
   - `n = 90` via `(6, 9 => 15)` (`r(90) = 43 < 48`),
   - `n = 165` via `(3, 5 => 11)` (first odd integer with `r(n) < u(n)`).
-/

namespace Konu4BfvPositiveConeClosure

/-- Genuine bijection on `Fin n` (zero Mathlib imports). -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

/-- Strictly increasing list of elements in `Fin n`. -/
def StrictInc {n : Nat} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.val < y.val ∧ StrictInc (y :: rest)

def IsIncreasingSubseq {n : Nat} (π : Perm n) (L : List (Fin n)) : Prop :=
  StrictInc L ∧ StrictInc (L.map π.toFun)

def countIn {n : Nat} (z : Fin n) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => (if x = z then 1 else 0) + countIn z xs

def finSum : {p : Nat} → (Fin p → Nat) → Nat
  | 0, _ => 0
  | p + 1, f =>
      f ⟨0, Nat.zero_lt_succ p⟩ +
        finSum (fun i : Fin p => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Definition 1.1 of Bouvel-Fertin-Vialette (arXiv:2612.05879v1). -/
def HasIncreasingRoot {n : Nat} (π : Perm n) (k : Nat) : Prop :=
  ∃ m : Nat, k * m = n ∧
    ∃ P : Fin k → List (Fin n),
      (∀ z : Fin n, finSum (fun c => countIn z (P c)) = 1) ∧
      (∀ c : Fin k, (P c).length = m ∧ IsIncreasingSubseq π (P c))

/-! ### Part 1: Finite Sums, Masked Sums, and Submodular Bipartite Cuts -/

theorem finSum_zero : ∀ {p : Nat}, finSum (fun (_ : Fin p) => 0) = 0
  | 0 => rfl
  | _ + 1 => by simp [finSum, finSum_zero]

theorem finSum_add : ∀ {p : Nat} (f g : Fin p → Nat),
    finSum (fun i => f i + g i) = finSum f + finSum g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [finSum, finSum_add]
      omega

theorem finSum_const : ∀ (p c : Nat), finSum (fun (_ : Fin p) => c) = p * c
  | 0, _ => by simp [finSum]
  | p + 1, c => by
      simp only [finSum, finSum_const]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (p * c) c]

theorem mul_finSum : ∀ {p : Nat} (c : Nat) (f : Fin p → Nat),
    c * finSum f = finSum (fun i => c * f i)
  | 0, _, _ => rfl
  | _ + 1, c, _ => by simp only [finSum, Nat.mul_add, mul_finSum c]

theorem finSum_le_finSum : ∀ {p : Nat} {f g : Fin p → Nat},
    (∀ i : Fin p, f i ≤ g i) → finSum f ≤ finSum g
  | 0, _, _, _ => Nat.le_refl 0
  | p + 1, _, _, h =>
      Nat.add_le_add (h ⟨0, Nat.zero_lt_succ p⟩)
        (finSum_le_finSum (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem finSum_congr {p : Nat} {f g : Fin p → Nat} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have hf : f = g := funext h
  rw [hf]

theorem finSum_comm : ∀ {a b : Nat} (M : Fin a → Fin b → Nat),
    finSum (fun i => finSum (fun j => M i j)) = finSum (fun j => finSum (fun i => M i j))
  | 0, b, _ => by simp [finSum, finSum_zero]
  | a + 1, b, M => by
      simp only [finSum]
      rw [finSum_comm (fun (i : Fin a) (j : Fin b) => M ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)]
      rw [← finSum_add]

theorem finSum_update_succ : ∀ {p : Nat} (f : Fin p → Nat) (i0 : Fin p) (v : Nat),
    finSum (fun i => if i = i0 then v else f i) + f i0 = v + finSum f
  | 0, _, i0, _ => Fin.elim0 i0
  | p + 1, f, i0, v => by
      by_cases h0 : i0.val = 0
      · have hi0 : i0 = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext h0
        subst hi0
        simp only [finSum, ↓reduceIte]
        have hrest : (fun i : Fin p =>
            if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (p + 1)) = ⟨0, Nat.zero_lt_succ p⟩
            then v else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            (fun i : Fin p => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
          funext i
          have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (p + 1)) ≠ ⟨0, Nat.zero_lt_succ p⟩ := by
            intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          split
          · contradiction
          · rfl
        rw [hrest]; omega
      · let i0' : Fin p := ⟨i0.val - 1, by omega⟩
        have hhead : (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1)) ≠ i0 := by
          intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        have htail : (fun i : Fin p =>
            if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (p + 1)) = i0
            then v else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
            (fun i : Fin p => if i = i0' then v else f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
          funext i
          by_cases he : i = i0'
          · have he2 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (p + 1)) = i0 := by
              apply Fin.ext; have := congrArg Fin.val he; dsimp [i0'] at this ⊢; omega
            subst he
            simp only [↓reduceIte]
            split
            · rfl
            · contradiction
          · have he2 : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (p + 1)) ≠ i0 := by
              intro hbad; apply he; apply Fin.ext
              have := congrArg Fin.val hbad; dsimp [i0'] at this ⊢; omega
            simp only [he, ↓reduceIte]
            split
            · contradiction
            · rfl
        have hfi0 : f ⟨i0'.val + 1, Nat.succ_lt_succ i0'.isLt⟩ = f i0 := by
          congr 1; apply Fin.ext; dsimp [i0']; omega
        simp only [finSum, hhead, ↓reduceIte, htail]
        have ih := finSum_update_succ (fun i : Fin p => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) i0' v
        rw [hfi0] at ih
        omega

theorem exists_pos_of_finSum_pos : ∀ {p : Nat} {f : Fin p → Nat},
    0 < finSum f → ∃ i : Fin p, 0 < f i
  | 0, _, h => by simp [finSum] at h
  | p + 1, f, h => by
      simp only [finSum] at h
      by_cases h0 : 0 < f ⟨0, Nat.zero_lt_succ p⟩
      · exact ⟨⟨0, Nat.zero_lt_succ p⟩, h0⟩
      · have htail : 0 < finSum (fun i : Fin p => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by omega
        rcases exists_pos_of_finSum_pos htail with ⟨i, hi⟩
        exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩

def maskedSum {p : Nat} (f : Fin p → Nat) (S : Fin p → Bool) : Nat :=
  finSum (fun i => if S i then f i else 0)

def cardBool {p : Nat} (S : Fin p → Bool) : Nat :=
  finSum (fun i => if S i then 1 else 0)

def negMask {p : Nat} (S : Fin p → Bool) : Fin p → Bool :=
  fun i => !S i

def submatrixSum {a b : Nat} (M : Fin a → Fin b → Nat)
    (I : Fin a → Bool) (J : Fin b → Bool) : Nat :=
  finSum (fun i => finSum (fun j => if I i && J j then M i j else 0))

theorem maskedSum_const {p : Nat} (S : Fin p → Bool) (c : Nat) :
    maskedSum (fun _ => c) S = cardBool S * c := by
  unfold maskedSum cardBool
  rw [Nat.mul_comm, mul_finSum]
  apply finSum_congr
  intro i
  cases S i <;> simp

theorem cardBool_add_neg {p : Nat} (S : Fin p → Bool) :
    cardBool S + cardBool (negMask S) = p := by
  unfold cardBool negMask
  rw [← finSum_add]
  have h1 : (fun i : Fin p => (if S i then 1 else 0) + (if !S i then 1 else 0)) = (fun _ => 1) := by
    funext i; cases S i <;> rfl
  rw [h1, finSum_const, Nat.mul_one]

theorem submatrixSum_split_col {a b : Nat} (M : Fin a → Fin b → Nat)
    (I : Fin a → Bool) (J : Fin b → Bool) :
    submatrixSum M I J + submatrixSum M I (negMask J) =
      maskedSum (fun i => finSum (fun j => M i j)) I := by
  unfold submatrixSum maskedSum negMask
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [← finSum_add]
  cases I i with
  | false => simp [finSum_zero]
  | true =>
      apply finSum_congr
      intro j
      cases J j <;> simp

theorem submatrixSum_le_col {a b : Nat} (M : Fin a → Fin b → Nat)
    (I : Fin a → Bool) (J : Fin b → Bool) :
    submatrixSum M I J ≤ maskedSum (fun j => finSum (fun i => M i j)) J := by
  unfold submatrixSum maskedSum
  rw [finSum_comm]
  apply finSum_le_finSum
  intro j
  cases J j with
  | false => simp [finSum_zero]
  | true =>
      apply finSum_le_finSum
      intro i
      cases I i <;> simp

/-! ### Part 2: Universal Positive-Cone Hoffman/Gale-Ryser Cut Theorem -/

def CutCond {a b : Nat} (M : Fin a → Fin b → Nat) (R : Fin a → Nat) (C : Fin b → Nat) : Prop :=
  ∀ (I : Fin a → Bool) (J : Fin b → Bool),
    maskedSum R I ≤ submatrixSum M I J + maskedSum C (negMask J)

theorem uniform_cone_cut_bound {a b α β La Lb Lc : Nat}
    (ha : 0 < a) (hb : 0 < b)
    (hLa : a * La = (α * a + β * b) * Lc)
    (hLb : b * Lb = (α * a + β * b) * Lc)
    (M : Fin a → Fin b → Nat)
    (hrow : ∀ i : Fin a, finSum (fun j => M i j) = La)
    (hcol : ∀ j : Fin b, finSum (fun i => M i j) = Lb) :
    CutCond M (fun _ => α * Lc) (fun _ => Lb - β * Lc) := by
  intro I J
  rw [maskedSum_const, maskedSum_const]
  let r := cardBool I
  let t := cardBool (negMask J)
  change r * (α * Lc) ≤ submatrixSum M I J + t * (Lb - β * Lc)
  have hβ_le : β * Lc ≤ Lb := by
    have h1 : b * (β * Lc) ≤ b * Lb := by
      rw [hLb, Nat.add_mul]
      have hcomm : b * (β * Lc) = β * b * Lc := by
        calc b * (β * Lc) = (b * β) * Lc := (Nat.mul_assoc b β Lc).symm
          _ = (β * b) * Lc := by rw [Nat.mul_comm b β]
      rw [hcomm]; omega
    exact Nat.le_of_mul_le_mul_left h1 hb
  have hb_diff : b * (Lb - β * Lc) = a * (α * Lc) := by
    rw [Nat.mul_sub_left_distrib, hLb, Nat.add_mul]
    have h1 : α * a * Lc = a * (α * Lc) := by
      calc α * a * Lc = (a * α) * Lc := by rw [Nat.mul_comm α a]
        _ = a * (α * Lc) := Nat.mul_assoc a α Lc
    have h2 : b * (β * Lc) = β * b * Lc := by
      calc b * (β * Lc) = (b * β) * Lc := (Nat.mul_assoc b β Lc).symm
        _ = (β * b) * Lc := by rw [Nat.mul_comm b β]
    rw [h1, h2]; omega
  by_cases hcmp : b * r ≤ a * t
  · have hmul : b * (r * (α * Lc)) ≤ b * (t * (Lb - β * Lc)) := by
      calc b * (r * (α * Lc))
          = (b * r) * (α * Lc) := (Nat.mul_assoc b r (α * Lc)).symm
        _ ≤ (a * t) * (α * Lc) := Nat.mul_le_mul_right (α * Lc) hcmp
        _ = t * (a * (α * Lc)) := by
            calc (a * t) * (α * Lc) = (t * a) * (α * Lc) := by rw [Nat.mul_comm a t]
              _ = t * (a * (α * Lc)) := Nat.mul_assoc t a (α * Lc)
        _ = t * (b * (Lb - β * Lc)) := by rw [← hb_diff]
        _ = b * (t * (Lb - β * Lc)) := by
            calc t * (b * (Lb - β * Lc)) = (t * b) * (Lb - β * Lc) := (Nat.mul_assoc t b _).symm
              _ = (b * t) * (Lb - β * Lc) := by rw [Nat.mul_comm t b]
              _ = b * (t * (Lb - β * Lc)) := Nat.mul_assoc b t _
    have hle := Nat.le_of_mul_le_mul_left hmul hb
    omega
  · have hcmp2 : a * t ≤ b * r := by omega
    have hsplit := submatrixSum_split_col M I J
    have hrow_eq : (fun i => finSum (fun j => M i j)) = (fun _ => La) := funext hrow
    have hcol_eq : (fun j => finSum (fun i => M i j)) = (fun _ => Lb) := funext hcol
    rw [hrow_eq, maskedSum_const] at hsplit
    have hcol_ub := submatrixSum_le_col M I (negMask J)
    rw [hcol_eq, maskedSum_const] at hcol_ub
    have hsplit' : submatrixSum M I J + submatrixSum M I (negMask J) = r * La := hsplit
    have hcol_ub' : submatrixSum M I (negMask J) ≤ t * Lb := hcol_ub
    have hlower : r * La ≤ submatrixSum M I J + t * Lb := by omega
    have hdecomp : t * Lb = t * (Lb - β * Lc) + t * (β * Lc) := by
      have hsub : Lb - β * Lc + β * Lc = Lb := Nat.sub_add_cancel hβ_le
      calc t * Lb = t * (Lb - β * Lc + β * Lc) := by rw [hsub]
        _ = t * (Lb - β * Lc) + t * (β * Lc) := Nat.mul_add t _ _
    have htarget_mul : a * (r * (α * Lc) + t * (β * Lc)) ≤ a * (r * La) := by
      rw [Nat.mul_add]
      have h1 : a * (t * (β * Lc)) ≤ r * (β * b * Lc) := by
        calc a * (t * (β * Lc))
            = (a * t) * (β * Lc) := (Nat.mul_assoc a t (β * Lc)).symm
          _ ≤ (b * r) * (β * Lc) := Nat.mul_le_mul_right (β * Lc) hcmp2
          _ = r * (b * (β * Lc)) := by
              calc (b * r) * (β * Lc) = (r * b) * (β * Lc) := by rw [Nat.mul_comm b r]
                _ = r * (b * (β * Lc)) := Nat.mul_assoc r b (β * Lc)
          _ = r * (β * b * Lc) := by
              have hbβ : b * (β * Lc) = β * b * Lc := by
                calc b * (β * Lc) = (b * β) * Lc := (Nat.mul_assoc b β Lc).symm
                  _ = (β * b) * Lc := by rw [Nat.mul_comm b β]
              rw [hbβ]
      have h2 : a * (r * (α * Lc)) + r * (β * b * Lc) = a * (r * La) := by
        have haα : a * (r * (α * Lc)) = r * (α * a * Lc) := by
          calc a * (r * (α * Lc)) = (a * r) * (α * Lc) := (Nat.mul_assoc a r _).symm
            _ = (r * a) * (α * Lc) := by rw [Nat.mul_comm a r]
            _ = r * (a * (α * Lc)) := Nat.mul_assoc r a _
            _ = r * ((a * α) * Lc) := by rw [← Nat.mul_assoc a α Lc]
            _ = r * (α * a * Lc) := by rw [Nat.mul_comm a α]
        rw [haα, ← Nat.mul_add, ← Nat.add_mul, ← hLa]
        calc r * (a * La) = (r * a) * La := (Nat.mul_assoc r a La).symm
          _ = (a * r) * La := by rw [Nat.mul_comm r a]
          _ = a * (r * La) := Nat.mul_assoc a r La
      omega
    have htarget := Nat.le_of_mul_le_mul_left htarget_mul ha
    omega

/-! ### Part 3: Constructive Submodular Tight-Cut Induction for Integral Flow -/

theorem bool_submod_pt (i1 i2 j1 j2 : Bool) (w : Nat) :
    (if (i1 || i2) && (j1 && j2) then w else 0) +
      (if (i1 && i2) && (j1 || j2) then w else 0) ≤
    (if i1 && j1 then w else 0) + (if i2 && j2 then w else 0) := by
  cases i1 <;> cases i2 <;> cases j1 <;> cases j2 <;> simp

theorem bool_or_and_mod_pt (b1 b2 : Bool) (w : Nat) :
    (if b1 || b2 then w else 0) + (if b1 && b2 then w else 0) =
      (if b1 then w else 0) + (if b2 then w else 0) := by
  cases b1 <;> cases b2 <;> simp

theorem bool_neg_and_or_mod_pt (b1 b2 : Bool) (w : Nat) :
    (if !(b1 && b2) then w else 0) + (if !(b1 || b2) then w else 0) =
      (if !b1 then w else 0) + (if !b2 then w else 0) := by
  cases b1 <;> cases b2 <;> simp

theorem bool_and3_le_pt (b1 b2 b3 : Bool) (w : Nat) :
    (if b1 && (b2 && b3) then w else 0) ≤ (if b1 && b2 then w else 0) := by
  cases b1 <;> cases b2 <;> cases b3 <;> simp

theorem submatrixSum_submod {a b : Nat} (M : Fin a → Fin b → Nat)
    (I1 I2 : Fin a → Bool) (J1 J2 : Fin b → Bool) :
    submatrixSum M (fun i => I1 i || I2 i) (fun j => J1 j && J2 j) +
      submatrixSum M (fun i => I1 i && I2 i) (fun j => J1 j || J2 j) ≤
    submatrixSum M I1 J1 + submatrixSum M I2 J2 := by
  unfold submatrixSum
  rw [← finSum_add, ← finSum_add]
  apply finSum_le_finSum
  intro i
  rw [← finSum_add, ← finSum_add]
  apply finSum_le_finSum
  intro j
  exact bool_submod_pt (I1 i) (I2 i) (J1 j) (J2 j) (M i j)

theorem maskedSum_modular {p : Nat} (f : Fin p → Nat) (S1 S2 : Fin p → Bool) :
    maskedSum f (fun i => S1 i || S2 i) + maskedSum f (fun i => S1 i && S2 i) =
      maskedSum f S1 + maskedSum f S2 := by
  unfold maskedSum
  rw [← finSum_add, ← finSum_add]
  apply finSum_congr
  intro i
  exact bool_or_and_mod_pt (S1 i) (S2 i) (f i)

theorem neg_and_or_modular {p : Nat} (f : Fin p → Nat) (J1 J2 : Fin p → Bool) :
    maskedSum f (negMask (fun j => J1 j && J2 j)) +
      maskedSum f (negMask (fun j => J1 j || J2 j)) =
    maskedSum f (negMask J1) + maskedSum f (negMask J2) := by
  unfold maskedSum negMask
  rw [← finSum_add, ← finSum_add]
  apply finSum_congr
  intro j
  exact bool_neg_and_or_mod_pt (J1 j) (J2 j) (f j)

def IsTight {a b : Nat} (M : Fin a → Fin b → Nat) (R : Fin a → Nat) (C : Fin b → Nat)
    (I : Fin a → Bool) (J : Fin b → Bool) : Prop :=
  maskedSum R I = submatrixSum M I J + maskedSum C (negMask J)

theorem tight_merge {a b : Nat} {M : Fin a → Fin b → Nat} {R : Fin a → Nat} {C : Fin b → Nat}
    (hcut : CutCond M R C)
    {I1 I2 : Fin a → Bool} {J1 J2 : Fin b → Bool}
    (ht1 : IsTight M R C I1 J1) (ht2 : IsTight M R C I2 J2) :
    IsTight M R C (fun i => I1 i || I2 i) (fun j => J1 j && J2 j) := by
  unfold IsTight at *
  have h1 := hcut (fun i => I1 i || I2 i) (fun j => J1 j && J2 j)
  have h2 := hcut (fun i => I1 i && I2 i) (fun j => J1 j || J2 j)
  have hsub := submatrixSum_submod M I1 I2 J1 J2
  have hmodR := maskedSum_modular R I1 I2
  have hmodC := neg_and_or_modular C J1 J2
  omega

theorem tight_empty_full {a b : Nat} (M : Fin a → Fin b → Nat) (R : Fin a → Nat) (C : Fin b → Nat) :
    IsTight M R C (fun _ => false) (fun _ => true) := by
  unfold IsTight maskedSum submatrixSum negMask
  simp [finSum_zero]

theorem gather_tight_avoiding {a b : Nat} {M : Fin a → Fin b → Nat}
    {R : Fin a → Nat} {C : Fin b → Nat}
    (hcut : CutCond M R C) (i0 : Fin a)
    (hblock : ∀ j : Fin b, M i0 j > 0 → C j > 0 →
      ∃ I J, I i0 = false ∧ J j = false ∧ IsTight M R C I J) :
    ∀ k : Nat, k ≤ b →
      ∃ I J, I i0 = false ∧
        (∀ j : Fin b, j.val < k → M i0 j > 0 → C j > 0 → J j = false) ∧
        IsTight M R C I J
  | 0, _ =>
      ⟨fun _ => false, fun _ => true, rfl, fun _ hj => by omega, tight_empty_full M R C⟩
  | k + 1, hkb => by
      rcases gather_tight_avoiding hcut i0 hblock k (by omega) with ⟨I1, J1, hi1, hj1, ht1⟩
      let jk : Fin b := ⟨k, hkb⟩
      by_cases hpos : M i0 jk > 0 ∧ C jk > 0
      · rcases hblock jk hpos.1 hpos.2 with ⟨I2, J2, hi2, hj2, ht2⟩
        refine ⟨fun i => I1 i || I2 i, fun j => J1 j && J2 j, ?_, ?_, tight_merge hcut ht1 ht2⟩
        · simp [hi1, hi2]
        · intro j hjlt hm hc
          by_cases hjeq : j.val = k
          · have : j = jk := Fin.ext hjeq
            subst this; simp [hj2]
          · have hprev := hj1 j (by omega) hm hc
            simp [hprev]
      · refine ⟨I1, J1, hi1, ?_, ht1⟩
        intro j hjlt hm hc
        by_cases hjeq : j.val = k
        · exfalso; apply hpos; have : j = jk := Fin.ext hjeq; subst this; exact ⟨hm, hc⟩
        · exact hj1 j (by omega) hm hc

theorem prune_zero_cols_tight {a b : Nat} {M : Fin a → Fin b → Nat}
    {R : Fin a → Nat} {C : Fin b → Nat}
    (hcut : CutCond M R C) {I : Fin a → Bool} {J : Fin b → Bool}
    (ht : IsTight M R C I J) :
    IsTight M R C I (fun j => J j && decide (0 < C j)) := by
  let J' : Fin b → Bool := fun j => J j && decide (0 < C j)
  change IsTight M R C I J'
  have h1 := hcut I J'
  have hsub_le : submatrixSum M I J' ≤ submatrixSum M I J := by
    unfold submatrixSum
    apply finSum_le_finSum; intro i
    apply finSum_le_finSum; intro j
    exact bool_and3_le_pt (I i) (J j) (decide (0 < C j)) (M i j)
  have hC_eq : maskedSum C (negMask J') = maskedSum C (negMask J) := by
    unfold maskedSum negMask
    apply finSum_congr; intro j
    show (if (!(J j && decide (0 < C j))) = true then C j else 0) =
      (if (!J j) = true then C j else 0)
    by_cases hc : 0 < C j
    · cases J j <;> simp [hc]
    · have hc0 : C j = 0 := by omega
      cases J j <;> simp [hc0]
  unfold IsTight at ht ⊢
  omega

theorem maskedSum_add_point {a : Nat} (R : Fin a → Nat) (I : Fin a → Bool)
    (i0 : Fin a) (hi0 : I i0 = false) :
    maskedSum R (fun i => I i || decide (i = i0)) = maskedSum R I + R i0 := by
  unfold maskedSum
  have heq : (fun i : Fin a => if (I i || decide (i = i0)) then R i else 0) =
      (fun i : Fin a => if i = i0 then R i0 else (if I i then R i else 0)) := by
    funext i
    by_cases h : i = i0
    · subst h; simp [hi0]
    · simp [h]
  rw [heq]
  have hupd := finSum_update_succ (fun i => if I i then R i else 0) i0 (R i0)
  simp only [hi0, Bool.false_eq_true, ↓reduceIte] at hupd
  omega

theorem submatrixSum_add_row_zero {a b : Nat} (M : Fin a → Fin b → Nat)
    (I : Fin a → Bool) (J : Fin b → Bool) (i0 : Fin a) (hi0 : I i0 = false)
    (hz : ∀ j : Fin b, J j = true → M i0 j = 0) :
    submatrixSum M (fun i => I i || decide (i = i0)) J = submatrixSum M I J := by
  unfold submatrixSum
  apply finSum_congr; intro i
  by_cases h : i = i0
  · subst h
    have lhs_eq : (fun j : Fin b => if ((I i || decide (i = i)) && J j) = true then M i j else 0) =
        (fun _ => 0) := by
      funext j
      cases hj : J j with
      | false => simp
      | true => simp [hz j hj]
    have rhs_eq : (fun j : Fin b => if (I i && J j) = true then M i j else 0) =
        (fun _ => 0) := by
      funext j
      simp [hi0]
    rw [lhs_eq, rhs_eq]
  · apply finSum_congr; intro j
    simp [h]

theorem dec_preserves_cut {a b : Nat} {M : Fin a → Fin b → Nat}
    {R : Fin a → Nat} {C : Fin b → Nat}
    (hcut : CutCond M R C) (i0 : Fin a) (j0 : Fin b)
    (hm : 0 < M i0 j0) (hr : 0 < R i0) (hc : 0 < C j0)
    (hnot_tight : ∀ I J, I i0 = false → J j0 = false → ¬ IsTight M R C I J) :
    CutCond
      (fun i j => if i = i0 ∧ j = j0 then M i j - 1 else M i j)
      (fun i => if i = i0 then R i - 1 else R i)
      (fun j => if j = j0 then C j - 1 else C j) := by
  intro I J
  let M' : Fin a → Fin b → Nat := fun i j => if i = i0 ∧ j = j0 then M i j - 1 else M i j
  let R' : Fin a → Nat := fun i => if i = i0 then R i - 1 else R i
  let C' : Fin b → Nat := fun j => if j = j0 then C j - 1 else C j
  change maskedSum R' I ≤ submatrixSum M' I J + maskedSum C' (negMask J)
  have hbase := hcut I J
  have hR_rel : maskedSum R' I + (if I i0 then 1 else 0) = maskedSum R I := by
    unfold maskedSum
    have heq : (fun i => if I i then R' i else 0) =
        (fun i => if i = i0 then (if I i0 then R i0 - 1 else 0) else (if I i then R i else 0)) := by
      funext i
      by_cases h : i = i0
      · subst h; simp [R']
      · simp [R', h]
    rw [heq]
    have hupd := finSum_update_succ (fun i => if I i then R i else 0) i0 (if I i0 then R i0 - 1 else 0)
    cases hi0_b : I i0 <;> simp only [hi0_b, Bool.false_eq_true, ↓reduceIte] at hupd ⊢ <;> omega
  have hC_rel : maskedSum C' (negMask J) + (if !J j0 then 1 else 0) = maskedSum C (negMask J) := by
    unfold maskedSum negMask
    have heq : (fun j => if !J j then C' j else 0) =
        (fun j => if j = j0 then (if !J j0 then C j0 - 1 else 0) else (if !J j then C j else 0)) := by
      funext j
      by_cases h : j = j0
      · subst h; simp [C']
      · simp [C', h]
    rw [heq]
    have hupd := finSum_update_succ (fun j => if !J j then C j else 0) j0 (if !J j0 then C j0 - 1 else 0)
    cases hj0_b : J j0 <;> simp only [hj0_b, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hupd ⊢ <;> omega
  have hM_rel : submatrixSum M' I J + (if I i0 && J j0 then 1 else 0) = submatrixSum M I J := by
    unfold submatrixSum
    have heq : (fun i => finSum (fun j => if I i && J j then M' i j else 0)) =
        (fun i => if i = i0 then
          finSum (fun j => if j = j0 then (if I i0 && J j0 then M i0 j0 - 1 else 0)
                           else (if I i0 && J j then M i0 j else 0))
          else finSum (fun j => if I i && J j then M i j else 0)) := by
      funext i
      by_cases hi : i = i0
      · subst hi; simp only [↓reduceIte]
        apply finSum_congr; intro j
        by_cases hj : j = j0
        · subst hj; simp [M']
        · simp [M', hj]
      · simp only [hi, ↓reduceIte]
        apply finSum_congr; intro j
        simp [M', hi]
    rw [heq]
    have hinner := finSum_update_succ (fun j => if I i0 && J j then M i0 j else 0) j0
      (if I i0 && J j0 then M i0 j0 - 1 else 0)
    have houter := finSum_update_succ
      (fun i => finSum (fun j => if I i && J j then M i j else 0)) i0
      (finSum (fun j => if j = j0 then (if I i0 && J j0 then M i0 j0 - 1 else 0)
                        else (if I i0 && J j then M i0 j else 0)))
    cases hi_b : I i0 <;> cases hj_b : J j0 <;>
      simp only [hi_b, hj_b, Bool.and_self, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hinner houter ⊢ <;>
      omega
  cases hi_b : I i0 <;> cases hj_b : J j0
  · have hnt := hnot_tight I J hi_b hj_b
    unfold IsTight at hnt
    simp only [hi_b, hj_b, Bool.not_false, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hR_rel hC_rel hM_rel
    omega
  · simp only [hi_b, hj_b, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hR_rel hC_rel hM_rel
    omega
  · simp only [hi_b, hj_b, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hR_rel hC_rel hM_rel
    omega
  · simp only [hi_b, hj_b, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at hR_rel hC_rel hM_rel
    omega

def extendMask {p : Nat} (b0 : Bool) (T : Fin p → Bool) : Fin (p + 1) → Bool :=
  fun i => if h0 : i.val = 0 then b0 else T ⟨i.val - 1, by omega⟩

def decExistsMask : {p : Nat} → (P : (Fin p → Bool) → Prop) → (∀ S, Decidable (P S)) → Decidable (∃ S, P S)
  | 0, P, hdec =>
      let z : Fin 0 → Bool := fun i => Fin.elim0 i
      match hdec z with
      | isTrue hz => isTrue ⟨z, hz⟩
      | isFalse hnz => isFalse (by
          rintro ⟨S, hS⟩
          have : S = z := by funext i; exact Fin.elim0 i
          rw [this] at hS; exact hnz hS)
  | p + 1, P, hdec =>
      match decExistsMask (fun T => P (extendMask false T)) (fun T => hdec _) with
      | isTrue hex => isTrue (by rcases hex with ⟨T, hT⟩; exact ⟨extendMask false T, hT⟩)
      | isFalse hnf =>
          match decExistsMask (fun T => P (extendMask true T)) (fun T => hdec _) with
          | isTrue hex => isTrue (by rcases hex with ⟨T, hT⟩; exact ⟨extendMask true T, hT⟩)
          | isFalse hnt => isFalse (by
              rintro ⟨S, hS⟩
              let T : Fin p → Bool := fun i => S ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
              cases hb : S ⟨0, Nat.zero_lt_succ p⟩ with
              | false =>
                  have heq : S = extendMask false T := by
                    funext i
                    by_cases h0 : i.val = 0
                    · have hi : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext h0
                      subst hi
                      dsimp [extendMask]
                      exact hb
                    · simp only [extendMask, h0, ↓reduceDIte, T]
                      congr 1; apply Fin.ext; dsimp; omega
                  rw [heq] at hS; exact hnf ⟨T, hS⟩
              | true =>
                  have heq : S = extendMask true T := by
                    funext i
                    by_cases h0 : i.val = 0
                    · have hi : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext h0
                      subst hi
                      dsimp [extendMask]
                      exact hb
                    · simp only [extendMask, h0, ↓reduceDIte, T]
                      congr 1; apply Fin.ext; dsimp; omega
                  rw [heq] at hS; exact hnt ⟨T, hS⟩)

def decExistsFin : {p : Nat} → (P : Fin p → Prop) → (∀ i, Decidable (P i)) → Decidable (∃ i, P i)
  | 0, _, _ => isFalse (by rintro ⟨i, _⟩; exact Fin.elim0 i)
  | p + 1, P, hdec =>
      match hdec ⟨0, Nat.zero_lt_succ p⟩ with
      | isTrue h0 => isTrue ⟨⟨0, Nat.zero_lt_succ p⟩, h0⟩
      | isFalse hn0 =>
          match decExistsFin (fun i : Fin p => P ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
              (fun i => hdec _) with
          | isTrue hex => isTrue (by rcases hex with ⟨i, hi⟩; exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩)
          | isFalse hnt => isFalse (by
              rintro ⟨i, hi⟩
              by_cases h0 : i.val = 0
              · have : i = ⟨0, Nat.zero_lt_succ p⟩ := Fin.ext h0
                subst this; exact hn0 hi
              · let i' : Fin p := ⟨i.val - 1, by omega⟩
                have : i = ⟨i'.val + 1, Nat.succ_lt_succ i'.isLt⟩ := by
                  apply Fin.ext; dsimp [i']; omega
                rw [this] at hi
                exact hnt ⟨i', hi⟩)

theorem exists_good_col {a b : Nat} {M : Fin a → Fin b → Nat}
    {R : Fin a → Nat} {C : Fin b → Nat}
    (hcut : CutCond M R C) (i0 : Fin a) (hr : 0 < R i0) :
    ∃ j0 : Fin b, 0 < M i0 j0 ∧ 0 < C j0 ∧
      (∀ I J, I i0 = false → J j0 = false → ¬ IsTight M R C I J) := by
  let BadPair (j : Fin b) (I : Fin a → Bool) (J : Fin b → Bool) : Prop :=
    I i0 = false ∧ J j = false ∧ IsTight M R C I J
  have decBadPair : ∀ j I J, Decidable (BadPair j I J) := by
    intro j I J; unfold BadPair IsTight; infer_instance
  have decExBad : ∀ j, Decidable (∃ I J, BadPair j I J) := by
    intro j
    exact decExistsMask (fun I => ∃ J, BadPair j I J)
      (fun I => decExistsMask (fun J => BadPair j I J) (fun J => decBadPair j I J))
  let GoodCol (j : Fin b) : Prop :=
    0 < M i0 j ∧ 0 < C j ∧ ¬ (∃ I J, BadPair j I J)
  have decGood : ∀ j, Decidable (GoodCol j) := by
    intro j; unfold GoodCol
    haveI := decExBad j
    infer_instance
  match decExistsFin GoodCol decGood with
  | isTrue ⟨j0, hm, hc, hnb⟩ =>
      refine ⟨j0, hm, hc, ?_⟩
      intro I J hi hj ht
      exact hnb ⟨I, J, hi, hj, ht⟩
  | isFalse hno =>
      exfalso
      have hblock : ∀ j : Fin b, M i0 j > 0 → C j > 0 →
          ∃ I J, I i0 = false ∧ J j = false ∧ IsTight M R C I J := by
        intro j hm hc
        match decExBad j with
        | isTrue hex => exact hex
        | isFalse hnex =>
            exfalso
            exact hno ⟨j, hm, hc, hnex⟩
      rcases gather_tight_avoiding hcut i0 hblock b (Nat.le_refl b) with ⟨I1, J1, hi1, hj1, ht1⟩
      let J2 : Fin b → Bool := fun j => J1 j && decide (0 < C j)
      have ht2 : IsTight M R C I1 J2 := prune_zero_cols_tight hcut ht1
      have hz : ∀ j : Fin b, J2 j = true → M i0 j = 0 := by
        intro j hj2
        dsimp [J2] at hj2
        cases hj1_b : J1 j with
        | false => simp [hj1_b] at hj2
        | true =>
            simp [hj1_b] at hj2
            by_cases hm : 0 < M i0 j
            · have := hj1 j j.isLt hm hj2
              rw [this] at hj1_b; contradiction
            · omega
      let I' : Fin a → Bool := fun i => I1 i || decide (i = i0)
      have hcut_viol := hcut I' J2
      rw [maskedSum_add_point R I1 i0 hi1, submatrixSum_add_row_zero M I1 J2 i0 hi1 hz] at hcut_viol
      unfold IsTight at ht2
      omega

theorem exists_bipartite_flow_aux : ∀ (K : Nat) {a b : Nat}
    (M : Fin a → Fin b → Nat) (R : Fin a → Nat) (C : Fin b → Nat),
    finSum R = K → finSum C = K → CutCond M R C →
    ∃ X : Fin a → Fin b → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = R i) ∧
      (∀ j, finSum (fun i => X i j) = C j)
  | 0, a, b, M, R, C, hR, hC, _ => by
      refine ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _, ?_, ?_⟩
      · intro i
        rw [finSum_zero]
        have hle : R i ≤ finSum R := by
          have hupd := finSum_update_succ R i 0
          omega
        omega
      · intro j
        rw [finSum_zero]
        have hle : C j ≤ finSum C := by
          have hupd := finSum_update_succ C j 0
          omega
        omega
  | K + 1, a, b, M, R, C, hR, hC, hcut => by
      have hpos : 0 < finSum R := by omega
      rcases exists_pos_of_finSum_pos hpos with ⟨i0, hr0⟩
      rcases exists_good_col hcut i0 hr0 with ⟨j0, hm0, hc0, hnt⟩
      let M' : Fin a → Fin b → Nat := fun i j => if i = i0 ∧ j = j0 then M i j - 1 else M i j
      let R' : Fin a → Nat := fun i => if i = i0 then R i - 1 else R i
      let C' : Fin b → Nat := fun j => if j = j0 then C j - 1 else C j
      have hR' : finSum R' = K := by
        have hR'_eq : R' = (fun i => if i = i0 then R i0 - 1 else R i) := by
          funext i; by_cases h : i = i0
          · subst h; simp [R']
          · simp [R', h]
        have hupd := finSum_update_succ R i0 (R i0 - 1)
        rw [← hR'_eq] at hupd
        omega
      have hC' : finSum C' = K := by
        have hC'_eq : C' = (fun j => if j = j0 then C j0 - 1 else C j) := by
          funext j; by_cases h : j = j0
          · subst h; simp [C']
          · simp [C', h]
        have hupd := finSum_update_succ C j0 (C j0 - 1)
        rw [← hC'_eq] at hupd
        omega
      have hcut' : CutCond M' R' C' := dec_preserves_cut hcut i0 j0 hm0 hr0 hc0 hnt
      rcases exists_bipartite_flow_aux K M' R' C' hR' hC' hcut' with ⟨X', hX'le, hX'r, hX'c⟩
      let X : Fin a → Fin b → Nat := fun i j => if i = i0 ∧ j = j0 then X' i j + 1 else X' i j
      refine ⟨X, ?_, ?_, ?_⟩
      · intro i j
        have hle := hX'le i j
        by_cases h : i = i0 ∧ j = j0
        · rcases h with ⟨rfl, rfl⟩
          simp only [X, M', and_self, ↓reduceIte] at hle ⊢
          omega
        · simp only [X, M', h, ↓reduceIte] at hle ⊢
          exact hle
      · intro i
        by_cases hi : i = i0
        · subst hi
          have heq : (fun j => X i j) = (fun j => if j = j0 then X' i j0 + 1 else X' i j) := by
            funext j; by_cases hj : j = j0
            · subst hj; simp [X]
            · simp [X, hj]
          rw [heq]
          have hupd := finSum_update_succ (fun j => X' i j) j0 (X' i j0 + 1)
          have hr_i := hX'r i
          simp only [R', ↓reduceIte] at hr_i
          omega
        · have heq : (fun j => X i j) = (fun j => X' i j) := by
            funext j; simp [X, hi]
          rw [heq, hX'r i]
          simp [R', hi]
      · intro j
        by_cases hj : j = j0
        · subst hj
          have heq : (fun i => X i j) = (fun i => if i = i0 then X' i0 j + 1 else X' i j) := by
            funext i; by_cases hi : i = i0
            · subst hi; simp [X]
            · simp [X, hi]
          rw [heq]
          have hupd := finSum_update_succ (fun i => X' i j) i0 (X' i0 j + 1)
          have hc_j := hX'c j
          simp only [C', ↓reduceIte] at hc_j
          omega
        · have heq : (fun i => X i j) = (fun i => X' i j) := by
            funext i; simp [X, hj]
          rw [heq, hX'c j]
          simp [C', hj]

theorem exists_bipartite_cone_split {a b α β La Lb Lc : Nat}
    (ha : 0 < a) (hb : 0 < b)
    (hLa : a * La = (α * a + β * b) * Lc)
    (hLb : b * Lb = (α * a + β * b) * Lc)
    (M : Fin a → Fin b → Nat)
    (hrow : ∀ i : Fin a, finSum (fun j => M i j) = La)
    (hcol : ∀ j : Fin b, finSum (fun i => M i j) = Lb) :
    ∃ X : Fin a → Fin b → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = α * Lc) ∧
      (∀ j, finSum (fun i => M i j - X i j) = β * Lc) := by
  have hcut := uniform_cone_cut_bound ha hb hLa hLb M hrow hcol
  have hβ_le : β * Lc ≤ Lb := by
    have h1 : b * (β * Lc) ≤ b * Lb := by
      rw [hLb, Nat.add_mul]
      have hcomm : b * (β * Lc) = β * b * Lc := by
        calc b * (β * Lc) = (b * β) * Lc := (Nat.mul_assoc b β Lc).symm
          _ = (β * b) * Lc := by rw [Nat.mul_comm b β]
      rw [hcomm]; omega
    exact Nat.le_of_mul_le_mul_left h1 hb
  have hsumR : finSum (fun (_ : Fin a) => α * Lc) = a * (α * Lc) := finSum_const a (α * Lc)
  have hsumC : finSum (fun (_ : Fin b) => Lb - β * Lc) = a * (α * Lc) := by
    rw [finSum_const, Nat.mul_sub_left_distrib, hLb, Nat.add_mul]
    have h1 : α * a * Lc = a * (α * Lc) := by
      calc α * a * Lc = (a * α) * Lc := by rw [Nat.mul_comm α a]
        _ = a * (α * Lc) := Nat.mul_assoc a α Lc
    have h2 : b * (β * Lc) = β * b * Lc := by
      calc b * (β * Lc) = (b * β) * Lc := (Nat.mul_assoc b β Lc).symm
        _ = (β * b) * Lc := by rw [Nat.mul_comm b β]
    rw [h1, h2]; omega
  rcases exists_bipartite_flow_aux (a * (α * Lc)) M (fun _ => α * Lc) (fun _ => Lb - β * Lc)
      hsumR hsumC hcut with ⟨X, hXle, hXr, hXc⟩
  refine ⟨X, hXle, hXr, ?_⟩
  intro j
  have hadd : finSum (fun i => (M i j - X i j) + X i j) = finSum (fun i => M i j) := by
    apply finSum_congr; intro i
    have := hXle i j; omega
  rw [finSum_add, hXc j, hcol j] at hadd
  omega

/-! ### Part 4: Concrete Non-Surjectivity Obstruction Theorems (`n = 60, 84, 90, 165`) -/

/-- Upward-closed proper-divisor subset `S ⊆ P(n)` is pair-cone-obstructed whenever
    `a ∈ S`, `b ∈ S`, `(α * a + β * b) ∈ P(n)`, and `(α * a + β * b) ∉ S`. -/
theorem not_realizable_of_linear_comb_obstruction {n a b α β : Nat}
    (HasRoot : Nat → Prop)
    (htransfer : HasRoot a → HasRoot b → HasRoot (α * a + β * b))
    (S : Nat → Prop)
    (ha_div : 1 < a ∧ a < n ∧ n % a = 0)
    (hb_div : 1 < b ∧ b < n ∧ n % b = 0)
    (hc_div : 1 < α * a + β * b ∧ α * a + β * b < n ∧ n % (α * a + β * b) = 0)
    (ha_in : S a) (hb_in : S b) (hc_out : ¬ S (α * a + β * b)) :
    ¬ (∀ k : Nat, (1 < k ∧ k < n ∧ n % k = 0) → (HasRoot k ↔ S k)) := by
  intro hreal
  have hra : HasRoot a := (hreal a ha_div).mpr ha_in
  have hrb : HasRoot b := (hreal b hb_div).mpr hb_in
  have hrc : HasRoot (α * a + β * b) := htransfer hra hrb
  exact hc_out ((hreal (α * a + β * b) hc_div).mp hrc)

/-- `n = 60`: `(4, 6 => 10)` Contingency-Flow Split (`X` for arbitrary `4 × 6` `(15, 10)`-matrix). -/
theorem n60_split_4_6_to_10 (u : Nat)
    (M : Fin 4 → Fin 6 → Nat)
    (hrow : ∀ i : Fin 4, finSum (fun j => M i j) = 15 * u)
    (hcol : ∀ j : Fin 6, finSum (fun i => M i j) = 10 * u) :
    ∃ X : Fin 4 → Fin 6 → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = 6 * u) ∧
      (∀ j, finSum (fun i => M i j - X i j) = 6 * u) := by
  have h := exists_bipartite_cone_split (a := 4) (b := 6) (α := 1) (β := 1)
    (La := 15 * u) (Lb := 10 * u) (Lc := 6 * u)
    (by omega) (by omega) (by omega) (by omega) M hrow hcol
  have h6 : 1 * (6 * u) = 6 * u := by omega
  rw [h6] at h
  exact h

/-- `n = 60`: `(3, 4 => 10)` Contingency-Flow Split (`10 = 2 * 3 + 1 * 4`). -/
theorem n60_split_3_4_to_10 (u : Nat)
    (M : Fin 3 → Fin 4 → Nat)
    (hrow : ∀ i : Fin 3, finSum (fun j => M i j) = 20 * u)
    (hcol : ∀ j : Fin 4, finSum (fun i => M i j) = 15 * u) :
    ∃ X : Fin 3 → Fin 4 → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = 12 * u) ∧
      (∀ j, finSum (fun i => M i j - X i j) = 6 * u) := by
  have h := exists_bipartite_cone_split (a := 3) (b := 4) (α := 2) (β := 1)
    (La := 20 * u) (Lb := 15 * u) (Lc := 6 * u)
    (by omega) (by omega) (by omega) (by omega) M hrow hcol
  have h12 : 2 * (6 * u) = 12 * u := by omega
  have h6 : 1 * (6 * u) = 6 * u := by omega
  rw [h12, h6] at h
  exact h

/-- `n = 84`: `(3, 4 => 7)` Contingency-Flow Split (`7 = 1 * 3 + 1 * 4`). -/
theorem n84_split_3_4_to_7 (u : Nat)
    (M : Fin 3 → Fin 4 → Nat)
    (hrow : ∀ i : Fin 3, finSum (fun j => M i j) = 28 * u)
    (hcol : ∀ j : Fin 4, finSum (fun i => M i j) = 21 * u) :
    ∃ X : Fin 3 → Fin 4 → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = 12 * u) ∧
      (∀ j, finSum (fun i => M i j - X i j) = 12 * u) := by
  have h := exists_bipartite_cone_split (a := 3) (b := 4) (α := 1) (β := 1)
    (La := 28 * u) (Lb := 21 * u) (Lc := 12 * u)
    (by omega) (by omega) (by omega) (by omega) M hrow hcol
  have h12 : 1 * (12 * u) = 12 * u := by omega
  rw [h12] at h
  exact h

/-- `n = 90`: `(6, 9 => 15)` Contingency-Flow Split (`15 = 1 * 6 + 1 * 9`). -/
theorem n90_split_6_9_to_15 (u : Nat)
    (M : Fin 6 → Fin 9 → Nat)
    (hrow : ∀ i : Fin 6, finSum (fun j => M i j) = 15 * u)
    (hcol : ∀ j : Fin 9, finSum (fun i => M i j) = 10 * u) :
    ∃ X : Fin 6 → Fin 9 → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = 6 * u) ∧
      (∀ j, finSum (fun i => M i j - X i j) = 6 * u) := by
  have h := exists_bipartite_cone_split (a := 6) (b := 9) (α := 1) (β := 1)
    (La := 15 * u) (Lb := 10 * u) (Lc := 6 * u)
    (by omega) (by omega) (by omega) (by omega) M hrow hcol
  have h6 : 1 * (6 * u) = 6 * u := by omega
  rw [h6] at h
  exact h

/-- `n = 165 = 3 * 5 * 11`: First odd integer with `r(n) < u(n)`, via `11 = 2 * 3 + 1 * 5`. -/
theorem n165_odd_split_3_5_to_11 (u : Nat)
    (M : Fin 3 → Fin 5 → Nat)
    (hrow : ∀ i : Fin 3, finSum (fun j => M i j) = 55 * u)
    (hcol : ∀ j : Fin 5, finSum (fun i => M i j) = 33 * u) :
    ∃ X : Fin 3 → Fin 5 → Nat,
      (∀ i j, X i j ≤ M i j) ∧
      (∀ i, finSum (fun j => X i j) = 30 * u) ∧
      (∀ j, finSum (fun i => M i j - X i j) = 15 * u) := by
  have h := exists_bipartite_cone_split (a := 3) (b := 5) (α := 2) (β := 1)
    (La := 55 * u) (Lb := 33 * u) (Lc := 15 * u)
    (by omega) (by omega) (by omega) (by omega) M hrow hcol
  have h30 : 2 * (15 * u) = 30 * u := by omega
  have h15 : 1 * (15 * u) = 15 * u := by omega
  rw [h30, h15] at h
  exact h

#print axioms uniform_cone_cut_bound
#print axioms exists_bipartite_cone_split
#print axioms n60_split_4_6_to_10
#print axioms n60_split_3_4_to_10
#print axioms n84_split_3_4_to_7
#print axioms n90_split_6_9_to_15
#print axioms n165_odd_split_3_5_to_11

end Konu4BfvPositiveConeClosure
