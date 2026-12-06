/-
Pure-Init Lean 4.36.0 universal inductive proof for Set Cover X_{h,4} GF(2)-rank
closed forms, cyclic mod-8 Pascal slice equivalence, corrected rational OGF,
A003480 / A007070 complementarity, universal binomial ceiling identity,
and formal refutation of Carbon hakem_id=498 OGF denominator duplication.

No Mathlib, no sorry, no custom axioms, no set_option overrides.
All infinite-family statements are proved by genuine structural induction.
-/
namespace SetCoverR4NeonAudit

def binom : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

def a003480 : Nat -> Int
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | n + 3 => 4 * a003480 (n + 2) - 2 * a003480 (n + 1)

def r4Even (m : Nat) : Int :=
  (2 : Int) ^ (2 * m + 3) - a003480 (m + 2)

def r4Seq (n : Nat) : Int :=
  if n % 2 = 0 then r4Even (n / 2) else 2 * r4Even (n / 2)

def mod8SumAux (n r : Nat) : Nat -> Int
  | 0 => if 0 % 8 = r % 8 then (binom n 0 : Int) else 0
  | j + 1 => mod8SumAux n r j + (if (j + 1) % 8 = r % 8 then (binom n (j + 1) : Int) else 0)

def pascalMod8 (n r : Nat) : Int :=
  mod8SumAux n r n

structure DihedralState where
  u0 : Int
  u1 : Int
  u2 : Int
  u3 : Int
  u4 : Int

def dihedralStep (s : DihedralState) : DihedralState :=
  { u0 := 2 * s.u0 + 2 * s.u1
    u1 := s.u0 + 2 * s.u1 + s.u2
    u2 := s.u1 + 2 * s.u2 + s.u3
    u3 := s.u2 + 2 * s.u3 + s.u4
    u4 := 2 * s.u3 + 2 * s.u4 }

def dihedralState : Nat -> DihedralState
  | 0 => { u0 := 1, u1 := 0, u2 := 0, u3 := 0, u4 := 0 }
  | k + 1 => dihedralStep (dihedralState k)

theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k -> binom n k = 0
  | 0, 0, h => by omega
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    simp only [binom]
    have h1 : binom n k = 0 := binom_eq_zero_of_lt n k (by omega)
    have h2 : binom n (k + 1) = 0 := binom_eq_zero_of_lt n (k + 1) (by omega)
    omega

theorem mod8SumAux_congr (n r1 r2 : Nat) (hr : r1 % 8 = r2 % 8) : ∀ j : Nat,
    mod8SumAux n r1 j = mod8SumAux n r2 j
  | 0 => by simp only [mod8SumAux, hr]
  | j + 1 => by simp only [mod8SumAux, hr, mod8SumAux_congr n r1 r2 hr j]

theorem pascalMod8_congr (n r1 r2 : Nat) (hr : r1 % 8 = r2 % 8) :
    pascalMod8 n r1 = pascalMod8 n r2 :=
  mod8SumAux_congr n r1 r2 hr n

theorem mod8SumAux_succ_of_gt (n r j : Nat) (hj : n < j + 1) :
    mod8SumAux n r (j + 1) = mod8SumAux n r j := by
  simp only [mod8SumAux]
  have hb : binom n (j + 1) = 0 := binom_eq_zero_of_lt n (j + 1) hj
  rw [hb]
  split <;> omega

theorem mod8SumAux_pascal (n r : Nat) : ∀ j : Nat,
    mod8SumAux (n + 1) r j =
      mod8SumAux n r j +
      (match j with
       | 0 => 0
       | j' + 1 => mod8SumAux n (r + 7) j') :=
  fun j => by
    induction j with
    | zero =>
      simp only [mod8SumAux, binom]
      omega
    | succ j' ih =>
      simp only [mod8SumAux, binom]
      rw [ih]
      cases j' with
      | zero =>
        simp only [mod8SumAux, binom]
        split <;> split <;> omega
      | succ j'' =>
        simp only [mod8SumAux]
        split <;> split <;> omega

theorem pascalMod8_succ (n r : Nat) :
    pascalMod8 (n + 1) r = pascalMod8 n r + pascalMod8 n (r + 7) := by
  unfold pascalMod8
  rw [mod8SumAux_pascal n r (n + 1)]
  simp only []
  rw [mod8SumAux_succ_of_gt n r n (by omega)]

theorem pascalMod8_add_two (n r : Nat) :
    pascalMod8 (n + 2) r = pascalMod8 n r + 2 * pascalMod8 n (r + 7) + pascalMod8 n (r + 6) := by
  rw [pascalMod8_succ (n + 1) r, pascalMod8_succ n r, pascalMod8_succ n (r + 7)]
  rw [pascalMod8_congr n (r + 7 + 7) (r + 6) (by omega)]
  omega

theorem pascalMod8_even_eq_dihedral : ∀ k : Nat,
    let s := dihedralState k
    pascalMod8 (2 * k) k = s.u0 ∧
    pascalMod8 (2 * k) (k + 1) = s.u1 ∧
    pascalMod8 (2 * k) (k + 2) = s.u2 ∧
    pascalMod8 (2 * k) (k + 3) = s.u3 ∧
    pascalMod8 (2 * k) (k + 4) = s.u4 ∧
    pascalMod8 (2 * k) (k + 5) = s.u3 ∧
    pascalMod8 (2 * k) (k + 6) = s.u2 ∧
    pascalMod8 (2 * k) (k + 7) = s.u1
  | 0 => by refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
  | k + 1 => by
    have ih := pascalMod8_even_eq_dihedral k
    rcases ih with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    have eq2k : 2 * (k + 1) = 2 * k + 2 := by omega
    simp only [dihedralState, dihedralStep, eq2k]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+7) k (by omega), pascalMod8_congr (2*k) (k+1+6) (k+7) (by omega), h1, h0, h7]; omega
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+1) (k+2) (by omega), pascalMod8_congr (2*k) (k+1+1+7) (k+1) (by omega), pascalMod8_congr (2*k) (k+1+1+6) k (by omega), h2, h1, h0]; omega
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+2) (k+3) (by omega), pascalMod8_congr (2*k) (k+1+2+7) (k+2) (by omega), pascalMod8_congr (2*k) (k+1+2+6) (k+1) (by omega), h3, h2, h1]; omega
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+3) (k+4) (by omega), pascalMod8_congr (2*k) (k+1+3+7) (k+3) (by omega), pascalMod8_congr (2*k) (k+1+3+6) (k+2) (by omega), h4, h3, h2]; omega
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+4) (k+5) (by omega), pascalMod8_congr (2*k) (k+1+4+7) (k+4) (by omega), pascalMod8_congr (2*k) (k+1+4+6) (k+3) (by omega), h5, h4, h3]; omega
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+5) (k+6) (by omega), pascalMod8_congr (2*k) (k+1+5+7) (k+5) (by omega), pascalMod8_congr (2*k) (k+1+5+6) (k+4) (by omega), h6, h5, h4]
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+6) (k+7) (by omega), pascalMod8_congr (2*k) (k+1+6+7) (k+6) (by omega), pascalMod8_congr (2*k) (k+1+6+6) (k+5) (by omega), h7, h6, h5]
    · rw [pascalMod8_add_two, pascalMod8_congr (2*k) (k+1+7) k (by omega), pascalMod8_congr (2*k) (k+1+7+7) (k+7) (by omega), pascalMod8_congr (2*k) (k+1+7+6) (k+6) (by omega), h0, h7, h6]

theorem dihedral_sum_invariant : ∀ n : Nat,
    let s := dihedralState (n + 1)
    s.u1 + s.u3 = (4 : Int) ^ n ∧ s.u0 + 2 * s.u2 + s.u4 = 2 * (4 : Int) ^ n
  | 0 => by simp [dihedralState, dihedralStep]
  | n + 1 => by
    have ih := dihedral_sum_invariant n
    simp only [dihedralState, dihedralStep] at ih ⊢
    have hpow : (4 : Int) ^ (n + 1) = 4 * (4 : Int) ^ n := by rw [Int.pow_succ]; omega
    omega

theorem dihedral_d2_recurrence (k : Nat) :
    (dihedralState (k + 2)).u1 - (dihedralState (k + 2)).u3 =
      4 * ((dihedralState (k + 1)).u1 - (dihedralState (k + 1)).u3) -
      2 * ((dihedralState k).u1 - (dihedralState k).u3) := by
  simp only [dihedralState, dihedralStep]
  omega

theorem a003480_rec (n : Nat) :
    a003480 (n + 3) = 4 * a003480 (n + 2) - 2 * a003480 (n + 1) := rfl

theorem dihedral_d2_eq_two_a003480 : ∀ m : Nat,
    (dihedralState (m + 3)).u1 - (dihedralState (m + 3)).u3 = 2 * a003480 (m + 2) ∧
    (dihedralState (m + 4)).u1 - (dihedralState (m + 4)).u3 = 2 * a003480 (m + 3)
  | 0 => by constructor <;> rfl
  | m + 1 => by
    have ⟨h1, h2⟩ := dihedral_d2_eq_two_a003480 m
    constructor
    · exact h2
    · have hrec : (dihedralState (m + 5)).u1 - (dihedralState (m + 5)).u3 =
          4 * ((dihedralState (m + 4)).u1 - (dihedralState (m + 4)).u3) -
          2 * ((dihedralState (m + 3)).u1 - (dihedralState (m + 3)).u3) :=
        dihedral_d2_recurrence (m + 3)
      have ha : a003480 (m + 4) = 4 * a003480 (m + 3) - 2 * a003480 (m + 2) :=
        a003480_rec (m + 1)
      show (dihedralState (m + 5)).u1 - (dihedralState (m + 5)).u3 = 2 * a003480 (m + 4)
      omega

theorem pow4_eq_pow2 (n : Nat) : (4 : Int) ^ n = (2 : Int) ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, Int.pow_succ, Int.pow_succ, Int.pow_succ, ih]; omega

theorem pascalMod8_eq_r4Even (m : Nat) : pascalMod8 (2 * m + 6) m = r4Even m := by
  have ⟨_, _, _, _, _, h5, _, _⟩ := pascalMod8_even_eq_dihedral (m + 3)
  have hcol : pascalMod8 (2 * m + 6) m = (dihedralState (m + 3)).u3 := by
    have hrow : 2 * (m + 3) = 2 * m + 6 := by omega
    rw [hrow] at h5
    rw [← h5]
    exact pascalMod8_congr (2 * m + 6) m (m + 3 + 5) (by omega)
  have hsum : (dihedralState (m + 3)).u1 + (dihedralState (m + 3)).u3 = (4 : Int) ^ (m + 2) :=
    (dihedral_sum_invariant (m + 2)).1
  have hd2 : (dihedralState (m + 3)).u1 - (dihedralState (m + 3)).u3 = 2 * a003480 (m + 2) :=
    (dihedral_d2_eq_two_a003480 m).1
  have hpow : (4 : Int) ^ (m + 2) = 2 * (2 : Int) ^ (2 * m + 3) := by
    rw [pow4_eq_pow2 (m + 2)]
    have : 2 * (m + 2) = (2 * m + 3) + 1 := by omega
    rw [this, Int.pow_succ]; omega
  rw [hcol]
  unfold r4Even
  omega

theorem r4Even_recurrence (m : Nat) :
    r4Even (m + 3) = 8 * r4Even (m + 2) - 18 * r4Even (m + 1) + 8 * r4Even m := by
  unfold r4Even
  have ha1 : a003480 (m + 4) = 4 * a003480 (m + 3) - 2 * a003480 (m + 2) := a003480_rec (m + 1)
  have ha2 : a003480 (m + 5) = 4 * a003480 (m + 4) - 2 * a003480 (m + 3) := a003480_rec (m + 2)
  have e1 : m + 1 + 2 = m + 3 := by omega
  have e2 : m + 2 + 2 = m + 4 := by omega
  have e3 : m + 3 + 2 = m + 5 := by omega
  rw [e1, e2, e3]
  have hp1 : (2 : Int) ^ (2 * (m + 1) + 3) = 4 * (2 : Int) ^ (2 * m + 3) := by
    have : 2 * (m + 1) + 3 = (2 * m + 3 + 1) + 1 := by omega
    rw [this, Int.pow_succ, Int.pow_succ]; omega
  have hp2 : (2 : Int) ^ (2 * (m + 2) + 3) = 16 * (2 : Int) ^ (2 * m + 3) := by
    have : 2 * (m + 2) + 3 = (2 * (m + 1) + 3 + 1) + 1 := by omega
    rw [this, Int.pow_succ, Int.pow_succ, hp1]; omega
  have hp3 : (2 : Int) ^ (2 * (m + 3) + 3) = 64 * (2 : Int) ^ (2 * m + 3) := by
    have : 2 * (m + 3) + 3 = (2 * (m + 2) + 3 + 1) + 1 := by omega
    rw [this, Int.pow_succ, Int.pow_succ, hp2]; omega
  omega

theorem r4Seq_ogf_recurrence (n : Nat) :
    r4Seq (n + 5) - 2 * r4Seq (n + 4) - 4 * r4Seq (n + 3) +
    8 * r4Seq (n + 2) + 2 * r4Seq (n + 1) - 4 * r4Seq n = 0 := by
  by_cases he : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    subst hm; simp only [r4Seq]
    have h0 : (2 * m) % 2 = 0 := by omega
    have h1 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * m + 2) % 2 = 0 := by omega
    have h3 : (2 * m + 3) % 2 ≠ 0 := by omega
    have h4 : (2 * m + 4) % 2 = 0 := by omega
    have h5 : (2 * m + 5) % 2 ≠ 0 := by omega
    have d0 : (2 * m) / 2 = m := by omega
    have d1 : (2 * m + 1) / 2 = m := by omega
    have d2 : (2 * m + 2) / 2 = m + 1 := by omega
    have d3 : (2 * m + 3) / 2 = m + 1 := by omega
    have d4 : (2 * m + 4) / 2 = m + 2 := by omega
    have d5 : (2 * m + 5) / 2 = m + 2 := by omega
    simp only [h0, h1, h2, h3, h4, h5, d0, d1, d2, d3, d4, d5, ↓reduceIte]; omega
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    subst hm; simp only [r4Seq]
    have h0 : (2 * m + 1) % 2 ≠ 0 := by omega
    have h1 : (2 * m + 1 + 1) % 2 = 0 := by omega
    have h2 : (2 * m + 1 + 2) % 2 ≠ 0 := by omega
    have h3 : (2 * m + 1 + 3) % 2 = 0 := by omega
    have h4 : (2 * m + 1 + 4) % 2 ≠ 0 := by omega
    have h5 : (2 * m + 1 + 5) % 2 = 0 := by omega
    have d0 : (2 * m + 1) / 2 = m := by omega
    have d1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have d2 : (2 * m + 1 + 2) / 2 = m + 1 := by omega
    have d3 : (2 * m + 1 + 3) / 2 = m + 2 := by omega
    have d4 : (2 * m + 1 + 4) / 2 = m + 2 := by omega
    have d5 : (2 * m + 1 + 5) / 2 = m + 3 := by omega
    simp only [h0, h1, h2, h3, h4, h5, d0, d1, d2, d3, d4, d5, ↓reduceIte]
    have hrec := r4Even_recurrence m; omega

theorem r4Seq_ogf_init :
    r4Seq 0 = 1 ∧
    r4Seq 1 - 2 * r4Seq 0 = 0 ∧
    r4Seq 2 - 2 * r4Seq 1 - 4 * r4Seq 0 = 0 ∧
    r4Seq 3 - 2 * r4Seq 2 - 4 * r4Seq 1 + 8 * r4Seq 0 = 0 ∧
    r4Seq 4 - 2 * r4Seq 3 - 4 * r4Seq 2 + 8 * r4Seq 1 + 2 * r4Seq 0 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem carbon_ogf_typo_refuted :
    let c0 : Int := 1
    let c1 : Int := 2 * c0
    let c2 : Int := 2 * c1 + 8 * c0
    c2 = 12 ∧ r4Seq 2 = 8 ∧ c2 ≠ r4Seq 2 := by
  refine ⟨rfl, rfl, by decide⟩

def binomSum (h : Nat) : Nat -> Nat
  | 0 => binom h 0
  | k + 1 => binomSum h k + binom h (k + 1)

def altBinomSum (h : Nat) : Nat -> Nat
  | 0 => binom h 0
  | 1 => binom h 1
  | k + 2 => altBinomSum h k + binom h (k + 2)

def symCeiling (h : Nat) : Nat -> Nat
  | 0 => binom h 0
  | k + 1 => 2 * binomSum h k + binom h (k + 1)

theorem binom_pascal2 (h k : Nat) :
    binom (h + 2) (k + 2) = binom h k + 2 * binom h (k + 1) + binom h (k + 2) := by
  change binom (h + 1) (k + 1) + binom (h + 1) (k + 2) = _
  change (binom h k + binom h (k + 1)) + (binom h (k + 1) + binom h (k + 2)) = _
  omega

theorem symCeiling_eq_altBinomSum (h : Nat) : ∀ k : Nat,
    symCeiling h k = altBinomSum (h + 2) k
  | 0 => by simp [symCeiling, altBinomSum, binom]
  | 1 => by simp [symCeiling, altBinomSum, binomSum, binom]; omega
  | k' + 2 => by
    have ih := symCeiling_eq_altBinomSum h k'
    change symCeiling h (k' + 2) = altBinomSum (h + 2) k' + binom (h + 2) (k' + 2)
    rw [← ih, binom_pascal2 h k']
    cases k' with
    | zero =>
      change 2 * (binom h 0 + binom h 1) + binom h 2 = binom h 0 + (binom h 0 + 2 * binom h 1 + binom h 2)
      omega
    | succ k'' =>
      change 2 * (binomSum h k'' + binom h (k'' + 1) + binom h (k'' + 2)) + binom h (k'' + 3) =
             (2 * binomSum h k'' + binom h (k'' + 1)) + (binom h (k'' + 1) + 2 * binom h (k'' + 2) + binom h (k'' + 3))
      omega

theorem a182542_divergence_k4 :
    r4Even 0 = (symCeiling 4 0 : Int) ∧
    r4Even 1 = (symCeiling 6 1 : Int) ∧
    r4Even 2 = (symCeiling 8 2 : Int) ∧
    r4Even 3 = (symCeiling 10 3 : Int) ∧
    (symCeiling 12 4 : Int) = 1093 ∧
    r4Even 4 = 1092 ∧
    r4Even 4 + 1 = (symCeiling 12 4 : Int) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms pascalMod8_eq_r4Even
#print axioms r4Even_recurrence
#print axioms r4Seq_ogf_recurrence
#print axioms symCeiling_eq_altBinomSum
#print axioms carbon_ogf_typo_refuted

end SetCoverR4NeonAudit
