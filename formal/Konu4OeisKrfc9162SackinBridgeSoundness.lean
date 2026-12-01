-- SPDX-License-Identifier: MIT
/-
Pure-Init Lean 4.36.0 (--trust=0, -DwarningAsError=true, zero decide, zero sorry)
Formalizes the general-n RFC 9162 Section 2.1.4 consistency proof length sequences
K_RFC9162(n), F_RFC9162(n), and Sackin / total leaf-depth index I_RFC9162(n) (OEIS A396769),
their universal identities for all n >= 1, equivalence with the 2-variable SUBPROOF(m, D_n, b)
summation over m = 1..n, the power-of-two jump law K_RFC9162(2^d + 1) = K_RFC9162(2^d) + 2^d,
and the non-commutative Monoid odd-power involution theorem on 8-torsion elements.
-/

namespace Konu4OeisKrfc9162SackinBridgeSoundness

/-- Largest power of two less than or equal to `m` (returns `0` when `m = 0`). -/
def highestPow2Le (m : Nat) : Nat :=
  if h0 : m = 0 then 0
  else if h1 : m = 1 then 1
  else 2 * highestPow2Le (m / 2)
termination_by m
decreasing_by omega

/-- Largest power of two strictly less than `n` (`k = 2^(floor(log2(n-1)))` in RFC 9162 Sec 2.1.1). -/
def splitPow2 (n : Nat) : Nat :=
  highestPow2Le (n - 1)

theorem t01_highestPow2Le_bounds : ∀ m : Nat, 1 ≤ m →
    1 ≤ highestPow2Le m ∧ highestPow2Le m ≤ m ∧ m < 2 * highestPow2Le m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    unfold highestPow2Le
    split
    · omega
    · split
      · omega
      · have hm2 : 1 ≤ m / 2 := by omega
        have hlt : m / 2 < m := by omega
        have ⟨hpos, hle, hlt2⟩ := ih (m / 2) hlt hm2
        omega

theorem t02_splitPow2_bounds {n : Nat} (hn : 2 ≤ n) :
    1 ≤ splitPow2 n ∧ splitPow2 n < n ∧ n ≤ 2 * splitPow2 n := by
  unfold splitPow2
  have ⟨h1, h2, h3⟩ := t01_highestPow2Le_bounds (n - 1) (by omega)
  omega

/-- Powers of two `2^d`. -/
def pow2 : Nat → Nat
  | 0 => 1
  | d + 1 => 2 * pow2 d

theorem t03_pow2_pos (d : Nat) : 1 ≤ pow2 d := by
  induction d with
  | zero => exact Nat.le_refl 1
  | succ d ih =>
    unfold pow2
    omega

theorem t04_highestPow2Le_pow2 (d : Nat) : highestPow2Le (pow2 d) = pow2 d := by
  induction d with
  | zero =>
    unfold pow2
    rw [highestPow2Le]
    simp
  | succ d ih =>
    have hp : 1 ≤ pow2 d := t03_pow2_pos d
    have h0 : ¬ (2 * pow2 d = 0) := by omega
    have h1 : ¬ (2 * pow2 d = 1) := by omega
    have hdiv : (2 * pow2 d) / 2 = pow2 d := Nat.mul_div_cancel_left (pow2 d) (Nat.zero_lt_succ 1)
    unfold pow2
    conv => lhs; rw [highestPow2Le]
    simp only [h0, h1, ↓reduceDIte, hdiv, ih]

theorem t05_splitPow2_pow2_add_one (d : Nat) : splitPow2 (pow2 d + 1) = pow2 d := by
  unfold splitPow2
  have hsub : (pow2 d + 1) - 1 = pow2 d := by omega
  rw [hsub]
  exact t04_highestPow2Le_pow2 d

/-- Exact node count emitted by RFC 9162 Section 2.1.2 `SUBPROOF(m, D_n, b)` for `1 ≤ m ≤ n`. -/
def subproofLen (m n : Nat) (b : Bool) : Nat :=
  if h : n ≤ 1 then
    if b then 0 else 1
  else if m ≥ n then
    if b then 0 else 1
  else
    let k := splitPow2 n
    have _hk := t02_splitPow2_bounds (n := n) (by omega)
    if m ≤ k then
      subproofLen m k b + 1
    else
      subproofLen (m - k) (n - k) false + 1
termination_by n
decreasing_by
  all_goals omega

/-- Helper recurrence `F_RFC9162(n)` (`b = false` cumulative subproof length for `n ≥ 1`). -/
def seqF (n : Nat) : Nat :=
  if h : n ≤ 1 then
    if n = 0 then 0 else 1
  else
    let k := splitPow2 n
    have _hk := t02_splitPow2_bounds (n := n) (by omega)
    seqF k + seqF (n - k) + (n - 1)
termination_by n
decreasing_by
  all_goals omega

/-- RFC 9162 left-complete Merkle tree total leaf-depth / Sackin index `I_RFC9162(n)` (`OEIS A396769`). -/
def seqI (n : Nat) : Nat :=
  if h : n ≤ 1 then
    0
  else
    let k := splitPow2 n
    have _hk := t02_splitPow2_bounds (n := n) (by omega)
    seqI k + seqI (n - k) + n
termination_by n
decreasing_by
  all_goals omega

/-- Ceiling binary logarithm `ceil(log_2(n))` (`OEIS A029837` for `n ≥ 1`). -/
def ceilLog2 (n : Nat) : Nat :=
  if h : n ≤ 1 then
    0
  else
    let k := splitPow2 n
    have _hk := t02_splitPow2_bounds (n := n) (by omega)
    ceilLog2 k + 1
termination_by n
decreasing_by
  all_goals omega

/-- RFC 9162 cumulative consistency proof length `K_RFC9162(n)` (`b = true`). -/
def seqK (n : Nat) : Nat :=
  if h : n ≤ 1 then
    0
  else
    let k := splitPow2 n
    have _hk := t02_splitPow2_bounds (n := n) (by omega)
    seqK k + seqF (n - k) + (n - 2)
termination_by n
decreasing_by
  all_goals omega

/-- Universal OEIS `rifo` shift identity: `F_RFC9162(n) = A396769(n) + 1` for every `n ≥ 1`. -/
theorem t06_seqF_eq_seqI_add_one : ∀ n : Nat, 1 ≤ n → seqF n = seqI n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n ≤ 1
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [seqF, seqI]
      simp
    · have hn2 : 2 ≤ n := by omega
      have hk := t02_splitPow2_bounds hn2
      have ihL := ih (splitPow2 n) hk.2.1 hk.1
      have ihR := ih (n - splitPow2 n) (by omega) (by omega)
      rw [seqF, seqI]
      simp only [h1, ↓reduceDIte]
      omega

/-- Universal Sackin-bridge identity: `K_RFC9162(n) + ceil(log_2(n)) = A396769(n)` for every `n ≥ 1`. -/
theorem t07_seqK_add_ceilLog2_eq_seqI : ∀ n : Nat, 1 ≤ n → seqK n + ceilLog2 n = seqI n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n ≤ 1
    · have hn1 : n = 1 := by omega
      subst hn1
      rw [seqK, ceilLog2, seqI]
      simp
    · have hn2 : 2 ≤ n := by omega
      have hk := t02_splitPow2_bounds hn2
      have ihK := ih (splitPow2 n) hk.2.1 hk.1
      have hFR := t06_seqF_eq_seqI_add_one (n - splitPow2 n) (by omega)
      rw [seqK, ceilLog2, seqI]
      simp only [h1, ↓reduceDIte]
      omega

/-- Universal difference between `F_RFC9162(n)` and `K_RFC9162(n)`: `K(n) + ceil(log_2(n)) + 1 = F(n)`. -/
theorem t08_seqK_add_ceilLog2_add_one_eq_seqF {n : Nat} (hn : 1 ≤ n) :
    seqK n + ceilLog2 n + 1 = seqF n := by
  have h1 := t06_seqF_eq_seqI_add_one n hn
  have h2 := t07_seqK_add_ceilLog2_eq_seqI n hn
  omega

/-- Power-of-two jump law: `K_RFC9162(2^d + 1) = K_RFC9162(2^d) + 2^d` for every `d : Nat`. -/
theorem t09_seqK_pow2_add_one_jump (d : Nat) :
    seqK (pow2 d + 1) = seqK (pow2 d) + pow2 d := by
  have hp : 1 ≤ pow2 d := t03_pow2_pos d
  have hnot1 : ¬ (pow2 d + 1 ≤ 1) := by omega
  have hsp : splitPow2 (pow2 d + 1) = pow2 d := t05_splitPow2_pow2_add_one d
  have hsub : (pow2 d + 1) - pow2 d = 1 := by omega
  have hf1 : seqF 1 = 1 := by
    rw [seqF]
    simp
  conv => lhs; rw [seqK]
  simp only [hnot1, ↓reduceDIte, hsp, hsub, hf1]
  omega

/-- Right-subtree invariance: when `splitPow2 n < m < n`, `SUBPROOF(m, D_n, true)` and
`SUBPROOF(m, D_n, false)` emit the exact same number of nodes. -/
theorem t10_subproofLen_right_branch_eq {m n : Nat} (hn : 2 ≤ n) (hmn : m < n)
    (hgt : splitPow2 n < m) : subproofLen m n true = subproofLen m n false := by
  have h1 : ¬ (n ≤ 1) := by omega
  have h2 : ¬ (m ≥ n) := by omega
  have h3 : ¬ (m ≤ splitPow2 n) := by omega
  conv => lhs; rw [subproofLen]; simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
  conv => rhs; rw [subproofLen]; simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]

/-- Node-count sandwich for every `(m, n)`: `subproofLen m n true ≤ subproofLen m n false` and
`subproofLen m n false ≤ subproofLen m n true + 1`. -/
theorem t11_subproofLen_true_false_sandwich : ∀ n m : Nat,
    subproofLen m n true ≤ subproofLen m n false ∧
    subproofLen m n false ≤ subproofLen m n true + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m
    by_cases h1 : n ≤ 1
    · rw [subproofLen, subproofLen]
      simp [h1]
    · by_cases h2 : m ≥ n
      · rw [subproofLen, subproofLen]
        simp [h1, h2]
      · have hk := t02_splitPow2_bounds (n := n) (by omega)
        by_cases h3 : m ≤ splitPow2 n
        · have ⟨ih1, ih2⟩ := ih (splitPow2 n) hk.2.1 m
          rw [subproofLen, subproofLen]
          simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          omega
        · rw [subproofLen, subproofLen]
          simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          omega

/-- Prefix sum `∑_{m=1}^{u} f(m)` for `u : Nat`. -/
def sumFromOne (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | u + 1 => sumFromOne f u + f (u + 1)

theorem t12_sumFromOne_congr {f g : Nat → Nat} {u : Nat}
    (hfg : ∀ m, 1 ≤ m → m ≤ u → f m = g m) : sumFromOne f u = sumFromOne g u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    unfold sumFromOne
    have ih' := ih (fun m hm1 hmu => hfg m hm1 (by omega))
    have hlast := hfg (u + 1) (by omega) (by omega)
    omega

theorem t13_sumFromOne_add_const (f : Nat → Nat) (c u : Nat) :
    sumFromOne (fun m => f m + c) u = sumFromOne f u + u * c := by
  induction u with
  | zero =>
    unfold sumFromOne
    omega
  | succ u ih =>
    unfold sumFromOne
    rw [ih, Nat.succ_mul]
    omega

theorem t14_sumFromOne_split (f : Nat → Nat) (k r : Nat) :
    sumFromOne f (k + r) = sumFromOne f k + sumFromOne (fun j => f (k + j)) r := by
  induction r with
  | zero =>
    have hk0 : k + 0 = k := Nat.add_zero k
    rw [hk0, sumFromOne]
    omega
  | succ r ih =>
    have hstep : k + (r + 1) = (k + r) + 1 := by omega
    rw [hstep, sumFromOne, sumFromOne, ih]
    have hidx : (k + r) + 1 = k + (r + 1) := by omega
    rw [hidx]
    omega

/-- Equivalence Theorem 1: For all `n ≥ 1`, summing `subproofLen m n false` over `m = 1..n`
equals the logarithmic recurrence `seqF n` (`F_RFC9162(n)`). -/
theorem t15_sum_subproofLen_false_eq_seqF : ∀ n : Nat, 1 ≤ n →
    sumFromOne (fun m => subproofLen m n false) n = seqF n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n ≤ 1
    · have hn1 : n = 1 := by omega
      subst hn1
      unfold sumFromOne
      rw [subproofLen, seqF]
      simp [sumFromOne]
    · have hn2 : 2 ≤ n := by omega
      have hk := t02_splitPow2_bounds hn2
      let k := splitPow2 n
      have hk_def : k = splitPow2 n := rfl
      let r := n - k
      have hr_def : r = n - k := rfl
      have hkr : k + r = n := by omega
      have hsplit : sumFromOne (fun m => subproofLen m n false) n =
          sumFromOne (fun m => subproofLen m n false) k +
          sumFromOne (fun j => subproofLen (k + j) n false) r := by
        have hs := t14_sumFromOne_split (fun m => subproofLen m n false) k r
        rw [hkr] at hs
        exact hs
      have hleft_congr : sumFromOne (fun m => subproofLen m n false) k =
          sumFromOne (fun m => subproofLen m k false + 1) k := by
        apply t12_sumFromOne_congr
        intro m _hm1 hmk
        have hmn : ¬ (m ≥ n) := by omega
        conv => lhs; rw [subproofLen]; simp only [h1, hmn, ← hk_def, hmk, ↓reduceDIte, ↓reduceIte]
      have hleft : sumFromOne (fun m => subproofLen m n false) k = seqF k + k := by
        rw [hleft_congr, t13_sumFromOne_add_const, ih k hk.2.1 hk.1, Nat.mul_one]
      have hrm1_split : sumFromOne (fun j => subproofLen (k + j) n false) r =
          sumFromOne (fun j => subproofLen (k + j) n false) (r - 1) +
          subproofLen n n false := by
        have hr_eq : (r - 1) + 1 = r := by omega
        conv => lhs; rw [← hr_eq, sumFromOne]
        have hlast_idx : k + (r - 1 + 1) = n := by omega
        rw [hlast_idx]
      have hright_congr : sumFromOne (fun j => subproofLen (k + j) n false) (r - 1) =
          sumFromOne (fun j => subproofLen j r false + 1) (r - 1) := by
        apply t12_sumFromOne_congr
        intro j hj1 hjr
        have hjn : ¬ (k + j ≥ n) := by omega
        have hjk : ¬ (k + j ≤ k) := by omega
        have hsub : (k + j) - k = j := by omega
        conv => lhs; rw [subproofLen]; simp only [h1, hjn, ← hk_def, ← hr_def, hjk, hsub, ↓reduceDIte, ↓reduceIte]
      have hlast_r : subproofLen r r false = 1 := by
        rw [subproofLen]
        by_cases hr1 : r ≤ 1
        · simp [hr1]
        · simp [hr1]
      have hlast_n : subproofLen n n false = 1 := by
        rw [subproofLen]
        simp [h1]
      have hfull_r : seqF r = sumFromOne (fun j => subproofLen j r false) (r - 1) + 1 := by
        have ihr := (ih r (by omega) (by omega)).symm
        have hr_eq : (r - 1) + 1 = r := by omega
        rw [ihr]
        conv => lhs; rw [← hr_eq, sumFromOne]
        rw [hr_eq, hlast_r]
      rw [hsplit, hleft, hrm1_split, hright_congr, t13_sumFromOne_add_const, Nat.mul_one, hlast_n]
      conv => rhs; rw [seqF]; simp only [h1, ← hk_def, ← hr_def, ↓reduceDIte]
      omega

/-- Equivalence Theorem 2: For all `n ≥ 1`, summing `subproofLen m n true` over `m = 1..n`
equals the logarithmic recurrence `seqK n` (`K_RFC9162(n)`). -/
theorem t16_sum_subproofLen_true_eq_seqK : ∀ n : Nat, 1 ≤ n →
    sumFromOne (fun m => subproofLen m n true) n = seqK n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n ≤ 1
    · have hn1 : n = 1 := by omega
      subst hn1
      unfold sumFromOne
      rw [subproofLen, seqK]
      simp [sumFromOne]
    · have hn2 : 2 ≤ n := by omega
      have hk := t02_splitPow2_bounds hn2
      let k := splitPow2 n
      have hk_def : k = splitPow2 n := rfl
      let r := n - k
      have hr_def : r = n - k := rfl
      have hkr : k + r = n := by omega
      have hsplit : sumFromOne (fun m => subproofLen m n true) n =
          sumFromOne (fun m => subproofLen m n true) k +
          sumFromOne (fun j => subproofLen (k + j) n true) r := by
        have hs := t14_sumFromOne_split (fun m => subproofLen m n true) k r
        rw [hkr] at hs
        exact hs
      have hleft_congr : sumFromOne (fun m => subproofLen m n true) k =
          sumFromOne (fun m => subproofLen m k true + 1) k := by
        apply t12_sumFromOne_congr
        intro m _hm1 hmk
        have hmn : ¬ (m ≥ n) := by omega
        conv => lhs; rw [subproofLen]; simp only [h1, hmn, ← hk_def, hmk, ↓reduceDIte, ↓reduceIte]
      have hleft : sumFromOne (fun m => subproofLen m n true) k = seqK k + k := by
        rw [hleft_congr, t13_sumFromOne_add_const, ih k hk.2.1 hk.1, Nat.mul_one]
      have hrm1_split : sumFromOne (fun j => subproofLen (k + j) n true) r =
          sumFromOne (fun j => subproofLen (k + j) n true) (r - 1) +
          subproofLen n n true := by
        have hr_eq : (r - 1) + 1 = r := by omega
        conv => lhs; rw [← hr_eq, sumFromOne]
        have hlast_idx : k + (r - 1 + 1) = n := by omega
        rw [hlast_idx]
      have hright_congr : sumFromOne (fun j => subproofLen (k + j) n true) (r - 1) =
          sumFromOne (fun j => subproofLen j r false + 1) (r - 1) := by
        apply t12_sumFromOne_congr
        intro j hj1 hjr
        have hjn : ¬ (k + j ≥ n) := by omega
        have hjk : ¬ (k + j ≤ k) := by omega
        have hsub : (k + j) - k = j := by omega
        conv => lhs; rw [subproofLen]; simp only [h1, hjn, ← hk_def, ← hr_def, hjk, hsub, ↓reduceDIte, ↓reduceIte]
      have hlast_r : subproofLen r r false = 1 := by
        rw [subproofLen]
        by_cases hr1 : r ≤ 1
        · simp [hr1]
        · simp [hr1]
      have hlast_n : subproofLen n n true = 0 := by
        rw [subproofLen]
        simp [h1]
      have hfull_r : seqF r = sumFromOne (fun j => subproofLen j r false) (r - 1) + 1 := by
        have ihr := (t15_sum_subproofLen_false_eq_seqF r (by omega)).symm
        have hr_eq : (r - 1) + 1 = r := by omega
        rw [ihr]
        conv => lhs; rw [← hr_eq, sumFromOne]
        rw [hr_eq, hlast_r]
      rw [hsplit, hleft, hrm1_split, hright_congr, t13_sumFromOne_add_const, Nat.mul_one, hlast_n]
      conv => rhs; rw [seqK]; simp only [h1, ← hk_def, ← hr_def, ↓reduceDIte]
      omega

/-- Pure-Init minimal Monoid structure (no commutativity or inverses assumed). -/
structure RawMonoid (M : Type u) where
  one : M
  mul : M → M → M
  one_mul : ∀ a : M, mul one a = a
  mul_one : ∀ a : M, mul a one = a
  mul_assoc : ∀ a b c : M, mul (mul a b) c = mul a (mul b c)

def mpow {M : Type u} (S : RawMonoid M) (g : M) : Nat → M
  | 0 => S.one
  | n + 1 => S.mul (mpow S g n) g

theorem mpow_add {M : Type u} (S : RawMonoid M) (g : M) (a b : Nat) :
    mpow S g (a + b) = S.mul (mpow S g a) (mpow S g b) := by
  induction b with
  | zero =>
    rw [Nat.add_zero]
    exact (S.mul_one (mpow S g a)).symm
  | succ b ih =>
    rw [Nat.add_succ, mpow, mpow, ih, S.mul_assoc]

theorem mpow_mul {M : Type u} (S : RawMonoid M) (g : M) (a b : Nat) :
    mpow S g (a * b) = mpow S (mpow S g a) b := by
  induction b with
  | zero =>
    rw [Nat.mul_zero]
    rfl
  | succ b ih =>
    rw [Nat.mul_succ, mpow_add, mpow, ih]

theorem mpow_one_base {M : Type u} (S : RawMonoid M) (n : Nat) :
    mpow S S.one n = S.one := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mpow, ih, S.one_mul]

/-- Every `u * (u + 1)` is even (`∃ m, u * (u + 1) = 2 * m`), hence `(2 * u + 1)^2 = 8 * m + 1`. -/
theorem t17_odd_square_eq_eight_mul_add_one (u : Nat) :
    ∃ m : Nat, (2 * u + 1) * (2 * u + 1) = 8 * m + 1 := by
  have heven : ∀ v : Nat, ∃ m : Nat, v * (v + 1) = 2 * m := by
    intro v
    induction v with
    | zero => exact ⟨0, rfl⟩
    | succ v ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨m + (v + 1), ?_⟩
      calc
        (v + 1) * (v + 1 + 1) = (v + 1) * (v + 1) + (v + 1) * 1 := Nat.mul_add (v + 1) (v + 1) 1
        _ = (v * (v + 1) + 1 * (v + 1)) + (v + 1) * 1 := by rw [Nat.add_mul]
        _ = 2 * m + 1 * (v + 1) + (v + 1) * 1 := by rw [hm]
        _ = 2 * (m + (v + 1)) := by omega
  rcases heven u with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hexp : (2 * u + 1) * (2 * u + 1) = 4 * (u * (u + 1)) + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h4 : (2 * u) * (2 * u) + 2 * u + 2 * u = 4 * (u * (u + 1)) := by
      rw [Nat.mul_add, Nat.mul_one]
      have hsq : (2 * u) * (2 * u) = 4 * (u * u) := by
        calc
          (2 * u) * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc 2 u (2 * u)
          _ = 2 * (2 * u * u) := by rw [Nat.mul_comm u (2 * u)]
          _ = 2 * (2 * (u * u)) := by rw [Nat.mul_assoc 2 u u]
          _ = 4 * (u * u) := by rw [← Nat.mul_assoc 2 2 (u * u)]
      rw [hsq]
      omega
    omega
  omega

/-- Non-commutative Monoid 8-torsion odd-power involution theorem (`t21` generalized). -/
theorem t18_noncomm_monoid_odd_pow_torsion8_involution {M : Type u} (S : RawMonoid M)
    (g : M) (hg8 : mpow S g 8 = S.one) (u : Nat) :
    mpow S (mpow S g (2 * u + 1)) (2 * u + 1) = g := by
  rcases t17_odd_square_eq_eight_mul_add_one u with ⟨m, hm⟩
  rw [← mpow_mul S g (2 * u + 1) (2 * u + 1), hm, mpow_add, mpow_mul S g 8 m, hg8,
      mpow_one_base, S.one_mul]
  unfold mpow
  exact S.one_mul g

#print axioms t01_highestPow2Le_bounds
#print axioms t02_splitPow2_bounds
#print axioms t05_splitPow2_pow2_add_one
#print axioms t06_seqF_eq_seqI_add_one
#print axioms t07_seqK_add_ceilLog2_eq_seqI
#print axioms t08_seqK_add_ceilLog2_add_one_eq_seqF
#print axioms t09_seqK_pow2_add_one_jump
#print axioms t10_subproofLen_right_branch_eq
#print axioms t11_subproofLen_true_false_sandwich
#print axioms t15_sum_subproofLen_false_eq_seqF
#print axioms t16_sum_subproofLen_true_eq_seqK
#print axioms t17_odd_square_eq_eight_mul_add_one
#print axioms t18_noncomm_monoid_odd_pow_torsion8_involution

end Konu4OeisKrfc9162SackinBridgeSoundness
