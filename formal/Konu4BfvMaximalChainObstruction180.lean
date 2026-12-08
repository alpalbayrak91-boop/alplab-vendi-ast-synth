-- SPDX-License-Identifier: MIT
/-
Copyright (c) 2026 AlpLab Research. All rights reserved.
Pure-Init Lean 4 Formalization (0 Mathlib imports, 0 sorryAx, --trust=0):
Bouvel-Fertin-Vialette (arXiv:2612.05879v1, Sections 5.2 & 6)
Multi-Commodity Maximal-Chain Obstruction Theory at n = 180 = lcm(4, 9, 10):
1. Arbitrary-w Exact Half-Integer and Third-Integer Rounding Laws
2. Universal Pointwise Master Inequality: 3 * ceil(min(45a, 20b, 18c) / 12) <= 2a + 2b + 2c (for all a, b, c : Nat)
3. Universal w = 3 Simplex Domination Theorem (46/3 = 15 and 92/3 = 30 Unification Proof)
4. Unique w = 4 Simplex Exception ((2,1,1,0), (4,2,2,1), (5,2,2,1)) at Threshold 138/3 = 46 > 45
5. Explicit Farkas Dual Positivity (508 - 360 = 148) & Universal Transitive Four-Chain Signature Contradiction
-/

namespace Konu4BfvMaximalChainObstruction180

/-- Ceiling division `(x + L - 1) / L` on natural numbers. -/
def divCeil (x L : Nat) : Nat :=
  (x + L - 1) / L

/-- Two-way minimum on `Nat`. -/
def min2 (a b : Nat) : Nat :=
  if a ≤ b then a else b

/-- Three-way minimum on `Nat`. -/
def min3 (a b c : Nat) : Nat :=
  min2 a (min2 b c)

theorem min3_le_first (a b c : Nat) : min3 a b c ≤ a := by
  unfold min3 min2
  by_cases hbc : b ≤ c <;> simp [hbc]
  · by_cases hab : a ≤ b <;> simp [hab] <;> omega
  · by_cases hac : a ≤ c <;> simp [hac] <;> omega

theorem min3_le_second (a b c : Nat) : min3 a b c ≤ b := by
  unfold min3 min2
  by_cases hbc : b ≤ c <;> simp [hbc]
  · by_cases hab : a ≤ b <;> simp [hab] <;> omega
  · by_cases hac : a ≤ c <;> simp [hac] <;> omega

theorem min3_le_third (a b c : Nat) : min3 a b c ≤ c := by
  unfold min3 min2
  by_cases hbc : b ≤ c <;> simp [hbc]
  · by_cases hab : a ≤ b <;> simp [hab] <;> omega
  · by_cases hac : a ≤ c <;> simp [hac] <;> omega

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

theorem divCeil_add_mul (x L k : Nat) (hL : 0 < L) :
    divCeil (x + k * L) L = divCeil x L + k := by
  unfold divCeil
  have hrew : x + k * L + L - 1 = (x + L - 1) + k * L := by omega
  rw [hrew, Nat.add_mul_div_right _ _ hL]

/-! ### Part 1: Arbitrary-`w` Exact Rounding Laws for Even `10`-Compositions and `3`-Divisible `9`-Compositions -/

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

def subMaskSum : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | x :: xs, b :: bs => (if b then x else 0) + subMaskSum xs bs

theorem even_ten_half_rounding_exact (cs : List Nat) (heven : ∀ c ∈ cs, c % 2 = 0) :
    2 * listSum (cs.map (fun c => (3 * c) / 2)) = 3 * listSum cs ∧
    ∀ ms : List Bool, 12 * subMaskSum (cs.map (fun c => (3 * c) / 2)) ms = 18 * subMaskSum cs ms := by
  induction cs with
  | nil =>
    simp [listSum, subMaskSum]
  | cons c tail ih =>
    have hc : c % 2 = 0 := heven c List.mem_cons_self
    have htail : ∀ x ∈ tail, x % 2 = 0 := fun x hx => heven x (List.mem_cons_of_mem c hx)
    rcases ih htail with ⟨hsum, hmask⟩
    refine ⟨?_, ?_⟩
    · simp [listSum]
      omega
    · intro ms
      cases ms with
      | nil => simp [subMaskSum]
      | cons b bs =>
        have hb := hmask bs
        cases b <;> simp [subMaskSum] <;> omega

theorem mult3_nine_third_rounding_exact (bs : List Nat) (hdiv3 : ∀ b ∈ bs, b % 3 = 0) :
    3 * listSum (bs.map (fun b => (5 * b) / 3)) = 5 * listSum bs ∧
    ∀ ms : List Bool, 12 * subMaskSum (bs.map (fun b => (5 * b) / 3)) ms = 20 * subMaskSum bs ms := by
  induction bs with
  | nil =>
    simp [listSum, subMaskSum]
  | cons b tail ih =>
    have hb0 : b % 3 = 0 := hdiv3 b List.mem_cons_self
    have htail : ∀ x ∈ tail, x % 3 = 0 := fun x hx => hdiv3 x (List.mem_cons_of_mem b hx)
    rcases ih htail with ⟨hsum, hmask⟩
    refine ⟨?_, ?_⟩
    · simp [listSum]
      omega
    · intro ms
      cases ms with
      | nil => simp [subMaskSum]
      | cons flag flags =>
        have hf := hmask flags
        cases flag <;> simp [subMaskSum] <;> omega

/-! ### Part 2: Universal Pointwise Master Inequality & `w = 3` Simplex Domination Theorem -/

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
  | zero => intro r hr _; omega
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

theorem universal_ceiling_barrier_45_20_18_12 (m : Nat) :
    3 * divCeil m 12 ≤ 2 * divCeil m 45 + 2 * divCeil m 20 + 2 * divCeil m 18 := by
  let r := m % 180
  let q := m / 180
  have hmod : r < 180 := Nat.mod_lt m (by decide)
  have hdiv : m = r + q * 180 := by have h := Nat.div_add_mod m 180; omega
  have hc12 : divCeil m 12 = divCeil r 12 + q * 15 := by
    have h1 : m = r + (q * 15) * 12 := by omega
    rw [h1, divCeil_add_mul r 12 (q * 15) (by decide)]
  have hc45 : divCeil m 45 = divCeil r 45 + q * 4 := by
    have h1 : m = r + (q * 4) * 45 := by omega
    rw [h1, divCeil_add_mul r 45 (q * 4) (by decide)]
  have hc20 : divCeil m 20 = divCeil r 20 + q * 9 := by
    have h1 : m = r + (q * 9) * 20 := by omega
    rw [h1, divCeil_add_mul r 20 (q * 9) (by decide)]
  have hc18 : divCeil m 18 = divCeil r 18 + q * 10 := by
    have h1 : m = r + (q * 10) * 18 := by omega
    rw [h1, divCeil_add_mul r 18 (q * 10) (by decide)]
  have hbool := checkBarrierRange_sound 180 r hmod checkBarrierRange_180
  unfold barrierHoldsAt at hbool
  have hbase : 3 * divCeil r 12 ≤ 2 * divCeil r 45 + 2 * divCeil r 20 + 2 * divCeil r 18 :=
    of_decide_eq_true hbool
  omega

theorem universal_pointwise_min3_ceil_bound (a b c : Nat) :
    3 * divCeil (min3 (45 * a) (20 * b) (18 * c)) 12 ≤ 2 * a + 2 * b + 2 * c := by
  let m := min3 (45 * a) (20 * b) (18 * c)
  show 3 * divCeil m 12 ≤ 2 * a + 2 * b + 2 * c
  have hm45 : m ≤ a * 45 := by
    have h := min3_le_first (45 * a) (20 * b) (18 * c); omega
  have hm20 : m ≤ b * 20 := by
    have h := min3_le_second (45 * a) (20 * b) (18 * c); omega
  have hm18 : m ≤ c * 18 := by
    have h := min3_le_third (45 * a) (20 * b) (18 * c); omega
  have hd45 : divCeil m 45 ≤ a := (divCeil_le_iff (by decide)).mpr hm45
  have hd20 : divCeil m 20 ≤ b := (divCeil_le_iff (by decide)).mpr hm20
  have hd18 : divCeil m 18 ≤ c := (divCeil_le_iff (by decide)).mpr hm18
  have hbar := universal_ceiling_barrier_45_20_18_12 m
  omega

theorem alloc_three_in_intervals (lo0 lo1 lo2 hi0 hi1 hi2 : Nat)
    (h0 : lo0 ≤ hi0) (h1 : lo1 ≤ hi1) (h2 : lo2 ≤ hi2)
    (hlo : lo0 + lo1 + lo2 ≤ 15)
    (hhi : 15 ≤ hi0 + hi1 + hi2) :
    let d0 := min2 hi0 (15 - lo1 - lo2)
    let d1 := min2 hi1 (15 - d0 - lo2)
    let d2 := 15 - d0 - d1
    d0 + d1 + d2 = 15 ∧
    lo0 ≤ d0 ∧ d0 ≤ hi0 ∧
    lo1 ≤ d1 ∧ d1 ≤ hi1 ∧
    lo2 ≤ d2 ∧ d2 ≤ hi2 := by
  show
    let d0 := min2 hi0 (15 - lo1 - lo2)
    let d1 := min2 hi1 (15 - d0 - lo2)
    let d2 := 15 - d0 - d1
    d0 + d1 + d2 = 15 ∧ lo0 ≤ d0 ∧ d0 ≤ hi0 ∧ lo1 ≤ d1 ∧ d1 ≤ hi1 ∧ lo2 ≤ d2 ∧ d2 ≤ hi2
  unfold min2
  by_cases h_c0 : hi0 ≤ 15 - lo1 - lo2
  · simp [h_c0]
    by_cases h_c1 : hi1 ≤ 15 - hi0 - lo2 <;> simp [h_c1] <;> omega
  · simp [h_c0]
    by_cases h_c1 : hi1 ≤ 15 - (15 - lo1 - lo2) - lo2 <;> simp [h_c1] <;> omega

theorem w3_coord_ceil_sum_le_15 (a b c : Nat) (ha : a ≤ 4) (hb : b ≤ 9) (hc : c ≤ 10) :
    divCeil (min3 (45 * a) (20 * b) (18 * c)) 12 +
    divCeil (min3 (45 * (4 - a)) (20 * (9 - b)) (18 * (10 - c))) 12 ≤ 15 := by
  have h1 := universal_pointwise_min3_ceil_bound a b c
  have h2 := universal_pointwise_min3_ceil_bound (4 - a) (9 - b) (10 - c)
  omega

theorem w3_singleton_ceil_sum_le_15 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat)
    (ha : a0 + a1 + a2 = 4) (hb : b0 + b1 + b2 = 9) (hc : c0 + c1 + c2 = 10) :
    divCeil (min3 (45 * a0) (20 * b0) (18 * c0)) 12 +
    divCeil (min3 (45 * a1) (20 * b1) (18 * c1)) 12 +
    divCeil (min3 (45 * a2) (20 * b2) (18 * c2)) 12 ≤ 15 := by
  have h0 := universal_pointwise_min3_ceil_bound a0 b0 c0
  have h1 := universal_pointwise_min3_ceil_bound a1 b1 c1
  have h2 := universal_pointwise_min3_ceil_bound a2 b2 c2
  omega

theorem w3_pair_ceil_sum_le_30 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat)
    (ha : a0 + a1 + a2 = 4) (hb : b0 + b1 + b2 = 9) (hc : c0 + c1 + c2 = 10) :
    divCeil (min3 (45 * (a1 + a2)) (20 * (b1 + b2)) (18 * (c1 + c2))) 12 +
    divCeil (min3 (45 * (a0 + a2)) (20 * (b0 + b2)) (18 * (c0 + c2))) 12 +
    divCeil (min3 (45 * (a0 + a1)) (20 * (b0 + b1)) (18 * (c0 + c1))) 12 ≤ 30 := by
  have h0 := universal_pointwise_min3_ceil_bound (a1 + a2) (b1 + b2) (c1 + c2)
  have h1 := universal_pointwise_min3_ceil_bound (a0 + a2) (b0 + b2) (c0 + c2)
  have h2 := universal_pointwise_min3_ceil_bound (a0 + a1) (b0 + b1) (c0 + c1)
  omega

def DominatesW3 (a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Nat) : Prop :=
  min3 (45 * a0) (20 * b0) (18 * c0) ≤ 12 * d0 ∧
  min3 (45 * a1) (20 * b1) (18 * c1) ≤ 12 * d1 ∧
  min3 (45 * a2) (20 * b2) (18 * c2) ≤ 12 * d2 ∧
  min3 (45 * (a0 + a1)) (20 * (b0 + b1)) (18 * (c0 + c1)) ≤ 12 * (d0 + d1) ∧
  min3 (45 * (a0 + a2)) (20 * (b0 + b2)) (18 * (c0 + c2)) ≤ 12 * (d0 + d2) ∧
  min3 (45 * (a1 + a2)) (20 * (b1 + b2)) (18 * (c1 + c2)) ≤ 12 * (d1 + d2)

theorem simplex_domination_w3_4_9_10_forces_15
    (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat)
    (ha : a0 + a1 + a2 = 4)
    (hb : b0 + b1 + b2 = 9)
    (hc : c0 + c1 + c2 = 10) :
    ∃ d0 d1 d2 : Nat,
      d0 + d1 + d2 = 15 ∧
      DominatesW3 a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 := by
  let lo0 := divCeil (min3 (45 * a0) (20 * b0) (18 * c0)) 12
  let lo1 := divCeil (min3 (45 * a1) (20 * b1) (18 * c1)) 12
  let lo2 := divCeil (min3 (45 * a2) (20 * b2) (18 * c2)) 12
  let req12 := divCeil (min3 (45 * (a1 + a2)) (20 * (b1 + b2)) (18 * (c1 + c2))) 12
  let req02 := divCeil (min3 (45 * (a0 + a2)) (20 * (b0 + b2)) (18 * (c0 + c2))) 12
  let req01 := divCeil (min3 (45 * (a0 + a1)) (20 * (b0 + b1)) (18 * (c0 + c1))) 12
  have hc0_sum : lo0 + req12 ≤ 15 := by
    have h := w3_coord_ceil_sum_le_15 a0 b0 c0 (by omega) (by omega) (by omega)
    have ha' : 4 - a0 = a1 + a2 := by omega
    have hb' : 9 - b0 = b1 + b2 := by omega
    have hc' : 10 - c0 = c1 + c2 := by omega
    rw [ha', hb', hc'] at h; exact h
  have hc1_sum : lo1 + req02 ≤ 15 := by
    have h := w3_coord_ceil_sum_le_15 a1 b1 c1 (by omega) (by omega) (by omega)
    have ha' : 4 - a1 = a0 + a2 := by omega
    have hb' : 9 - b1 = b0 + b2 := by omega
    have hc' : 10 - c1 = c0 + c2 := by omega
    rw [ha', hb', hc'] at h; exact h
  have hc2_sum : lo2 + req01 ≤ 15 := by
    have h := w3_coord_ceil_sum_le_15 a2 b2 c2 (by omega) (by omega) (by omega)
    have ha' : 4 - a2 = a0 + a1 := by omega
    have hb' : 9 - b2 = b0 + b1 := by omega
    have hc' : 10 - c2 = c0 + c1 := by omega
    rw [ha', hb', hc'] at h; exact h
  have hsing := w3_singleton_ceil_sum_le_15 a0 a1 a2 b0 b1 b2 c0 c1 c2 ha hb hc
  have hpair := w3_pair_ceil_sum_le_30 a0 a1 a2 b0 b1 b2 c0 c1 c2 ha hb hc
  let hi0 := 15 - req12
  let hi1 := 15 - req02
  let hi2 := 15 - req01
  have halloc := alloc_three_in_intervals lo0 lo1 lo2 hi0 hi1 hi2
    (by omega) (by omega) (by omega) hsing (by omega)
  let d0 := min2 hi0 (15 - lo1 - lo2)
  let d1 := min2 hi1 (15 - d0 - lo2)
  let d2 := 15 - d0 - d1
  have hsum : d0 + d1 + d2 = 15 := halloc.1
  have hd0_lo : lo0 ≤ d0 := halloc.2.1
  have hd0_hi : d0 ≤ hi0 := halloc.2.2.1
  have hd1_lo : lo1 ≤ d1 := halloc.2.2.2.1
  have hd1_hi : d1 ≤ hi1 := halloc.2.2.2.2.1
  have hd2_lo : lo2 ≤ d2 := halloc.2.2.2.2.2.1
  have hd2_hi : d2 ≤ hi2 := halloc.2.2.2.2.2.2
  refine ⟨d0, d1, d2, hsum, ?_⟩
  unfold DominatesW3
  have p0 : min3 (45 * a0) (20 * b0) (18 * c0) ≤ 12 * d0 := by
    have h := (divCeil_le_iff (L := 12) (by decide)).mp hd0_lo; omega
  have p1 : min3 (45 * a1) (20 * b1) (18 * c1) ≤ 12 * d1 := by
    have h := (divCeil_le_iff (L := 12) (by decide)).mp hd1_lo; omega
  have p2 : min3 (45 * a2) (20 * b2) (18 * c2) ≤ 12 * d2 := by
    have h := (divCeil_le_iff (L := 12) (by decide)).mp hd2_lo; omega
  have p01 : min3 (45 * (a0 + a1)) (20 * (b0 + b1)) (18 * (c0 + c1)) ≤ 12 * (d0 + d1) := by
    have hr : req01 ≤ d0 + d1 := by omega
    have h := (divCeil_le_iff (L := 12) (by decide)).mp hr; omega
  have p02 : min3 (45 * (a0 + a2)) (20 * (b0 + b2)) (18 * (c0 + c2)) ≤ 12 * (d0 + d2) := by
    have hr : req02 ≤ d0 + d2 := by omega
    have h := (divCeil_le_iff (L := 12) (by decide)).mp hr; omega
  have p12 : min3 (45 * (a1 + a2)) (20 * (b1 + b2)) (18 * (c1 + c2)) ≤ 12 * (d1 + d2) := by
    have hr : req12 ≤ d1 + d2 := by omega
    have h := (divCeil_le_iff (L := 12) (by decide)).mp hr; omega
  exact ⟨p0, p1, p2, p01, p02, p12⟩

/-! ### Part 3: Unique `w = 4` Simplex Exception & Explicit Farkas Venn Positivity -/

theorem w4_unique_exception_no_simplex_domination :
    ¬ ∃ d0 d1 d2 d3 : Nat,
        d0 + d1 + d2 + d3 = 15 ∧
        160 ≤ 12 * (d0 + d1 + d2) ∧
        135 ≤ 12 * (d0 + d1 + d3) ∧
        135 ≤ 12 * (d0 + d2 + d3) ∧
        90 ≤ 12 * (d1 + d2 + d3) := by
  rintro ⟨d0, d1, d2, d3, hsum, h012, h013, h023, h123⟩
  omega

structure Venn4 where
  x0 : Nat
  x1 : Nat
  x01 : Nat
  x2 : Nat
  x02 : Nat
  x12 : Nat
  x012 : Nat
  x3 : Nat
  x03 : Nat
  x13 : Nat
  x013 : Nat
  x23 : Nat
  x023 : Nat
  x123 : Nat
  x0123 : Nat

def Venn4.total (v : Venn4) : Nat :=
  v.x0 + v.x1 + v.x01 + v.x2 + v.x02 + v.x12 + v.x012 +
  v.x3 + v.x03 + v.x13 + v.x013 + v.x23 + v.x023 + v.x123 + v.x0123

def vennSub0 (v : Venn4) : Nat := v.x0
def vennSub1 (v : Venn4) : Nat := v.x1
def vennSub01 (v : Venn4) : Nat := v.x0 + v.x1 + v.x01
def vennSub2 (v : Venn4) : Nat := v.x2
def vennSub02 (v : Venn4) : Nat := v.x0 + v.x2 + v.x02
def vennSub12 (v : Venn4) : Nat := v.x1 + v.x2 + v.x12
def vennSub012 (v : Venn4) : Nat := v.x0 + v.x1 + v.x01 + v.x2 + v.x02 + v.x12 + v.x012
def vennSub3 (v : Venn4) : Nat := v.x3
def vennSub03 (v : Venn4) : Nat := v.x0 + v.x3 + v.x03
def vennSub13 (v : Venn4) : Nat := v.x1 + v.x3 + v.x13
def vennSub013 (v : Venn4) : Nat := v.x0 + v.x1 + v.x01 + v.x3 + v.x03 + v.x13 + v.x013
def vennSub23 (v : Venn4) : Nat := v.x2 + v.x3 + v.x23
def vennSub023 (v : Venn4) : Nat := v.x0 + v.x2 + v.x02 + v.x3 + v.x03 + v.x23 + v.x023
def vennSub123 (v : Venn4) : Nat := v.x1 + v.x2 + v.x12 + v.x3 + v.x13 + v.x23 + v.x123

def VennHallValid (v : Venn4) (L d0 d1 d2 d3 : Nat) : Prop :=
  vennSub0 v ≤ L * d0 ∧
  vennSub1 v ≤ L * d1 ∧
  vennSub01 v ≤ L * (d0 + d1) ∧
  vennSub2 v ≤ L * d2 ∧
  vennSub02 v ≤ L * (d0 + d2) ∧
  vennSub12 v ≤ L * (d1 + d2) ∧
  vennSub012 v ≤ L * (d0 + d1 + d2) ∧
  vennSub3 v ≤ L * d3 ∧
  vennSub03 v ≤ L * (d0 + d3) ∧
  vennSub13 v ≤ L * (d1 + d3) ∧
  vennSub013 v ≤ L * (d0 + d1 + d3) ∧
  vennSub23 v ≤ L * (d2 + d3) ∧
  vennSub023 v ≤ L * (d0 + d2 + d3) ∧
  vennSub123 v ≤ L * (d1 + d2 + d3)

/-- Explicit Farkas Dual Proof of Six Forced Positive Venn Regions:
1. `x0 + x1 + x2 + x3 >= (157 + 133 + 133 + 85) - 2 * 180 = 148`, with `x3 = 0, x0 <= 80, x1 <= 36, x2 <= 36`
   gives `x0 >= 76`, `x1 >= 32`, `x2 >= 32`.
2. `x0 + x3 + x03 >= (133 + 133) - 180 = 86`, with `x0 <= 80, x3 = 0` gives `x03 >= 6`.
3. `x13 >= (157 + 133 + 85) - 180 - 120 - 72 = 3` and `x23 >= (157 + 133 + 85) - 180 - 120 - 72 = 3`. -/
theorem w4_venn_four_witnesses_force_six_positive_regions (v : Venn4)
    (htot : v.total = 180)
    (h4 : VennHallValid v 45 2 1 1 0)
    (h9 : VennHallValid v 20 4 2 2 1)
    (h10 : VennHallValid v 18 5 2 2 1)
    (hn1 : ¬ VennHallValid v 12 7 3 3 2)
    (hn2 : ¬ VennHallValid v 12 7 3 4 1)
    (hn3 : ¬ VennHallValid v 12 7 4 3 1)
    (hn4 : ¬ VennHallValid v 12 8 3 3 1) :
    76 ≤ v.x0 ∧ 32 ≤ v.x1 ∧ 32 ≤ v.x2 ∧
    6 ≤ v.x03 ∧ 3 ≤ v.x13 ∧ 3 ≤ v.x23 := by
  rcases h4 with ⟨_, _, _, _, _, _, _, h4_3, h4_03, h4_13, h4_013, h4_23, h4_023, h4_123⟩
  rcases h9 with ⟨h9_0, _, h9_01, _, h9_02, _, h9_012, _, _, _, _, _, _, _⟩
  rcases h10 with ⟨_, h10_1, _, h10_2, _, h10_12, _, _, _, _, _, _, _, _⟩
  have hcut1 : 157 ≤ vennSub012 v := by
    cases Nat.lt_or_ge (vennSub012 v) 157 with
    | inl hlt =>
      exfalso; apply hn1
      exact ⟨Nat.le_trans h9_0 (by decide), Nat.le_trans h10_1 (by decide),
             Nat.le_trans h9_01 (by decide), Nat.le_trans h10_2 (by decide),
             Nat.le_trans h9_02 (by decide), Nat.le_trans h10_12 (by decide),
             Nat.le_of_lt_succ hlt,
             Nat.le_trans h4_3 (by decide), Nat.le_trans h4_03 (by decide),
             Nat.le_trans h4_13 (by decide), Nat.le_trans h4_013 (by decide),
             Nat.le_trans h4_23 (by decide), Nat.le_trans h4_023 (by decide),
             Nat.le_trans h4_123 (by decide)⟩
    | inr hge => exact hge
  have hcut2 : 133 ≤ vennSub013 v := by
    cases Nat.lt_or_ge (vennSub013 v) 133 with
    | inl hlt =>
      exfalso; apply hn2
      exact ⟨Nat.le_trans h9_0 (by decide), Nat.le_trans h10_1 (by decide),
             Nat.le_trans h9_01 (by decide), Nat.le_trans h10_2 (by decide),
             Nat.le_trans h9_02 (by decide), Nat.le_trans h10_12 (by decide),
             Nat.le_trans h9_012 (by decide),
             Nat.le_trans h4_3 (by decide), Nat.le_trans h4_03 (by decide),
             Nat.le_trans h4_13 (by decide), Nat.le_of_lt_succ hlt,
             Nat.le_trans h4_23 (by decide), Nat.le_trans h4_023 (by decide),
             Nat.le_trans h4_123 (by decide)⟩
    | inr hge => exact hge
  have hcut3 : 133 ≤ vennSub023 v := by
    cases Nat.lt_or_ge (vennSub023 v) 133 with
    | inl hlt =>
      exfalso; apply hn3
      exact ⟨Nat.le_trans h9_0 (by decide), Nat.le_trans h10_1 (by decide),
             Nat.le_trans h9_01 (by decide), Nat.le_trans h10_2 (by decide),
             Nat.le_trans h9_02 (by decide), Nat.le_trans h10_12 (by decide),
             Nat.le_trans h9_012 (by decide),
             Nat.le_trans h4_3 (by decide), Nat.le_trans h4_03 (by decide),
             Nat.le_trans h4_13 (by decide), Nat.le_trans h4_013 (by decide),
             Nat.le_trans h4_23 (by decide), Nat.le_of_lt_succ hlt,
             Nat.le_trans h4_123 (by decide)⟩
    | inr hge => exact hge
  have hcut4 : 85 ≤ vennSub123 v := by
    cases Nat.lt_or_ge (vennSub123 v) 85 with
    | inl hlt =>
      exfalso; apply hn4
      exact ⟨Nat.le_trans h9_0 (by decide), Nat.le_trans h10_1 (by decide),
             Nat.le_trans h9_01 (by decide), Nat.le_trans h10_2 (by decide),
             Nat.le_trans h9_02 (by decide), Nat.le_trans h10_12 (by decide),
             Nat.le_trans h9_012 (by decide),
             Nat.le_trans h4_3 (by decide), Nat.le_trans h4_03 (by decide),
             Nat.le_trans h4_13 (by decide), Nat.le_trans h4_013 (by decide),
             Nat.le_trans h4_23 (by decide), Nat.le_trans h4_023 (by decide),
             Nat.le_of_lt_succ hlt⟩
    | inr hge => exact hge
  clear hn1 hn2 hn3 hn4 h4_03 h4_13 h4_013 h4_23 h4_023 h4_123 h9_012
  have h_sum4_id :
      vennSub012 v + vennSub013 v + vennSub023 v + vennSub123 v ≤
      2 * v.total + v.x0 + v.x1 + v.x2 + v.x3 := by
    unfold Venn4.total vennSub012 vennSub013 vennSub023 vennSub123
    omega
  have h_sing148 : 148 ≤ v.x0 + v.x1 + v.x2 + v.x3 := by omega
  have h_03_id :
      vennSub013 v + vennSub023 v ≤ v.total + v.x0 + v.x3 + v.x03 := by
    unfold Venn4.total vennSub013 vennSub023
    omega
  have h_13_id :
      vennSub012 v + vennSub013 v + vennSub123 v ≤
      v.total + vennSub01 v + vennSub12 v + v.x3 + v.x13 := by
    unfold Venn4.total vennSub012 vennSub013 vennSub123 vennSub01 vennSub12
    omega
  have h_23_id :
      vennSub012 v + vennSub023 v + vennSub123 v ≤
      v.total + vennSub02 v + vennSub12 v + v.x3 + v.x23 := by
    unfold Venn4.total vennSub012 vennSub023 vennSub123 vennSub02 vennSub12
    omega
  unfold vennSub0 at h9_0
  unfold vennSub1 at h10_1
  unfold vennSub2 at h10_2
  unfold vennSub3 at h4_3
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### Part 4: Universal Transitive Four-Maximal-Chain Contradiction -/

structure FourChainCoveredPoset (V : Type) where
  lt : V → V → Prop
  lt_irrefl : ∀ x : V, ¬ lt x x
  lt_trans : ∀ {x y z : V}, lt x y → lt y z → lt x z
  memChain : Fin 4 → V → Prop
  chain_total : ∀ (r : Fin 4) {x y : V}, memChain r x → memChain r y → x = y ∨ lt x y ∨ lt y x
  edge_covered : ∀ {x y : V}, lt x y → ∃ r : Fin 4, memChain r x ∧ memChain r y

theorem between_signature_contradiction {V : Type} (P : FourChainCoveredPoset V)
    (ci : Fin 4) (zi pa pi pb : V)
    (hne : zi ≠ pi)
    (h_lt1 : P.lt pa pi) (h_lt2 : P.lt pi pb)
    (hzi_only : ∀ r : Fin 4, P.memChain r zi ↔ r = ci)
    (hpi_ci : P.memChain ci pi)
    (hpa_not : ¬ P.memChain ci pa)
    (hpb_not : ¬ P.memChain ci pb) :
    False := by
  have hzi_ci : P.memChain ci zi := (hzi_only ci).mpr rfl
  rcases P.chain_total ci hzi_ci hpi_ci with heq | hlt_zp | hlt_pz
  · exact hne heq
  · have h_z_pb : P.lt zi pb := P.lt_trans hlt_zp h_lt2
    rcases P.edge_covered h_z_pb with ⟨r, hrz, hrpb⟩
    have hr_eq : r = ci := (hzi_only r).mp hrz
    rw [hr_eq] at hrpb
    exact hpb_not hrpb
  · have h_pa_z : P.lt pa zi := P.lt_trans h_lt1 hlt_pz
    rcases P.edge_covered h_pa_z with ⟨r, hrpa, hrz⟩
    have hr_eq : r = ci := (hzi_only r).mp hrz
    rw [hr_eq] at hrpa
    exact hpa_not hrpa

theorem no_fourChainCoveredPoset_with_six_signatures {V : Type} (P : FourChainCoveredPoset V)
    (z0 z1 z2 p0 p1 p2 : V)
    (hz0 : ∀ r : Fin 4, P.memChain r z0 ↔ r.val = 0)
    (hz1 : ∀ r : Fin 4, P.memChain r z1 ↔ r.val = 1)
    (hz2 : ∀ r : Fin 4, P.memChain r z2 ↔ r.val = 2)
    (hp0 : ∀ r : Fin 4, P.memChain r p0 ↔ (r.val = 0 ∨ r.val = 3))
    (hp1 : ∀ r : Fin 4, P.memChain r p1 ↔ (r.val = 1 ∨ r.val = 3))
    (hp2 : ∀ r : Fin 4, P.memChain r p2 ↔ (r.val = 2 ∨ r.val = 3)) :
    False := by
  let c0 : Fin 4 := ⟨0, by decide⟩
  let c1 : Fin 4 := ⟨1, by decide⟩
  let c2 : Fin 4 := ⟨2, by decide⟩
  let c3 : Fin 4 := ⟨3, by decide⟩
  have hc0 : c0.val = 0 := rfl
  have hc1 : c1.val = 1 := rfl
  have hc2 : c2.val = 2 := rfl
  have hc3 : c3.val = 3 := rfl
  have hp0_3 : P.memChain c3 p0 := (hp0 c3).mpr (Or.inr rfl)
  have hp1_3 : P.memChain c3 p1 := (hp1 c3).mpr (Or.inr rfl)
  have hp2_3 : P.memChain c3 p2 := (hp2 c3).mpr (Or.inr rfl)
  have hne_01 : p0 ≠ p1 := by
    intro h; have h1 : P.memChain c0 p0 := (hp0 c0).mpr (Or.inl rfl)
    rw [h] at h1; have h2 := (hp1 c0).mp h1; omega
  have hne_02 : p0 ≠ p2 := by
    intro h; have h1 : P.memChain c0 p0 := (hp0 c0).mpr (Or.inl rfl)
    rw [h] at h1; have h2 := (hp2 c0).mp h1; omega
  have hne_12 : p1 ≠ p2 := by
    intro h; have h1 : P.memChain c1 p1 := (hp1 c1).mpr (Or.inl rfl)
    rw [h] at h1; have h2 := (hp2 c1).mp h1; omega
  have hz0_ne_p0 : z0 ≠ p0 := by
    intro h; have h1 : P.memChain c3 z0 := by rw [h]; exact hp0_3
    have h2 := (hz0 c3).mp h1; omega
  have hz1_ne_p1 : z1 ≠ p1 := by
    intro h; have h1 : P.memChain c3 z1 := by rw [h]; exact hp1_3
    have h2 := (hz1 c3).mp h1; omega
  have hz2_ne_p2 : z2 ≠ p2 := by
    intro h; have h1 : P.memChain c3 z2 := by rw [h]; exact hp2_3
    have h2 := (hz2 c3).mp h1; omega
  have hz0' : ∀ r : Fin 4, P.memChain r z0 ↔ r = c0 := fun r =>
    ⟨fun hm => Fin.ext ((hz0 r).mp hm), fun heq => (hz0 r).mpr (congrArg Fin.val heq)⟩
  have hz1' : ∀ r : Fin 4, P.memChain r z1 ↔ r = c1 := fun r =>
    ⟨fun hm => Fin.ext ((hz1 r).mp hm), fun heq => (hz1 r).mpr (congrArg Fin.val heq)⟩
  have hz2' : ∀ r : Fin 4, P.memChain r z2 ↔ r = c2 := fun r =>
    ⟨fun hm => Fin.ext ((hz2 r).mp hm), fun heq => (hz2 r).mpr (congrArg Fin.val heq)⟩
  have hp0_c0 : P.memChain c0 p0 := (hp0 c0).mpr (Or.inl rfl)
  have hp1_c1 : P.memChain c1 p1 := (hp1 c1).mpr (Or.inl rfl)
  have hp2_c2 : P.memChain c2 p2 := (hp2 c2).mpr (Or.inl rfl)
  have hp0_nc1 : ¬ P.memChain c1 p0 := fun hm => by have h := (hp0 c1).mp hm; omega
  have hp0_nc2 : ¬ P.memChain c2 p0 := fun hm => by have h := (hp0 c2).mp hm; omega
  have hp1_nc0 : ¬ P.memChain c0 p1 := fun hm => by have h := (hp1 c0).mp hm; omega
  have hp1_nc2 : ¬ P.memChain c2 p1 := fun hm => by have h := (hp1 c2).mp hm; omega
  have hp2_nc0 : ¬ P.memChain c0 p2 := fun hm => by have h := (hp2 c0).mp hm; omega
  have hp2_nc1 : ¬ P.memChain c1 p2 := fun hm => by have h := (hp2 c1).mp hm; omega
  rcases P.chain_total c3 hp0_3 hp1_3 with heq01 | h01 | h10
  · exact hne_01 heq01
  · rcases P.chain_total c3 hp1_3 hp2_3 with heq12 | h12 | h21
    · exact hne_12 heq12
    · exact between_signature_contradiction P c1 z1 p0 p1 p2 hz1_ne_p1 h01 h12 hz1' hp1_c1 hp0_nc1 hp2_nc1
    · rcases P.chain_total c3 hp0_3 hp2_3 with heq02 | h02 | h20
      · exact hne_02 heq02
      · exact between_signature_contradiction P c2 z2 p0 p2 p1 hz2_ne_p2 h02 h21 hz2' hp2_c2 hp0_nc2 hp1_nc2
      · exact between_signature_contradiction P c0 z0 p2 p0 p1 hz0_ne_p0 h20 h01 hz0' hp0_c0 hp2_nc0 hp1_nc0
  · rcases P.chain_total c3 hp0_3 hp2_3 with heq02 | h02 | h20
    · exact hne_02 heq02
    · exact between_signature_contradiction P c0 z0 p1 p0 p2 hz0_ne_p0 h10 h02 hz0' hp0_c0 hp1_nc0 hp2_nc0
    · rcases P.chain_total c3 hp1_3 hp2_3 with heq12 | h12 | h21
      · exact hne_12 heq12
      · exact between_signature_contradiction P c2 z2 p1 p2 p0 hz2_ne_p2 h12 h20 hz2' hp2_c2 hp1_nc2 hp0_nc2
      · exact between_signature_contradiction P c1 z1 p2 p1 p0 hz1_ne_p1 h21 h10 hz1' hp1_c1 hp2_nc1 hp0_nc1

theorem w4_exception_impossible_to_avoid_four_roundings {V : Type}
    (P : FourChainCoveredPoset V) (v : Venn4)
    (htot : v.total = 180)
    (h4 : VennHallValid v 45 2 1 1 0)
    (h9 : VennHallValid v 20 4 2 2 1)
    (h10 : VennHallValid v 18 5 2 2 1)
    (h_real_0 : 0 < v.x0 → ∃ z0 : V, ∀ r : Fin 4, P.memChain r z0 ↔ r.val = 0)
    (h_real_1 : 0 < v.x1 → ∃ z1 : V, ∀ r : Fin 4, P.memChain r z1 ↔ r.val = 1)
    (h_real_2 : 0 < v.x2 → ∃ z2 : V, ∀ r : Fin 4, P.memChain r z2 ↔ r.val = 2)
    (h_real_03 : 0 < v.x03 → ∃ p0 : V, ∀ r : Fin 4, P.memChain r p0 ↔ (r.val = 0 ∨ r.val = 3))
    (h_real_13 : 0 < v.x13 → ∃ p1 : V, ∀ r : Fin 4, P.memChain r p1 ↔ (r.val = 1 ∨ r.val = 3))
    (h_real_23 : 0 < v.x23 → ∃ p2 : V, ∀ r : Fin 4, P.memChain r p2 ↔ (r.val = 2 ∨ r.val = 3))
    (hn1 : ¬ VennHallValid v 12 7 3 3 2)
    (hn2 : ¬ VennHallValid v 12 7 3 4 1)
    (hn3 : ¬ VennHallValid v 12 7 4 3 1)
    (hn4 : ¬ VennHallValid v 12 8 3 3 1) :
    False := by
  have hpos := w4_venn_four_witnesses_force_six_positive_regions v htot h4 h9 h10 hn1 hn2 hn3 hn4
  rcases h_real_0 (by omega) with ⟨z0, hz0⟩
  rcases h_real_1 (by omega) with ⟨z1, hz1⟩
  rcases h_real_2 (by omega) with ⟨z2, hz2⟩
  rcases h_real_03 (by omega) with ⟨p0, hp0⟩
  rcases h_real_13 (by omega) with ⟨p1, hp1⟩
  rcases h_real_23 (by omega) with ⟨p2, hp2⟩
  exact no_fourChainCoveredPoset_with_six_signatures P z0 z1 z2 p0 p1 p2 hz0 hz1 hz2 hp0 hp1 hp2

end Konu4BfvMaximalChainObstruction180
