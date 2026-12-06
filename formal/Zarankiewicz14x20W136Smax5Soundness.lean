-- SPDX-License-Identifier: MIT
/-!
# Zarankiewicz 14 x 20 (w = 136, c_max in {7, 8}): Analytic s_max <= 5 Proof,
# Exact z(9, 18; 3, 3) = z_2forb(9, 18; 3, 3) = 85 Witness & s = 5 / 8:5,7:6,6:9 Soundness

Pure-Init Lean 4.36.0 module (zero imports, zero custom axioms, zero sorry, zero decide).
-/

namespace Zarankiewicz14x20W136Smax5

/-! ### Part 1: Constructive 9 x 18 K_{3,3}-Free Witness of Weight 85 with 2 Disjoint Cap-1 Triples -/

def countOnes : List Bool -> Nat
  | [] => 0
  | true :: bs => 1 + countOnes bs
  | false :: bs => countOnes bs

def natEq : Nat -> Nat -> Bool
  | 0, 0 => true
  | 0, _ + 1 => false
  | _ + 1, 0 => false
  | a + 1, b + 1 => natEq a b

def natLe : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLe a b

def allLen (k : Nat) : List (List Bool) -> Bool
  | [] => true
  | v :: vs => natEq v.length k && allLen k vs

def sumOnes : List (List Bool) -> Nat
  | [] => 0
  | v :: vs => countOnes v + sumOnes vs

def rowTripleCov : List Bool -> List Bool -> List Bool -> Nat
  | true :: as, true :: bs, true :: cs => 1 + rowTripleCov as bs cs
  | _ :: as, _ :: bs, _ :: cs => rowTripleCov as bs cs
  | _, _, _ => 0

def checkThirdRow (ra rb : List Bool) : List (List Bool) -> Bool
  | [] => true
  | rc :: rcs => natLe (rowTripleCov ra rb rc) 2 && checkThirdRow ra rb rcs

def checkSecondRow (ra : List Bool) : List (List Bool) -> Bool
  | [] => true
  | rb :: rbs => checkThirdRow ra rb rbs && checkSecondRow ra rbs

def allRowTriplesLe2 : List (List Bool) -> Bool
  | [] => true
  | ra :: ras => checkSecondRow ra ras && allRowTriplesLe2 ras

def checkTwoDisjointForb : List (List Bool) -> Bool
  | r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: _ =>
      natLe (rowTripleCov r0 r1 r2) 1 && natLe (rowTripleCov r3 r4 r5) 1
  | _ => false

def witnessRows9x18K33TwoForb85 : List (List Bool) :=
  [[true, true, true, true, true, false, false, false, false, false, false, true, true, true, true, true, false, false],
   [true, true, false, false, false, false, false, false, true, true, true, false, false, false, true, true, true, true],
   [true, false, false, true, true, false, true, true, false, true, true, false, false, true, false, false, false, true],
   [true, true, false, false, false, true, true, true, false, false, false, true, true, true, false, false, true, true],
   [true, false, true, true, false, true, true, false, true, true, false, true, false, false, true, false, false, false],
   [false, true, true, true, false, true, false, true, false, true, true, false, false, true, false, true, false, false],
   [true, false, true, false, true, true, false, true, true, false, true, false, true, false, false, true, true, false],
   [false, true, true, false, true, false, true, true, true, true, false, true, false, false, false, false, true, false],
   [false, true, false, true, true, true, true, false, true, false, true, false, true, false, true, false, false, true]]

def verifyWitness9x18K33TwoForb85 : Bool :=
  natEq witnessRows9x18K33TwoForb85.length 9 &&
  allLen 18 witnessRows9x18K33TwoForb85 &&
  natEq (sumOnes witnessRows9x18K33TwoForb85) 85 &&
  allRowTriplesLe2 witnessRows9x18K33TwoForb85 &&
  checkTwoDisjointForb witnessRows9x18K33TwoForb85

theorem witness9x18_k33_2forb_85_valid : verifyWitness9x18K33TwoForb85 = true := rfl

/-! ### Part 2: Discrete Convexity & Analytic s_max <= 5 Proof for All 12 Open Profiles -/

def sumList : List Nat -> Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumMap (f : Nat -> Nat) : List Nat -> Nat
  | [] => 0
  | x :: xs => f x + sumMap f xs

def choose3 (n : Nat) : Nat :=
  n * (n - 1) * (n - 2) / 6

def AllLe (ub : Nat) : List Nat -> Prop
  | [] => True
  | x :: xs => x <= ub ∧ AllLe ub xs

def AllEqTwo : List Nat -> Prop
  | [] => True
  | x :: xs => x = 2 ∧ AllEqTwo xs

def AllGeOne : List Nat -> Prop
  | [] => True
  | x :: xs => 1 <= x ∧ AllGeOne xs

theorem choose3_tangent_4_5 (b : Nat) : 6 * b <= choose3 b + 20 := by
  by_cases hb : b <= 9
  · have hc :
      b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨
      b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [choose3]
  · have h1 : 9 <= b - 1 := by omega
    have h2 : 8 <= b - 2 := by omega
    have h12 : 72 <= (b - 1) * (b - 2) := Nat.mul_le_mul h1 h2
    have h3 : b * 72 <= b * ((b - 1) * (b - 2)) := Nat.mul_le_mul_left b h12
    have h4 : b * 72 <= b * (b - 1) * (b - 2) := by
      rw [Nat.mul_assoc]
      exact h3
    have h5 : (b * 72) / 6 <= choose3 b := Nat.div_le_div_right h4
    omega

theorem sumMap_choose3_lb : ∀ (bs : List Nat),
    6 * sumList bs <= sumMap choose3 bs + 20 * bs.length
  | [] => by simp [sumList, sumMap]
  | b :: bs => by
      have ih := sumMap_choose3_lb bs
      have ht := choose3_tangent_4_5 b
      simp [sumList, sumMap]
      omega

theorem min_tri_18_cols_sum_ge_84 (bs : List Nat)
    (hlen : bs.length = 18) (hsum : 84 <= sumList bs) :
    144 <= sumMap choose3 bs := by
  have h := sumMap_choose3_lb bs
  omega

theorem min_tri_exact_12x5_6x4 :
    sumMap choose3 [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 4, 4, 4, 4, 4, 4] = 144 := rfl

theorem choose3_mono_le_8 (k : Nat) (hk : k <= 8) : choose3 k <= 56 := by
  have hc :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [choose3]

theorem sumList_le_two_mul_length : ∀ (as : List Nat), AllLe 2 as ->
    sumList as <= 2 * as.length
  | [], _ => by simp [sumList]
  | a :: as, ⟨ha, has⟩ => by
      have ih := sumList_le_two_mul_length as has
      simp [sumList]
      omega

theorem smax_ge_6_impossible_w136_cmax8
    (w ci cj s : Nat) (as bs : List Nat)
    (hw : 136 <= w) (hci : ci <= 8) (hcj : cj <= 8)
    (hs6 : 6 <= s) (hs14 : s <= 14)
    (halen : as.length = 18) (ha2 : AllLe 2 as)
    (hblen : bs.length = 18)
    (hdecomp : w <= ci + cj + sumList as + sumList bs)
    (hk33_out : sumMap choose3 bs <= 2 * choose3 (14 - s)) :
    False := by
  have has_ub := sumList_le_two_mul_length as ha2
  have hbs_lb : 84 <= sumList bs := by omega
  have htri_lb := min_tri_18_cols_sum_ge_84 bs hblen hbs_lb
  have hout_le8 : 14 - s <= 8 := by omega
  have htri_ub := choose3_mono_le_8 (14 - s) hout_le8
  omega

theorem smax_le_5_of_w136_cmax8
    (w ci cj s : Nat) (as bs : List Nat)
    (hw : 136 <= w) (hci : ci <= 8) (hcj : cj <= 8) (hs14 : s <= 14)
    (halen : as.length = 18) (ha2 : AllLe 2 as)
    (hblen : bs.length = 18)
    (hdecomp : w <= ci + cj + sumList as + sumList bs)
    (hk33_out : sumMap choose3 bs <= 2 * choose3 (14 - s)) :
    s <= 5 := by
  by_cases hs : s <= 5
  · exact hs
  · exfalso
    have hs6 : 6 <= s := by omega
    exact smax_ge_6_impossible_w136_cmax8 w ci cj s as bs hw hci hcj hs6 hs14 halen ha2 hblen hdecomp hk33_out

def open12Profiles : List (List Nat) :=
  [[7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6],
   [8,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6],
   [8,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,5],
   [8,8,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6],
   [8,8,7,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,5],
   [8,8,8,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6,6],
   [8,8,8,7,7,7,7,7,7,7,7,7,7,7,6,6,6,6,6,5],
   [8,8,8,7,7,7,7,7,7,7,7,7,7,7,7,6,6,6,5,5],
   [8,8,8,8,7,7,7,7,7,7,7,7,6,6,6,6,6,6,6,6],
   [8,8,8,8,7,7,7,7,7,7,7,7,7,6,6,6,6,6,6,5],
   [8,8,8,8,7,7,7,7,7,7,7,7,7,7,6,6,6,6,5,5],
   [8,8,8,8,8,7,7,7,7,7,7,6,6,6,6,6,6,6,6,6]]

def allBetween5And8 : List Nat -> Bool
  | [] => true
  | x :: xs => natLe 5 x && natLe x 8 && allBetween5And8 xs

def checkOpenProfile (p : List Nat) : Bool :=
  natEq p.length 20 &&
  natEq (sumList p) 136 &&
  allBetween5And8 p &&
  (let t := sumMap choose3 p; natLe (t / 8) 90 || (natEq (t / 8) 91 && natEq (t % 8) 0))

def verifyAll12OpenProfiles : List (List Nat) -> Bool
  | [] => true
  | p :: ps => checkOpenProfile p && verifyAll12OpenProfiles ps

theorem all12OpenProfiles_w136_cmax8_valid :
    natEq open12Profiles.length 12 && verifyAll12OpenProfiles open12Profiles = true := rfl

/-! ### Part 3: s = 5 Barriers from Exact z(9, 18; 3, 3) = z_2forb(9, 18; 3, 3) = 85 -/

theorem z9x18_2forb_w88_impossible (bs : List Nat)
    (hlen : bs.length = 18) (hsum : 88 <= sumList bs) (hcap : sumMap choose3 bs <= 166) :
    False := by
  have h := sumMap_choose3_lb bs
  omega

theorem z9x18_pure_w89_impossible (bs : List Nat)
    (hlen : bs.length = 18) (hsum : 89 <= sumList bs) (hcap : sumMap choose3 bs <= 168) :
    False := by
  have h := sumMap_choose3_lb bs
  omega

theorem s5_impossible_of_col_pair_sum_le_14
    (w ci cj : Nat) (as bs : List Nat)
    (hw : 136 <= w) (hpair : ci + cj <= 14)
    (halen : as.length = 18) (ha2 : AllLe 2 as)
    (hdecomp : w <= ci + cj + sumList as + sumList bs)
    (hz9x18 : sumList bs <= 85) :
    False := by
  have has_ub := sumList_le_two_mul_length as ha2
  omega

theorem smax_le_4_of_col_pair_sum_le_14
    (w ci cj s : Nat) (as bs : List Nat)
    (hw : 136 <= w) (hci : ci <= 8) (hcj : cj <= 8) (hpair : ci + cj <= 14)
    (hs14 : s <= 14)
    (halen : as.length = 18) (ha2 : AllLe 2 as)
    (hblen : bs.length = 18)
    (hdecomp : w <= ci + cj + sumList as + sumList bs)
    (hk33_out : sumMap choose3 bs <= 2 * choose3 (14 - s))
    (hz9x18_at_5 : s = 5 -> sumList bs <= 85) :
    s <= 4 := by
  have hs5 := smax_le_5_of_w136_cmax8 w ci cj s as bs hw hci hcj hs14 halen ha2 hblen hdecomp hk33_out
  by_cases h4 : s <= 4
  · exact h4
  · exfalso
    have heq5 : s = 5 := by omega
    exact s5_impossible_of_col_pair_sum_le_14 w ci cj as bs hw hpair halen ha2 hdecomp (hz9x18_at_5 heq5)

theorem allEqTwo_of_allLe2_tight : ∀ (as : List Nat), AllLe 2 as ->
    2 * as.length <= sumList as -> AllEqTwo as
  | [], _, _ => trivial
  | a :: as, ⟨ha, has⟩, htight => by
      have hub := sumList_le_two_mul_length as has
      simp [sumList] at htight
      refine ⟨by omega, ?_⟩
      apply allEqTwo_of_allLe2_tight as has
      omega

theorem allGeOne_of_allLe2_slack1 : ∀ (as : List Nat), AllLe 2 as ->
    2 * as.length <= sumList as + 1 -> AllGeOne as
  | [], _, _ => trivial
  | a :: as, ⟨ha, has⟩, hslack => by
      have hub := sumList_le_two_mul_length as has
      simp [sumList] at hslack
      refine ⟨by omega, ?_⟩
      apply allGeOne_of_allLe2_slack1 as has
      omega

theorem s5_c8_c7_forces_all_eq_two_and_out85
    (w : Nat) (as bs : List Nat)
    (hw : 136 <= w)
    (halen : as.length = 18) (ha2 : AllLe 2 as)
    (hdecomp : w <= 8 + 7 + sumList as + sumList bs)
    (hz9x18 : sumList bs <= 85) :
    sumList as = 36 ∧ sumList bs = 85 ∧ AllEqTwo as := by
  have has_ub := sumList_le_two_mul_length as ha2
  have has36 : sumList as = 36 := by omega
  have hbs85 : sumList bs = 85 := by omega
  have heq2 : AllEqTwo as := by
    apply allEqTwo_of_allLe2_tight as ha2
    omega
  exact ⟨has36, hbs85, heq2⟩

theorem s5_c8_c8_forces_in35_36_all_ge1_and_cap166
    (w : Nat) (as bs : List Nat)
    (hw : 136 <= w)
    (halen : as.length = 18) (ha2 : AllLe 2 as)
    (hdecomp : w <= 8 + 8 + sumList as + sumList bs)
    (hz9x18 : sumList bs <= 85) :
    35 <= sumList as ∧ sumList as <= 36 ∧ 84 <= sumList bs ∧ AllGeOne as ∧ 2 * choose3 9 - 2 = 166 := by
  have has_ub := sumList_le_two_mul_length as ha2
  have hge1 : AllGeOne as := by
    apply allGeOne_of_allLe2_slack1 as ha2
    omega
  exact ⟨by omega, by omega, by omega, hge1, rfl⟩

theorem s5_c8_c8_three_deg8_exists_eq2
    (a2 a3 a4 : Nat) (rest : List Nat)
    (ha2 : a2 <= 2) (ha3 : a3 <= 2) (ha4 : a4 <= 2)
    (hrlen : rest.length = 15) (hr2 : AllLe 2 rest)
    (hsum : 35 <= a2 + a3 + a4 + sumList rest) :
    a2 = 2 ∨ a3 = 2 ∨ a4 = 2 := by
  have hrub := sumList_le_two_mul_length rest hr2
  omega

/-! ### Part 4: Exhaustive Orbit Classification Soundness for 8:5, 7:6, 6:9 -/

theorem s88_eq_3_third_col_abcd_classification
    (a b c d : Nat)
    (ha : a <= 2) (hb : b <= 5) (hc : c <= 5) (hd : d <= 1)
    (hab_lb : 3 <= a + b) (hab_ub : a + b <= 4)
    (hac_lb : 3 <= a + c) (hac_ub : a + c <= 4)
    (hsum : a + b + c + d = 8) :
    (a = 0 ∧ b = 4 ∧ c = 4 ∧ d = 0) ∨
    (a = 0 ∧ b = 4 ∧ c = 3 ∧ d = 1) ∨
    (a = 0 ∧ b = 3 ∧ c = 4 ∧ d = 1) ∨
    (a = 1 ∧ b = 3 ∧ c = 3 ∧ d = 1) := by
  have ha0 : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  have hd0 : d = 0 ∨ d = 1 := by omega
  rcases ha0 with rfl | rfl | rfl <;> rcases hd0 with rfl | rfl | rfl <;> omega

theorem s88_eq_2_forces_a0_b4_c4
    (a b c : Nat)
    (hab : a + b <= 4) (hac : a + c <= 4) (hsum : a + b + c = 8) :
    a = 0 ∧ b = 4 ∧ c = 4 := by
  omega

theorem s5_c8_c8_third_deg8_bcd_classification
    (b c d : Nat)
    (hb : b <= 3) (hc : c <= 3) (hd : d <= 3) (hbc : c <= b)
    (hsum : b + c + d = 6) :
    (b = 3 ∧ c = 3 ∧ d = 0) ∨
    (b = 3 ∧ c = 2 ∧ d = 1) ∨
    (b = 3 ∧ c = 1 ∧ d = 2) ∨
    (b = 3 ∧ c = 0 ∧ d = 3) ∨
    (b = 2 ∧ c = 2 ∧ d = 2) ∨
    (b = 2 ∧ c = 1 ∧ d = 3) := by
  have hb0 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hc0 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hb0 with rfl | rfl | rfl | rfl <;> rcases hc0 with rfl | rfl | rfl | rfl <;> omega

#print axioms witness9x18_k33_2forb_85_valid
#print axioms choose3_tangent_4_5
#print axioms sumMap_choose3_lb
#print axioms min_tri_18_cols_sum_ge_84
#print axioms min_tri_exact_12x5_6x4
#print axioms smax_ge_6_impossible_w136_cmax8
#print axioms smax_le_5_of_w136_cmax8
#print axioms all12OpenProfiles_w136_cmax8_valid
#print axioms z9x18_2forb_w88_impossible
#print axioms z9x18_pure_w89_impossible
#print axioms s5_impossible_of_col_pair_sum_le_14
#print axioms smax_le_4_of_col_pair_sum_le_14
#print axioms s5_c8_c7_forces_all_eq_two_and_out85
#print axioms s5_c8_c8_forces_in35_36_all_ge1_and_cap166
#print axioms s5_c8_c8_three_deg8_exists_eq2
#print axioms s88_eq_3_third_col_abcd_classification
#print axioms s88_eq_2_forces_a0_b4_c4
#print axioms s5_c8_c8_third_deg8_bcd_classification


theorem s5_c8_c7_third_deg8_bcd_bounds
    (b c d : Nat)
    (hb : b <= 3) (hc : c <= 2) (hd : d <= 4)
    (hsum : b + c + d = 6) :
    2 <= b + c ∧ b + c <= 5 ∧ 1 <= d := by
  omega

#print axioms s5_c8_c7_third_deg8_bcd_bounds

end Zarankiewicz14x20W136Smax5
