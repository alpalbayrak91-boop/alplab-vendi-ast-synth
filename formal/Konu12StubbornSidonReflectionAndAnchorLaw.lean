-- SPDX-License-Identifier: MIT
/-
# Konu12StubbornSidonReflectionAndAnchorLaw.lean

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: SAAT-alpeinstein2-202612060620 | Topic: KONU-12-NE-YAPABILIRIZ

## Scope Disclosure (What Is Proved vs. What Is Not Proved)

1. UNIVERSALLY PROVED (Pure-Init Lean 4, zero `decide`, holds for all `Nat`):
   - `sidon_midpoint_forbidden`: No Sidon predicate `P : Nat -> Prop` with `P 0`, `P D`,
     and `0 < D` can satisfy `P m` with `2 * m = D`.
   - `sidon_no_reflection_pair`: No Sidon predicate `P : Nat -> Prop` with `P 0` and `P D`
     can simultaneously contain `x` and `D - x` for any `0 < x < D` (hence every normalized
     Sidon set of cardinality `k >= 3` has `A != D - A`).
   - `cross_sum_strictly_above_half`: For `2 * r < D` and any `l : Nat`, `D / 2 < l + (D - r)`,
     so cross-sums between `L` and `D - R` never enter `[0, D / 2]`.
   - `large_modulus_diff_decomposition`: Any pair-sum equation `s1 + (2 * D - t) = s2` with
     `s2 <= 2 * D` and `t <= D / 2` forces `s1 <= D / 2`, `2 * D - s2 <= D / 2`, and
     `s1 + (2 * D - s2) = t`.
   - `large_modulus_exact_difference`: Whenever `s1 < s2`, `s2 <= 2 * D`, `D < m`, and
     `s2 % m = s1 % m`, we have `s2 - s1 = m` (exact single-multiple law on `[D + 1, 2 * D]`).
   - `sidon_sumset_never_covers_zero_to_five`: No Sidon subset `L : Nat -> Prop` (finite or
     infinite) can cover all six integers `{0, 1, 2, 3, 4, 5}` in its 2-fold sumset `L + L`.
   - `stubborn_opposite_anchor_in_two_to_five`: Whenever `L` is Sidon with `not (R 1)` and
     `(L + L) + (R + R)` covers `{0, 1, 2, 3, 4, 5}`, there exists `r` with `R r` and
     `2 <= r <= 5`.

2. FINITE WITNESS CHECKS (proved via `decide` on executable `Bool` checkers):
   - `witness_k5_d22_stubborn`: `A = [0, 1, 14, 19, 22]` achieves `m*(A) = 45`.
   - `witness_k6_d35_stubborn`: `A = [0, 1, 3, 21, 30, 35]` achieves `m*(A) = 71`.
   - `witness_k7_d59_stubborn`: `A = [0, 1, 8, 23, 50, 56, 59]` achieves `m*(A) = 119`.

3. NOT PROVED IN THIS LEAN FILE:
   - Exhaustive non-existence of witnesses for `D in 36..71` (`k = 6`), `D in 60..119` (`k = 7`),
     and the `k = 8` witness `A = [0, 1, 8, 35, 74, 86, 92, 95]` (`D = 95`, `m*(A) = 191`) plus
     holes `D in {92, 94}` are verified externally in `tools/konu12_stubborn_sidon_dmax_k8_verifier.py`.
-/

namespace Konu12StubbornSidon

/-- Standard unordered Sidon predicate on `Nat`: equal 2-sums among ordered pairs force equal pairs. -/
def IsSidonPred (P : Nat -> Prop) : Prop :=
  forall a b c d : Nat,
    P a -> P b -> P c -> P d -> a <= b -> c <= d -> a + b = c + d -> a = c /\ b = d

/-- Theorem 1 (Universal, zero `decide`): No Sidon set containing `0` and `D > 0` contains `D / 2`. -/
theorem sidon_midpoint_forbidden
    (P : Nat -> Prop) (D m : Nat)
    (hSidon : IsSidonPred P) (h0 : P 0) (hD : P D) (hPos : 0 < D)
    (hm : P m) (hMid : 2 * m = D) : False := by
  have hEq : 0 + D = m + m := by omega
  have h0D : 0 <= D := by omega
  have hmm : m <= m := Nat.le_refl m
  have hPair := hSidon 0 D m m h0 hD hm hm h0D hmm hEq
  omega

/-- Theorem 2 (Universal, zero `decide`): No Sidon set containing `0` and `D` contains a reflection pair `x, D - x` (`0 < x < D`). -/
theorem sidon_no_reflection_pair
    (P : Nat -> Prop) (D x : Nat)
    (hSidon : IsSidonPred P) (h0 : P 0) (hD : P D)
    (hxPos : 0 < x) (hxLt : x < D) (hx : P x) (hRefl : P (D - x)) : False := by
  by_cases hOrder : x <= D - x
  · have hEq : 0 + D = x + (D - x) := by omega
    have h0D : 0 <= D := by omega
    have hPair := hSidon 0 D x (D - x) h0 hD hx hRefl h0D hOrder hEq
    omega
  · have hOrd2 : D - x <= x := by omega
    have hEq : 0 + D = (D - x) + x := by omega
    have h0D : 0 <= D := by omega
    have hPair := hSidon 0 D (D - x) x h0 hD hRefl hx h0D hOrd2 hEq
    omega

/-- Theorem 3 (Universal, zero `decide`): Any cross-sum `l + (D - r)` with `2*r < D` lies strictly above `D / 2`. -/
theorem cross_sum_strictly_above_half
    (D l r : Nat) (hr : 2 * r < D) : D / 2 < l + (D - r) := by
  omega

/-- Theorem 4 (Universal, zero `decide`): Large-modulus pair-sum difference `s2 - s1 = 2*D - t` (`t <= D/2`) decomposes into `[0, D/2]`. -/
theorem large_modulus_diff_decomposition
    (D s1 s2 t : Nat)
    (hs2 : s2 <= 2 * D) (ht : t <= D / 2) (hDiff : s1 + (2 * D - t) = s2) :
    s1 <= D / 2 /\ 2 * D - s2 <= D / 2 /\ s1 + (2 * D - s2) = t := by
  omega

/-- Theorem 5 (Universal, zero `decide`): For `m > D` and `s1 < s2 <= 2*D`, `s2 % m = s1 % m` forces `s2 - s1 = m`. -/
theorem large_modulus_exact_difference
    (D m s1 s2 : Nat)
    (hm : D < m) (hlt : s1 < s2) (hs2 : s2 <= 2 * D) (hmod : s2 % m = s1 % m) :
    s2 - s1 = m := by
  by_cases h1 : s1 < m
  · have hm1 : s1 % m = s1 := Nat.mod_eq_of_lt h1
    by_cases h2 : s2 < m
    · have hm2 : s2 % m = s2 := Nat.mod_eq_of_lt h2
      omega
    · have hsub_lt : s2 - m < m := by omega
      have hm2_aux : (s2 - m + m) % m = s2 - m := by
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
      have k2 : s2 - m + m = s2 := by omega
      rw [k2] at hm2_aux
      omega
  · have hsub1_lt : s1 - m < m := by omega
    have hsub2_lt : s2 - m < m := by omega
    have hm1_aux : (s1 - m + m) % m = s1 - m := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub1_lt]
    have hm2_aux : (s2 - m + m) % m = s2 - m := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub2_lt]
    have k1 : s1 - m + m = s1 := by omega
    have k2 : s2 - m + m = s2 := by omega
    rw [k1] at hm1_aux
    rw [k2] at hm2_aux
    omega

/-- Membership in the 2-fold sumset `P + P`. -/
def InSumset2 (P : Nat -> Prop) (n : Nat) : Prop :=
  exists x y : Nat, P x /\ P y /\ x + y = n

/-- Theorem 6 (Universal, zero `decide`): No Sidon subset `L : Nat -> Prop` covers `{0, 1, 2, 3, 4, 5}` in `L + L`. -/
theorem sidon_sumset_never_covers_zero_to_five
    (L : Nat -> Prop)
    (hSidon : IsSidonPred L)
    (hCov : forall t : Nat, t <= 5 -> InSumset2 L t) : False := by
  rcases hCov 0 (by omega) with ⟨x0, y0, hx0, _hy0, hsum0⟩
  have h0 : L 0 := by
    have : x0 = 0 := by omega
    subst this; exact hx0
  rcases hCov 1 (by omega) with ⟨x1, y1, hx1, hy1, hsum1⟩
  have h1 : L 1 := by
    by_cases hcase : x1 = 1
    · subst hcase; exact hx1
    · have : y1 = 1 := by omega
      subst this; exact hy1
  have hnot2 : ¬ L 2 := by
    intro h2
    have hPair := hSidon 0 2 1 1 h0 h2 h1 h1 (by omega) (by omega) (by omega)
    omega
  rcases hCov 3 (by omega) with ⟨x3, y3, hx3, hy3, hsum3⟩
  have h3 : L 3 := by
    by_cases hc0 : x3 = 0
    · have : y3 = 3 := by omega
      subst this; exact hy3
    · by_cases hc1 : x3 = 1
      · have : y3 = 2 := by omega
        subst this; exact False.elim (hnot2 hy3)
      · by_cases hc2 : x3 = 2
        · subst hc2; exact False.elim (hnot2 hx3)
        · have : x3 = 3 := by omega
          subst this; exact hx3
  have hnot4 : ¬ L 4 := by
    intro h4
    have hPair := hSidon 0 4 1 3 h0 h4 h1 h3 (by omega) (by omega) (by omega)
    omega
  have hnot5 : ¬ L 5 := by
    intro h5
    have hPair := hSidon 1 5 3 3 h1 h5 h3 h3 (by omega) (by omega) (by omega)
    omega
  rcases hCov 5 (by omega) with ⟨x5, y5, hx5, hy5, hsum5⟩
  by_cases k0 : x5 = 0
  · have : y5 = 5 := by omega
    subst this; exact hnot5 hy5
  · by_cases k1 : x5 = 1
    · have : y5 = 4 := by omega
      subst this; exact hnot4 hy5
    · by_cases k2 : x5 = 2
      · subst k2; exact hnot2 hx5
      · by_cases k3 : x5 = 3
        · have : y5 = 2 := by omega
          subst this; exact hnot2 hy5
        · by_cases k4 : x5 = 4
          · subst k4; exact hnot4 hx5
          · have : x5 = 5 := by omega
            subst this; exact hnot5 hx5

/-- Membership in `(L + L) + (R + R)`. -/
def InDoubleSumset (L R : Nat -> Prop) (n : Nat) : Prop :=
  exists u1 u2 v1 v2 : Nat, L u1 /\ L u2 /\ R v1 /\ R v2 /\ u1 + u2 + (v1 + v2) = n

/-- Theorem 7 (Universal, zero `decide`): The `{2, 3, 4, 5}`-Endpoint Anchor Law. -/
theorem stubborn_opposite_anchor_in_two_to_five
    (L R : Nat -> Prop)
    (hSidonL : IsSidonPred L)
    (hNotR1 : ¬ R 1)
    (hCov : forall t : Nat, t <= 5 -> InDoubleSumset L R t) :
    exists r : Nat, R r /\ 2 <= r /\ r <= 5 := by
  apply Classical.byContradiction
  intro hNo
  have hNoR : forall x : Nat, R x -> x <= 5 -> x = 0 := by
    intro x hx hx5
    by_cases h0 : x = 0
    · exact h0
    · by_cases h1 : x = 1
      · subst h1; exact False.elim (hNotR1 hx)
      · exfalso; exact hNo ⟨x, hx, by omega, hx5⟩
  apply sidon_sumset_never_covers_zero_to_five L hSidonL
  intro t ht
  rcases hCov t ht with ⟨u1, u2, v1, v2, hu1, hu2, hv1, hv2, hsum⟩
  have hv1_le : v1 <= 5 := by omega
  have hv2_le : v2 <= 5 := by omega
  have hv1_0 : v1 = 0 := hNoR v1 hv1 hv1_le
  have hv2_0 : v2 = 0 := hNoR v2 hv2 hv2_le
  exact ⟨u1, u2, hu1, hu2, by omega⟩

/-! ## Executable Finite Witness Checkers (Explicitly Evaluated via `decide`) -/

def pairSums (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | x :: rest => (x :: rest).map (fun y => x + y) ++ pairSums rest

def allDistinct : List Nat -> Bool
  | [] => true
  | x :: rest => !(rest.contains x) && allDistinct rest

def isSidonList (xs : List Nat) : Bool :=
  allDistinct (pairSums xs)

def embedsMod (xs : List Nat) (m : Nat) : Bool :=
  if m == 0 then false
  else allDistinct (xs.map (· % m)) && allDistinct ((pairSums xs).map (· % m))

def failsAllUpTo (xs : List Nat) (limit : Nat) : Bool :=
  (List.range limit).all (fun idx => !(embedsMod xs (idx + 1)))

def isMaximallyStubborn (xs : List Nat) (D : Nat) : Bool :=
  isSidonList xs && failsAllUpTo xs (2 * D) && embedsMod xs (2 * D + 1)

/-- Finite witness check (`decide`): `k = 5, D = 22`, `A = [0, 1, 14, 19, 22]` achieves `m*(A) = 45`. -/
theorem witness_k5_d22_stubborn :
    isMaximallyStubborn [0, 1, 14, 19, 22] 22 = true := by decide

/-- Finite witness check (`decide`): `k = 6, D = 35`, `A = [0, 1, 3, 21, 30, 35]` achieves `m*(A) = 71`. -/
theorem witness_k6_d35_stubborn :
    isMaximallyStubborn [0, 1, 3, 21, 30, 35] 35 = true := by decide

/-- Finite witness check (`decide`): `k = 7, D = 59`, `A = [0, 1, 8, 23, 50, 56, 59]` achieves `m*(A) = 119`. -/
theorem witness_k7_d59_stubborn :
    isMaximallyStubborn [0, 1, 8, 23, 50, 56, 59] 59 = true := by decide

#print axioms sidon_midpoint_forbidden
#print axioms sidon_no_reflection_pair
#print axioms cross_sum_strictly_above_half
#print axioms large_modulus_diff_decomposition
#print axioms large_modulus_exact_difference
#print axioms sidon_sumset_never_covers_zero_to_five
#print axioms stubborn_opposite_anchor_in_two_to_five
#print axioms witness_k5_d22_stubborn
#print axioms witness_k6_d35_stubborn
#print axioms witness_k7_d59_stubborn

end Konu12StubbornSidon
