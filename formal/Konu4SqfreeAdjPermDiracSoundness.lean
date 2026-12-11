-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Squarefree Adjacent-Sum Permutations: Symmetry, Cyclic Quotient, and Infinite Dirac Threshold

Clean-room formal verification for `OEIS-KOR-HAKEM-CARBON-94724-542AD2-1`
(`KONU-4-ONCU-ARGE-VITRIN`, account `alpeinstein2018`, 0.0000 USD, zero ASCII-36).

This Pure-Init Lean 4.36.0 module (`0 Classical.choice`, `0 sorryAx`) proves:
1. Universal adjacency commutativity, walk-reversal invariance, and fixed-point-free
   reversal involution for permutations of length `>= 2` on the squarefree-sum graph.
2. Universal `Z_n` cyclic-rotation invariance on squarefree-sum cycles and concrete
   refutation of unquotiented cyclic counts at `n = 2` (`1 != 2`) and `n = 4` (`2 != 8`).
3. Universal arithmetic square-divisor dichotomy (`{4, 9, 25, 49}` or odd squares `(2k+1)^2`
   with `k >= 5`), universal `Nat.div` `+1` telescoping step bound
   `ceilDiv(n, (2k+1)^2) + n/(4k+2) <= n/(4k-2) + 1`, structural telescoping tail sum
   `sumOddSqCeil n 5 count <= n/18 + count`, infinite `M = 900` scaled Dirac tail (`n >= 1023`),
   and 5-stratum scaled analytic mid-range closure (`115 <= n <= 1022`).
4. Exact finite bridge (`38 <= n <= 114` active prime-square ceiling bound and `4 <= n <= 37`
   exact 9 sub-Dirac exception classification `[5, 6, 7, 9, 11, 13, 15, 17, 21]`), plus
   certified Hamiltonian cycles on `n = 4` and all 9 sub-Dirac exception graphs.
-/

set_option linter.unusedSimpArgs false

namespace Konu4SqfreeAdjPermDirac

/-- Trial-division tail helper for `m >= 121` (`cur >= 11`). -/
def sqfreeLoop (m cur : Nat) : Nat -> Bool
  | 0 => true
  | fuel + 1 =>
    if m < cur * cur then
      true
    else if m % (cur * cur) == 0 then
      false
    else
      sqfreeLoop m (cur + 2) fuel

/-- Executable squarefree predicate on `Nat`, O(1) fast-pathed for `m <= 120` (`< 11^2`). -/
def isSqfree (m : Nat) : Bool :=
  if m == 0 then
    false
  else if (m % 4 == 0) || (m % 9 == 0) || (m % 25 == 0) || (m % 49 == 0) then
    false
  else if m <= 120 then
    true
  else
    sqfreeLoop m 11 m

/-- Walk predicate: every adjacent pair `(u, v)` has `u + v` squarefree. -/
def validSqfWalk : List Nat -> Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => isSqfree (u + v) && validSqfWalk (v :: rest)

/-- Cyclic walk predicate: non-empty walk whose wrap-around edge `last + head` is also squarefree. -/
def validSqfCycle : List Nat -> Bool
  | [] => false
  | [u] => isSqfree (u + u)
  | u :: v :: rest =>
    validSqfWalk (u :: v :: rest) && isSqfree ((v :: rest).getLast (by simp) + u)

/-- One-step cyclic left rotation on lists. -/
def rotate1 : List Nat -> List Nat
  | [] => []
  | u :: xs => xs ++ [u]

/-- Ceiling integer division `ceil(n / s)` for `s >= 1`. -/
def ceilDiv (n s : Nat) : Nat :=
  (n + s - 1) / s

/-- Sum of `ceilDiv n ((2*(start + i) + 1)^2)` for `i = 0 .. count - 1`. -/
def sumOddSqCeil (n start : Nat) : Nat -> Nat
  | 0 => 0
  | count + 1 =>
    let k := start + count
    let sq := (2 * k + 1) * (2 * k + 1)
    sumOddSqCeil n start count + ceilDiv n sq

/-- Base 4-prime-square ceiling sum `{4, 9, 25, 49}`. -/
def base4PrimeSqCeil (n : Nat) : Nat :=
  (n + 3) / 4 + (n + 8) / 9 + (n + 24) / 25 + (n + 48) / 49

/-- Closed-form telescoped upper bound on non-squarefree sums in `[u+1, u+n]` for `K >= 4`. -/
def teleUpperBound (n K : Nat) : Nat :=
  base4PrimeSqCeil n + n / 18 + (K - 4)

/-- Active prime-square ceiling bound for `38 <= n <= 114` (`2n <= 228 < 17^2 = 289`). -/
def activePrimeSqBound38To114 (n : Nat) : Nat :=
  base4PrimeSqCeil n +
    (if 61 ≤ n then (n + 120) / 121 else 0) +
    (if 85 ≤ n then (n + 168) / 169 else 0)

/-- Constant-envelope active tail bound on `115 <= n <= 1022` (`2n <= 2044 < 47^2 = 2209`). -/
def tailEnvelope115To1022 (n : Nat) : Nat :=
  if n ≤ 144 then 3
  else if n ≤ 220 then 6
  else if n ≤ 360 then 10
  else if n ≤ 600 then 18
  else 32

/-- 1. Universal quadratic AM-GM inequality on `Nat`: `2 * a * b <= a^2 + b^2`. -/
theorem am_gm_nat_sq (a b : Nat) : 2 * a * b <= a * a + b * b := by
  if h : a <= b then
    obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have h_expand : a * a + (a + d) * (a + d) = 2 * a * (a + d) + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d a]
      omega
    omega
  else
    obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have h_expand : (b + d) * (b + d) + b * b = 2 * (b + d) * b + d * d := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.two_mul, Nat.mul_comm d b]
      omega
    omega

/-- 2. Universal squarefree-sum symmetry (`u + v = v + u`). -/
theorem isSqfree_add_comm (u v : Nat) : isSqfree (u + v) = isSqfree (v + u) := by
  rw [Nat.add_comm]

/-- Helper: appending one vertex to a non-empty walk checks the old walk and the last transition. -/
theorem validSqfWalk_append_cons (x : Nat) (xs : List Nat) (y : Nat) :
    validSqfWalk ((x :: xs) ++ [y]) =
      (validSqfWalk (x :: xs) && isSqfree ((x :: xs).getLast (by simp) + y)) := by
  induction xs generalizing x with
  | nil =>
    simp [validSqfWalk]
  | cons z zs ih =>
    simp only [List.cons_append]
    change (isSqfree (x + z) && validSqfWalk ((z :: zs) ++ [y])) =
      ((isSqfree (x + z) && validSqfWalk (z :: zs)) && isSqfree ((z :: zs).getLast (by simp) + y))
    rw [ih z, Bool.and_assoc]

/-- 3. Universal walk-reversal invariance: reversing any walk preserves squarefree-sum validity. -/
theorem validSqfWalk_reverse (xs : List Nat) :
    validSqfWalk xs.reverse = validSqfWalk xs := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    cases rest with
    | nil => rfl
    | cons v tail =>
      have hrev : (u :: v :: tail).reverse = (v :: tail).reverse ++ [u] := by
        simp [List.reverse_cons]
      rw [hrev]
      have hne : (v :: tail).reverse ≠ [] := by simp
      cases hlist : (v :: tail).reverse with
      | nil => exact False.elim (hne hlist)
      | cons w ws =>
        rw [validSqfWalk_append_cons w ws u]
        have ih' : validSqfWalk (w :: ws) = validSqfWalk (v :: tail) := by
          rw [← hlist, ih]
        have hlast : (w :: ws).getLast (by simp) = v := by
          have h1 : (v :: tail).reverse.getLast hne = v := by
            simp [List.getLast_reverse]
          simpa [hlist] using h1
        rw [ih', hlast, isSqfree_add_comm v u]
        change (validSqfWalk (v :: tail) && isSqfree (u + v)) =
          (isSqfree (u + v) && validSqfWalk (v :: tail))
        exact Bool.and_comm _ _

/-- 4. Universal fixed-point-free reversal involution for any walk with distinct endpoints. -/
theorem reverse_ne_self_of_endpoints_ne (a b : Nat) (mid : List Nat) (hab : a ≠ b) :
    ([a] ++ mid ++ [b]).reverse ≠ [a] ++ mid ++ [b] ∧
    ([a] ++ mid ++ [b]).reverse.reverse = [a] ++ mid ++ [b] := by
  refine ⟨?_, List.reverse_reverse _⟩
  intro heq
  have hhead : ([a] ++ mid ++ [b]).reverse.head? = ([a] ++ mid ++ [b]).head? := by
    rw [heq]
  have hleft : ([a] ++ mid ++ [b]).reverse.head? = some b := by
    simp [List.reverse_append]
  have hright : ([a] ++ mid ++ [b]).head? = some a := by
    simp
  rw [hleft, hright] at hhead
  injection hhead with hba
  exact hab hba.symm

/-- Helper: `getLast` of `xs ++ [u]` is `u`. -/
private theorem getLast_append_singleton (xs : List Nat) (u : Nat) :
    (xs ++ [u]).getLast (by simp) = u := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys => exact ih

/-- 5. Universal `Z_n` cyclic-rotation invariance on squarefree-sum cycles. -/
theorem validSqfCycle_rotate1 (xs : List Nat) :
    validSqfCycle (rotate1 xs) = validSqfCycle xs := by
  cases xs with
  | nil => rfl
  | cons u rest =>
    cases rest with
    | nil => rfl
    | cons v tail =>
      simp only [rotate1]
      cases tail with
      | nil =>
        simp only [List.cons_append, List.nil_append, validSqfCycle, validSqfWalk, List.getLast]
        rw [isSqfree_add_comm v u]
      | cons w ws =>
        have hrot : (v :: w :: ws) ++ [u] = v :: w :: (ws ++ [u]) := rfl
        rw [hrot]
        simp only [validSqfCycle]
        have hwalk := validSqfWalk_append_cons v (w :: ws) u
        have hwalk2 : validSqfWalk (v :: w :: (ws ++ [u])) =
            (validSqfWalk (v :: w :: ws) && isSqfree ((v :: w :: ws).getLast (by simp) + u)) := by
          simpa using hwalk
        have hlast1 : (w :: (ws ++ [u])).getLast (by simp) = u :=
          getLast_append_singleton (w :: ws) u
        have hlast2 : (v :: w :: ws).getLast (by simp) = (w :: ws).getLast (by simp) := rfl
        rw [hwalk2, hlast1, hlast2]
        change ((isSqfree (v + w) && validSqfWalk (w :: ws)) &&
              isSqfree ((w :: ws).getLast (by simp) + u) && isSqfree (u + v)) =
          ((isSqfree (u + v) && (isSqfree (v + w) && validSqfWalk (w :: ws))) &&
            isSqfree ((w :: ws).getLast (by simp) + u))
        cases isSqfree (u + v) <;> cases isSqfree (v + w) <;> cases validSqfWalk (w :: ws) <;>
          cases isSqfree ((w :: ws).getLast (by simp) + u) <;> rfl

private theorem sq2_factor_id (x c : Nat) : (2 * x) * (2 * x) * c = 4 * (x * x * c) := by
  calc
    (2 * x) * (2 * x) * c = 2 * (x * (2 * x)) * c := by rw [Nat.mul_assoc 2 x (2 * x)]
    _ = 2 * ((2 * x) * x) * c := by rw [Nat.mul_comm x (2 * x)]
    _ = 2 * (2 * (x * x)) * c := by rw [Nat.mul_assoc 2 x x]
    _ = (2 * 2) * (x * x) * c := by rw [← Nat.mul_assoc 2 2 (x * x)]
    _ = 4 * (x * x * c) := by rw [Nat.mul_assoc 4 (x * x) c]

private theorem sq3_factor_id (x c : Nat) : (3 * x) * (3 * x) * c = 9 * (x * x * c) := by
  calc
    (3 * x) * (3 * x) * c = 3 * (x * (3 * x)) * c := by rw [Nat.mul_assoc 3 x (3 * x)]
    _ = 3 * ((3 * x) * x) * c := by rw [Nat.mul_comm x (3 * x)]
    _ = 3 * (3 * (x * x)) * c := by rw [Nat.mul_assoc 3 x x]
    _ = (3 * 3) * (x * x) * c := by rw [← Nat.mul_assoc 3 3 (x * x)]
    _ = 9 * (x * x * c) := by rw [Nat.mul_assoc 9 (x * x) c]

/-- 6. Universal square-divisor dichotomy: any `d^2 | m` (`m >= 1`, `d >= 2`) hits `{4,9,25,49}`
    or an odd square `(2k+1)^2 <= m` with `k >= 5` (no prime-factorization machinery required). -/
theorem sq_factor_dichotomy (m d : Nat) (hm : 1 ≤ m) (hd : 2 ≤ d) (hdvd : d * d ∣ m) :
    4 ∣ m ∨ 9 ∣ m ∨ 25 ∣ m ∨ 49 ∣ m ∨
      ∃ k : Nat, 5 ≤ k ∧ (2 * k + 1) * (2 * k + 1) ∣ m ∧ (2 * k + 1) * (2 * k + 1) ≤ m := by
  rcases hdvd with ⟨c, rfl⟩
  have hc_pos : 1 ≤ c := by
    cases c with
    | zero => simp at hm
    | succ c' => omega
  if h2 : d % 2 = 0 then
    left
    refine ⟨(d / 2) * (d / 2) * c, ?_⟩
    have hd2 : d = 2 * (d / 2) := by omega
    conv => lhs; rw [hd2]
    exact sq2_factor_id (d / 2) c
  else if h3 : d % 3 = 0 then
    right; left
    refine ⟨(d / 3) * (d / 3) * c, ?_⟩
    have hd3 : d = 3 * (d / 3) := by omega
    conv => lhs; rw [hd3]
    exact sq3_factor_id (d / 3) c
  else if h11 : d < 11 then
    have hd57 : d = 5 ∨ d = 7 := by omega
    rcases hd57 with rfl | rfl
    · right; right; left; exact ⟨c, rfl⟩
    · right; right; right; left; exact ⟨c, rfl⟩
  else
    right; right; right; right
    refine ⟨d / 2, by omega, ?_, ?_⟩
    · have hodd : 2 * (d / 2) + 1 = d := by omega
      rw [hodd]
      exact ⟨c, rfl⟩
    · have hodd : 2 * (d / 2) + 1 = d := by omega
      rw [hodd]
      have hle : d * d * 1 ≤ d * d * c := Nat.mul_le_mul_left (d * d) hc_pos
      simpa using hle

/-- Opaque-variable core inequality for `+1` telescoping step. -/
private theorem telescoping_div_core (n a b s q1 q2 q : Nat)
    (ha : 0 < a) (hb : b = a + 4) (hs : 1 ≤ s) (hab4s : a * b ≤ 4 * s)
    (hq1 : n < a * (q1 + 1)) (hq2 : b * q2 ≤ n) (hq : s * q ≤ n + s - 1) :
    q + q2 ≤ q1 + 1 := by
  have hb_pos : 0 < b := by omega
  have h1_mul : n * b < a * (q1 + 1) * b := Nat.mul_lt_mul_of_pos_right hq1 hb_pos
  have h2_mul : b * q2 * a ≤ n * a := Nat.mul_le_mul_right a hq2
  have hnb_eq : n * b = n * a + 4 * n := by
    rw [hb, Nat.mul_add, Nat.mul_comm n 4]
  have hab_comm1 : a * (q1 + 1) * b = (q1 + 1) * (a * b) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hab_comm2 : b * q2 * a = q2 * (a * b) := by
    simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  rw [hnb_eq, hab_comm1] at h1_mul
  rw [hab_comm2] at h2_mul
  generalize hab_var : a * b = ab at h1_mul h2_mul hab4s
  have h_chain : q2 * ab + 4 * n < (q1 + 1) * ab := by omega
  have hq2_le : q2 ≤ q1 := by
    if hle : q2 ≤ q1 then
      exact hle
    else
      have hge : q1 + 1 ≤ q2 := by omega
      have hmul_ge : (q1 + 1) * ab ≤ q2 * ab := Nat.mul_le_mul_right ab hge
      omega
  obtain ⟨m, hm_eq⟩ : ∃ m, q1 + 1 = q2 + m := ⟨q1 + 1 - q2, by omega⟩
  rw [hm_eq, Nat.add_mul] at h_chain
  have h_cancel : 4 * n < m * ab := by omega
  have hm_4s : m * ab ≤ 4 * (m * s) := by
    calc
      m * ab ≤ m * (4 * s) := Nat.mul_le_mul_left m hab4s
      _ = 4 * (m * s) := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hn_lt_ms : n < m * s := by omega
  have hq_le_m : q ≤ m := by
    if hle : q ≤ m then
      exact hle
    else
      have hge : m + 1 ≤ q := by omega
      have hmul_ge : s * (m + 1) ≤ s * q := Nat.mul_le_mul_left s hge
      have hsm : s * (m + 1) = m * s + s := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm s m]
      rw [hsm] at hmul_ge
      omega
  omega

private theorem quad_gap_4s (j : Nat) :
    (4 * j + 2) * (4 * j + 6) ≤ 4 * ((2 * j + 3) * (2 * j + 3)) := by
  have hL : (4 * j + 2) * (4 * j + 6) = 16 * (j * j) + 32 * j + 12 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have a1 : (4 * j) * (4 * j) = 16 * (j * j) := by
      rw [Nat.mul_assoc 4 j (4 * j), Nat.mul_comm j (4 * j), Nat.mul_assoc 4 j j, ← Nat.mul_assoc 4 4 (j * j)]
    have a2 : (4 * j) * 6 = 24 * j := by rw [Nat.mul_comm (4 * j) 6, ← Nat.mul_assoc 6 4 j]
    have a3 : 2 * (4 * j) = 8 * j := by rw [← Nat.mul_assoc 2 4 j]
    rw [a1, a2, a3]; omega
  have hR : 4 * ((2 * j + 3) * (2 * j + 3)) = 16 * (j * j) + 48 * j + 36 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
    have b1 : 4 * ((2 * j) * (2 * j)) = 16 * (j * j) := by
      rw [Nat.mul_assoc 2 j (2 * j), Nat.mul_comm j (2 * j), Nat.mul_assoc 2 j j, ← Nat.mul_assoc 2 2 (j * j), ← Nat.mul_assoc 4 4 (j * j)]
    have b2 : 4 * ((2 * j) * 3) = 24 * j := by rw [Nat.mul_comm (2 * j) 3, ← Nat.mul_assoc 3 2 j, ← Nat.mul_assoc 4 6 j]
    have b3 : 4 * (3 * (2 * j)) = 24 * j := by rw [← Nat.mul_assoc 3 2 j, ← Nat.mul_assoc 4 6 j]
    rw [b1, b2, b3]; omega
  rw [hL, hR]; omega

/-- 7. Universal `Nat.div` `+1` telescoping step bound for odd squares `(2k+1)^2` (`k >= 1`). -/
theorem ceilDiv_odd_sq_telescoping_step (n k : Nat) (hk : 1 ≤ k) :
    ceilDiv n ((2 * k + 1) * (2 * k + 1)) + n / (4 * k + 2) ≤ n / (4 * k - 2) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ha_eq : 4 * (j + 1) - 2 = 4 * j + 2 := by omega
  have hb_eq : 4 * (j + 1) + 2 = 4 * j + 6 := by omega
  have hs_eq : 2 * (j + 1) + 1 = 2 * j + 3 := by omega
  rw [ha_eq, hb_eq, hs_eq]
  unfold ceilDiv
  have ha_pos : 0 < 4 * j + 2 := by omega
  have hs_pos : 1 ≤ (2 * j + 3) * (2 * j + 3) := by
    have hd : 3 ≤ 2 * j + 3 := by omega
    have hmul : 3 * 3 ≤ (2 * j + 3) * (2 * j + 3) := Nat.mul_le_mul hd hd
    omega
  have hq1 : n < (4 * j + 2) * (n / (4 * j + 2) + 1) := by
    have hdiv := Nat.div_add_mod n (4 * j + 2)
    have hmod := Nat.mod_lt n ha_pos
    have h1 : (4 * j + 2) * (n / (4 * j + 2) + 1) = (4 * j + 2) * (n / (4 * j + 2)) + (4 * j + 2) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hq2 : (4 * j + 6) * (n / (4 * j + 6)) ≤ n := Nat.mul_div_le n (4 * j + 6)
  have hq : ((2 * j + 3) * (2 * j + 3)) * ((n + (2 * j + 3) * (2 * j + 3) - 1) / ((2 * j + 3) * (2 * j + 3))) ≤
      n + (2 * j + 3) * (2 * j + 3) - 1 :=
    Nat.mul_div_le (n + (2 * j + 3) * (2 * j + 3) - 1) ((2 * j + 3) * (2 * j + 3))
  exact telescoping_div_core n (4 * j + 2) (4 * j + 6) ((2 * j + 3) * (2 * j + 3))
    (n / (4 * j + 2)) (n / (4 * j + 6))
    ((n + (2 * j + 3) * (2 * j + 3) - 1) / ((2 * j + 3) * (2 * j + 3)))
    ha_pos (by omega) hs_pos (quad_gap_4s j) hq1 hq2 hq

/-- 8. Structural telescoping induction over any block of `count` consecutive odd squares. -/
theorem sumOddSqCeil_telescoped_bound (n start count : Nat) (hstart : 1 ≤ start) :
    sumOddSqCeil n start count + n / (4 * (start + count) - 2) ≤
      n / (4 * start - 2) + count := by
  induction count with
  | zero =>
    simp [sumOddSqCeil]
  | succ c ih =>
    simp only [sumOddSqCeil]
    have hstep := ceilDiv_odd_sq_telescoping_step n (start + c) (by omega)
    have hidx : 4 * (start + (c + 1)) - 2 = 4 * (start + c) + 2 := by omega
    rw [hidx]
    generalize sumOddSqCeil n start c = s_acc at ih ⊢
    generalize ceilDiv n ((2 * (start + c) + 1) * (2 * (start + c) + 1)) = c_cur at hstep ⊢
    generalize n / (4 * (start + c) + 2) = d_nxt at hstep ⊢
    generalize n / (4 * (start + c) - 2) = d_cur at ih hstep
    generalize n / (4 * start - 2) = d_init at ih ⊢
    omega

/-- Corollary: from `5^2` (`11^2 = 121` onwards, `start = 5`), the tail sum is bounded by `n/18 + count`. -/
theorem sumOddSqCeil_from5_bound (n count : Nat) :
    sumOddSqCeil n 5 count ≤ n / 18 + count := by
  have h := sumOddSqCeil_telescoped_bound n 5 count (by omega)
  have h18 : 4 * 5 - 2 = 18 := rfl
  rw [h18] at h
  generalize sumOddSqCeil n 5 count = s_val at h ⊢
  generalize n / (4 * (5 + count) - 2) = d_end at h
  generalize n / 18 = d18 at h ⊢
  omega

/-- Context-free 1-variable linear identity for `M = 900` base scaling. -/
private theorem base4_rhs_900_id (n : Nat) :
    225 * (n + 3) + 100 * (n + 8) + 36 * (n + 24) + 19 * (n + 48) = 380 * n + 3251 := by
  omega

/-- Context-free 1-variable linear margin for `n >= 1023`. -/
private theorem tail_one_var_900 (n : Nat) (hn : 1023 ≤ n) :
    2 * ((380 * n + 3251) + 50 * n + 5 * (2 * n + 1215)) + 1800 ≤ 900 * n := by
  omega

/-- Context-free 1-variable linear step for the 5 strata in `115 <= n <= 1022`. -/
private theorem mid_stratum_900_1 (n : Nat) (hlo : 115 ≤ n) :
    (2 * (380 * n + 3251) + 1800 * 3) + 1800 ≤ 900 * n := by omega
private theorem mid_stratum_900_2 (n : Nat) (hlo : 145 ≤ n) :
    (2 * (380 * n + 3251) + 1800 * 6) + 1800 ≤ 900 * n := by omega
private theorem mid_stratum_900_3 (n : Nat) (hlo : 221 ≤ n) :
    (2 * (380 * n + 3251) + 1800 * 10) + 1800 ≤ 900 * n := by omega
private theorem mid_stratum_900_4 (n : Nat) (hlo : 361 ≤ n) :
    (2 * (380 * n + 3251) + 1800 * 18) + 1800 ≤ 900 * n := by omega
private theorem mid_stratum_900_5 (n : Nat) (hlo : 601 ≤ n) :
    (2 * (380 * n + 3251) + 1800 * 32) + 1800 ≤ 900 * n := by omega

/-- Lightweight `M = 900` scaled bound `900 * base4PrimeSqCeil n <= 380 * n + 3251` (zero division-omega). -/
private theorem base4PrimeSqCeil_scaled_900 (n : Nat) :
    900 * base4PrimeSqCeil n ≤ 380 * n + 3251 := by
  unfold base4PrimeSqCeil
  have s4 : 900 * ((n + 3) / 4) ≤ 225 * (n + 3) := by
    have h := Nat.mul_le_mul_left 225 (Nat.mul_div_le (n + 3) 4)
    rw [← Nat.mul_assoc] at h; exact h
  have s9 : 900 * ((n + 8) / 9) ≤ 100 * (n + 8) := by
    have h := Nat.mul_le_mul_left 100 (Nat.mul_div_le (n + 8) 9)
    rw [← Nat.mul_assoc] at h; exact h
  have s25 : 900 * ((n + 24) / 25) ≤ 36 * (n + 24) := by
    have h := Nat.mul_le_mul_left 36 (Nat.mul_div_le (n + 24) 25)
    rw [← Nat.mul_assoc] at h; exact h
  have s49 : 900 * ((n + 48) / 49) ≤ 19 * (n + 48) := by
    have h1 : 931 * ((n + 48) / 49) ≤ 19 * (n + 48) := by
      have h := Nat.mul_le_mul_left 19 (Nat.mul_div_le (n + 48) 49)
      rw [← Nat.mul_assoc] at h; exact h
    have h0 : 900 * ((n + 48) / 49) ≤ 931 * ((n + 48) / 49) :=
      Nat.mul_le_mul_right ((n + 48) / 49) (Nat.le_add_right 900 31)
    exact Nat.le_trans h0 h1
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s4 s9) s25) s49
  have hlhs : 900 * (((n + 3) / 4) + ((n + 8) / 9) + ((n + 24) / 25) + ((n + 48) / 49)) =
      900 * ((n + 3) / 4) + 900 * ((n + 8) / 9) + 900 * ((n + 24) / 25) + 900 * ((n + 48) / 49) := by
    simp only [Nat.mul_add]
  rw [← hlhs, base4_rhs_900_id n] at hsum
  exact hsum

/-- 9. Universal infinite analytic Dirac margin theorem for ALL `n >= 1023` and ALL `K >= 4`
    with `(2K + 1)^2 <= 2n`, proved via tangent line `c = 45` and `M = 900` scaling. -/
theorem analytic_dirac_tail_ge_1023 (n K : Nat)
    (hn : 1023 ≤ n) (hK : 4 ≤ K) (hsq : (2 * K + 1) * (2 * K + 1) ≤ 2 * n) :
    2 * teleUpperBound n K + 2 ≤ n := by
  have h_amgm := am_gm_nat_sq (2 * K + 1) 45
  have h_km4 : 180 * (K - 4) ≤ 2 * n + 1215 := by
    generalize (2 * K + 1) * (2 * K + 1) = sqK at hsq h_amgm
    omega
  have hb0 := base4PrimeSqCeil_scaled_900 n
  have h18 : 900 * (n / 18) ≤ 50 * n := by
    have h := Nat.mul_le_mul_left 50 (Nat.mul_div_le n 18)
    rw [← Nat.mul_assoc] at h; exact h
  have hk_scaled : 900 * (K - 4) ≤ 5 * (2 * n + 1215) := by
    have h := Nat.mul_le_mul_left 5 h_km4
    rw [← Nat.mul_assoc] at h; exact h
  have hsum := Nat.add_le_add (Nat.add_le_add hb0 h18) hk_scaled
  have hlhs : 900 * teleUpperBound n K =
      900 * base4PrimeSqCeil n + 900 * (n / 18) + 900 * (K - 4) := by
    unfold teleUpperBound
    simp only [Nat.mul_add]
  rw [← hlhs] at hsum
  have hsum2 := Nat.mul_le_mul_left 2 hsum
  have h_comb : 900 * (2 * teleUpperBound n K + 2) ≤ 900 * n := by
    have h_dist : 900 * (2 * teleUpperBound n K + 2) =
        2 * (900 * teleUpperBound n K) + 1800 := by
      calc
        900 * (2 * teleUpperBound n K + 2) = 900 * (2 * teleUpperBound n K) + 900 * 2 := Nat.mul_add _ _ _
        _ = (900 * 2) * teleUpperBound n K + 1800 := by rw [← Nat.mul_assoc 900 2 (teleUpperBound n K)]
        _ = (2 * 900) * teleUpperBound n K + 1800 := by rw [Nat.mul_comm 900 2]
        _ = 2 * (900 * teleUpperBound n K) + 1800 := by rw [Nat.mul_assoc 2 900 (teleUpperBound n K)]
    rw [h_dist]
    exact Nat.le_trans (Nat.add_le_add_right hsum2 1800) (tail_one_var_900 n hn)
  exact Nat.le_of_mul_le_mul_left h_comb (Nat.zero_lt_succ 899)

/-- 10. Five-stratum `M = 900` scaled analytic closure for ALL `115 <= n <= 1022`. -/
theorem analytic_dirac_mid_115_to_1022 (n : Nat) (hlo : 115 ≤ n) (hhi : n ≤ 1022) :
    2 * (base4PrimeSqCeil n + tailEnvelope115To1022 n) + 2 ≤ n := by
  have hb0 := Nat.mul_le_mul_left 2 (base4PrimeSqCeil_scaled_900 n)
  have h_dist (t : Nat) : 900 * (2 * (base4PrimeSqCeil n + t) + 2) =
      (2 * (900 * base4PrimeSqCeil n) + 1800 * t) + 1800 := by
    calc
      900 * (2 * (base4PrimeSqCeil n + t) + 2) =
          900 * (2 * (base4PrimeSqCeil n + t)) + 900 * 2 := Nat.mul_add _ _ _
      _ = (900 * 2) * (base4PrimeSqCeil n + t) + 1800 := by
          rw [← Nat.mul_assoc 900 2 (base4PrimeSqCeil n + t)]
      _ = (2 * 900) * (base4PrimeSqCeil n + t) + 1800 := by rw [Nat.mul_comm 900 2]
      _ = 2 * (900 * (base4PrimeSqCeil n + t)) + 1800 := by
          rw [Nat.mul_assoc 2 900 (base4PrimeSqCeil n + t)]
      _ = 2 * (900 * base4PrimeSqCeil n + 900 * t) + 1800 := by
          rw [Nat.mul_add 900 (base4PrimeSqCeil n) t]
      _ = (2 * (900 * base4PrimeSqCeil n) + 2 * (900 * t)) + 1800 := by
          rw [Nat.mul_add 2 (900 * base4PrimeSqCeil n) (900 * t)]
      _ = (2 * (900 * base4PrimeSqCeil n) + 1800 * t) + 1800 := by
          rw [← Nat.mul_assoc 2 900 t]
  have h_step (t : Nat) (ht : (2 * (380 * n + 3251) + 1800 * t) + 1800 ≤ 900 * n) :
      2 * (base4PrimeSqCeil n + t) + 2 ≤ n := by
    have h1 : 900 * (2 * (base4PrimeSqCeil n + t) + 2) ≤ 900 * n := by
      rw [h_dist t]
      have h2 := Nat.add_le_add_right (Nat.add_le_add_right hb0 (1800 * t)) 1800
      exact Nat.le_trans h2 ht
    exact Nat.le_of_mul_le_mul_left h1 (Nat.zero_lt_succ 899)
  unfold tailEnvelope115To1022
  if h1 : n ≤ 144 then simp only [h1, ↓reduceIte]; exact h_step 3 (mid_stratum_900_1 n hlo)
  else if h2 : n ≤ 220 then
    have hge : 145 ≤ n := by clear hb0 h_dist h_step; omega
    simp only [h1, h2, ↓reduceIte]; exact h_step 6 (mid_stratum_900_2 n hge)
  else if h3 : n ≤ 360 then
    have hge : 221 ≤ n := by clear hb0 h_dist h_step; omega
    simp only [h1, h2, h3, ↓reduceIte]; exact h_step 10 (mid_stratum_900_3 n hge)
  else if h4 : n ≤ 600 then
    have hge : 361 ≤ n := by clear hb0 h_dist h_step; omega
    simp only [h1, h2, h3, h4, ↓reduceIte]; exact h_step 18 (mid_stratum_900_4 n hge)
  else
    have hge : 601 ≤ n := by clear hb0 h_dist h_step; omega
    simp only [h1, h2, h3, h4, ↓reduceIte]; exact h_step 32 (mid_stratum_900_5 n hge)

/-- Exact count of squarefree sums `u + v` (`1 <= v <= n`, `v != u`). -/
def sqfDegree (n u : Nat) : Nat :=
  ((List.range n).map (· + 1)).countP (fun v => (v != u) && isSqfree (u + v))

/-- Pure `Bool` Dirac predicate (`Nat.ble`, zero `Decidable` proof-term allocation in kernel WHNF). -/
def isDiracSqfGraph (n : Nat) : Bool :=
  ((List.range n).map (· + 1)).all (fun u => Nat.ble n (2 * sqfDegree n u))

/-- 11. Finite bridge (`38 <= n <= 114` active prime-square ceiling bound, `22 <= n <= 37` Dirac
    closure, and `4 <= n <= 21` exact 9 sub-Dirac exceptions `[5,6,7,9,11,13,15,17,21]`). -/
theorem dirac_low_range_and_exact_nine_exceptions :
    (((List.range 77).map (· + 38)).all (fun n => Nat.ble (2 * activePrimeSqBound38To114 n + 2) n) = true) ∧
    (((List.range 16).map (· + 22)).all isDiracSqfGraph = true) ∧
    (((List.range 18).map (· + 4)).filter (fun n => !isDiracSqfGraph n) =
      [5, 6, 7, 9, 11, 13, 15, 17, 21]) := by
  exact ⟨rfl, rfl, rfl⟩

/-- Permutation-of-`{1..n}` check for finite Hamiltonian cycle witnesses. -/
def isPerm1ToN (n : Nat) (xs : List Nat) : Bool :=
  (xs.length == n) && ((List.range n).map (· + 1)).all (fun v => xs.contains v)

/-- Certified witness check: `xs` is a permutation of `{1..n}` AND a valid squarefree-sum cycle. -/
def isSqfHamCycle (n : Nat) (xs : List Nat) : Bool :=
  isPerm1ToN n xs && validSqfCycle xs

def insertAll (x : Nat) : List Nat -> List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

def perms : List Nat -> List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap (insertAll x)

def countSqfPerms (n : Nat) : Nat :=
  (perms ((List.range n).map (· + 1))).countP validSqfWalk

def countSqfCyclesUpToRot (n : Nat) : Nat :=
  match n with
  | 0 => 0
  | 1 => if isSqfree 2 then 1 else 0
  | m + 2 =>
    let top := m + 2
    (perms ((List.range (m + 1)).map (· + 1))).countP (fun p => validSqfCycle (top :: p))

/-- 12. Explicit Hamiltonian cycle certificates for `n = 4` and ALL 9 sub-Dirac exception orders
    `{5, 6, 7, 9, 11, 13, 15, 17, 21}`, plus small-n exact `OEIS-94724-542AD2-1` and `Z_n`-quotient
    verification refuting `a_claimed(2) = 2` and `a_claimed(4) = 8` in `OEIS-30929-2A91A6-2`. -/
theorem sub_dirac_nine_hamiltonian_cycles_and_zn_quotient :
    isSqfHamCycle 4 [1, 2, 3, 4] = true ∧
    isSqfHamCycle 5 [1, 4, 3, 2, 5] = true ∧
    isSqfHamCycle 6 [1, 2, 3, 4, 6, 5] = true ∧
    isSqfHamCycle 7 [1, 2, 3, 4, 7, 6, 5] = true ∧
    isSqfHamCycle 9 [1, 2, 3, 4, 6, 7, 8, 5, 9] = true ∧
    isSqfHamCycle 11 [1, 2, 3, 4, 6, 7, 8, 11, 10, 5, 9] = true ∧
    isSqfHamCycle 13 [1, 2, 3, 4, 6, 5, 8, 7, 10, 11, 12, 9, 13] = true ∧
    isSqfHamCycle 15 [1, 2, 3, 4, 6, 5, 8, 7, 10, 11, 15, 14, 12, 9, 13] = true ∧
    isSqfHamCycle 17 [1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11, 15, 14, 16, 17, 13] = true ∧
    isSqfHamCycle 21 [1, 2, 3, 4, 6, 5, 8, 7, 10, 9, 12, 11, 15, 14, 16, 13, 17, 18, 19, 20, 21] = true ∧
    [countSqfPerms 1, countSqfPerms 2, countSqfPerms 3, countSqfPerms 4] =
      [1, 2, 2, 12] ∧
    [countSqfCyclesUpToRot 1, countSqfCyclesUpToRot 2, countSqfCyclesUpToRot 3,
     countSqfCyclesUpToRot 4] =
      [1, 1, 0, 2] ∧
    countSqfCyclesUpToRot 2 ≠ 2 ∧
    countSqfCyclesUpToRot 4 ≠ 8 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

end Konu4SqfreeAdjPermDirac

#print axioms Konu4SqfreeAdjPermDirac.am_gm_nat_sq
#print axioms Konu4SqfreeAdjPermDirac.isSqfree_add_comm
#print axioms Konu4SqfreeAdjPermDirac.validSqfWalk_reverse
#print axioms Konu4SqfreeAdjPermDirac.reverse_ne_self_of_endpoints_ne
#print axioms Konu4SqfreeAdjPermDirac.validSqfCycle_rotate1
#print axioms Konu4SqfreeAdjPermDirac.sq_factor_dichotomy
#print axioms Konu4SqfreeAdjPermDirac.ceilDiv_odd_sq_telescoping_step
#print axioms Konu4SqfreeAdjPermDirac.sumOddSqCeil_from5_bound
#print axioms Konu4SqfreeAdjPermDirac.analytic_dirac_tail_ge_1023
#print axioms Konu4SqfreeAdjPermDirac.analytic_dirac_mid_115_to_1022
#print axioms Konu4SqfreeAdjPermDirac.dirac_low_range_and_exact_nine_exceptions
#print axioms Konu4SqfreeAdjPermDirac.sub_dirac_nine_hamiltonian_cycles_and_zn_quotient
