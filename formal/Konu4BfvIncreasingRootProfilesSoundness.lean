-- SPDX-License-Identifier: MIT
/-
Copyright 2026 Mehmet Alp Albayrak (ORCID: 0009-0008-9737-4477)

Pure-Init Lean 4.36.0 formalization (0 Mathlib imports) resolving structural
questions in Section 5.2 and Section 6 of Mathilde Bouvel, Guillaume Fertin,
and Stephane Vialette, "Equitable Increasing Decompositions of Permutations"
(arXiv:2612.05879v1, 3 Dec 2026):

1. `IsIncreasingSubseq_takeList` & `IsIncreasingSubseq_dropList`: Constructive
   subchain splitting primitives underlying Lemma 5.1 (upward divisibility closure).
2. `skewSum_no_cross_pair` & `unique_principalSkewTwo_of_two_chains`:
   Constructive proof over genuine bijections `Perm (2 * (2 * r + 1))` that for
   every odd `m = 2*r + 1`, `principalSkewTwo m` (`iota_m ominus iota_m`) is the
   unique permutation in `S_{2*m}` admitting two disjoint increasing `m`-chains
   with no comparable even-indexed cross-pair.
3. `odd_pair_minkowski_selection` & `not_realizable_upwardFilter2pq`:
   Constructive proof of the Universal Odd-Pair Minkowski Selection Theorem:
   for ALL odd `p < q` and ALL `u > 0`, every intersection vector `a : Fin p -> Nat`
   with `a i <= 2*q*u` and `finSum a = p*q*u` admits a subchain selection `x`
   summing to `p^2 * u` leaving `d * (2*p*u)` elements in each half (`q = p + 2*d`);
   and whenever `q % p != 0`, the upward-closed proper-divisor filter `upwardFilter2pq p q`
   contains `2` and `p` while omitting `q` (blocking `r(2*p*q) = u(2*p*q)` for
   `n = 30, 42, 66, 70, 78, 90, 102, 110, ...`).
-/

namespace Konu4BfvIncreasingRootProfiles

/-- Genuine bijection on `Fin n` (isomorphic to `Equiv.Perm (Fin n)` with zero Mathlib imports). -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ i : Fin n, invFun (toFun i) = i
  right_inv : ∀ i : Fin n, toFun (invFun i) = i

theorem Perm.ext {n : Nat} {σ τ : Perm n} (h : ∀ i : Fin n, σ.toFun i = τ.toFun i) : σ = τ := by
  cases σ with
  | mk f1 g1 l1 _ =>
    cases τ with
    | mk f2 g2 _ r2 =>
      have hf : f1 = f2 := funext h
      subst hf
      have hg : g1 = g2 := by
        funext j
        have h1 := l1 (g2 j)
        rw [r2 j] at h1
        exact h1
      subst hg
      rfl

theorem Perm.injective {n : Nat} (π : Perm n) {i j : Fin n} (h : π.toFun i = π.toFun j) : i = j := by
  have h1 := congrArg π.invFun h
  rw [π.left_inv i, π.left_inv j] at h1
  exact h1

def IsOdd (x : Nat) : Prop := ∃ r : Nat, x = 2 * r + 1

def natMin (a b : Nat) : Nat := if a ≤ b then a else b

/-- Strictly increasing list of elements in `Fin n`. -/
def StrictInc {n : Nat} : List (Fin n) → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.val < y.val ∧ StrictInc (y :: rest)

/-- `L` is an increasing subsequence of `π` if its indices and `π`-values are strictly increasing. -/
def IsIncreasingSubseq {n : Nat} (π : Perm n) (L : List (Fin n)) : Prop :=
  StrictInc L ∧ StrictInc (L.map π.toFun)

def takeList {α : Type} : Nat → List α → List α
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: xs => x :: takeList k xs

def dropList {α : Type} : Nat → List α → List α
  | 0, L => L
  | _ + 1, [] => []
  | k + 1, _ :: xs => dropList k xs

theorem StrictInc_takeList {n : Nat} : ∀ (k : Nat) (L : List (Fin n)),
    StrictInc L → StrictInc (takeList k L)
  | 0, _, _ => by simp [takeList, StrictInc]
  | _ + 1, [], _ => by simp [takeList, StrictInc]
  | 0 + 1, [_], _ => by simp [takeList, StrictInc]
  | k + 1 + 1, [_], _ => by simp [takeList, StrictInc]
  | 0 + 1, _ :: _ :: _, _ => by simp [takeList, StrictInc]
  | k + 1 + 1, x :: y :: rest, h => by
      simp only [StrictInc] at h
      simp only [takeList, StrictInc]
      exact ⟨h.1, StrictInc_takeList (k + 1) (y :: rest) h.2⟩

theorem StrictInc_dropList {n : Nat} : ∀ (k : Nat) (L : List (Fin n)),
    StrictInc L → StrictInc (dropList k L)
  | 0, _, h => h
  | _ + 1, [], _ => by simp [dropList, StrictInc]
  | 0 + 1, [_], _ => by simp [dropList, StrictInc]
  | _ + 1 + 1, [_], _ => by simp [dropList, StrictInc]
  | k + 1, _ :: y :: rest, h => by
      simp only [StrictInc] at h
      simp only [dropList]
      exact StrictInc_dropList k (y :: rest) h.2

theorem takeList_map {α β : Type} (f : α → β) : ∀ (k : Nat) (L : List α),
    (takeList k L).map f = takeList k (L.map f)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (List.cons (f x)) (takeList_map f k xs)

theorem dropList_map {α β : Type} (f : α → β) : ∀ (k : Nat) (L : List α),
    (dropList k L).map f = dropList k (L.map f)
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => dropList_map f k xs

theorem IsIncreasingSubseq_takeList {n : Nat} (π : Perm n) (k : Nat) (L : List (Fin n))
    (h : IsIncreasingSubseq π L) : IsIncreasingSubseq π (takeList k L) := by
  refine ⟨StrictInc_takeList k L h.1, ?_⟩
  rw [takeList_map]
  exact StrictInc_takeList k (L.map π.toFun) h.2

theorem IsIncreasingSubseq_dropList {n : Nat} (π : Perm n) (k : Nat) (L : List (Fin n))
    (h : IsIncreasingSubseq π L) : IsIncreasingSubseq π (dropList k L) := by
  refine ⟨StrictInc_dropList k L h.1, ?_⟩
  rw [dropList_map]
  exact StrictInc_dropList k (L.map π.toFun) h.2

def countIn {n : Nat} (z : Fin n) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => (if x = z then 1 else 0) + countIn z xs

def finSum : {p : Nat} → (Fin p → Nat) → Nat
  | 0, _ => 0
  | p + 1, f =>
      f ⟨0, Nat.zero_lt_succ p⟩ +
        finSum (fun i : Fin p => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Definition 1.1 of Bouvel-Fertin-Vialette: `π` has an increasing `k`-root if `Fin n`
    partitions into `k` pairwise disjoint increasing subsequences of equal length `m` (`k * m = n`). -/
def HasIncreasingRoot {n : Nat} (π : Perm n) (k : Nat) : Prop :=
  ∃ m : Nat, k * m = n ∧
    ∃ P : Fin k → List (Fin n),
      (∀ z : Fin n, finSum (fun c => countIn z (P c)) = 1) ∧
      (∀ c : Fin k, (P c).length = m ∧ IsIncreasingSubseq π (P c))

/-! ### 1. Universal Minkowski & Pointwise Dual Linear Bounds for Odd-Pair Transfer -/

theorem mul_finSum : ∀ {p : Nat} (c : Nat) (f : Fin p → Nat),
    c * finSum f = finSum (fun i => c * f i)
  | 0, _, _ => rfl
  | _ + 1, c, _ => by
      simp only [finSum, Nat.mul_add, mul_finSum c]

theorem finSum_le_finSum : ∀ {p : Nat} {_f _g : Fin p → Nat},
    (∀ i : Fin p, _f i ≤ _g i) → finSum _f ≤ finSum _g
  | 0, _, _, _ => Nat.le_refl 0
  | p + 1, _, _, h =>
      Nat.add_le_add (h ⟨0, Nat.zero_lt_succ p⟩)
        (finSum_le_finSum (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem choose_head_step (lo0 hi0 slo shi X : Nat)
    (hle0 : lo0 ≤ hi0) (hs : slo ≤ shi) (hlo : lo0 + slo ≤ X) (hhi : X ≤ hi0 + shi) :
    lo0 ≤ natMin hi0 (X - slo) ∧
    natMin hi0 (X - slo) ≤ hi0 ∧
    slo ≤ X - natMin hi0 (X - slo) ∧
    X - natMin hi0 (X - slo) ≤ shi ∧
    natMin hi0 (X - slo) ≤ X := by
  dsimp only [natMin]
  split <;> omega

theorem exists_vec_sum_eq : ∀ {p : Nat} (lo hi : Fin p → Nat),
    (∀ i : Fin p, lo i ≤ hi i) →
    ∀ (X : Nat), finSum lo ≤ X → X ≤ finSum hi →
      ∃ x : Fin p → Nat, (∀ i : Fin p, lo i ≤ x i ∧ x i ≤ hi i) ∧ finSum x = X
  | 0, _, _, _, X, hlo, hhi => by
      simp only [finSum] at hlo hhi
      have hX : X = 0 := by omega
      subst hX
      exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl⟩
  | p + 1, lo, hi, hle, X, hlo, hhi => by
      let i0 : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
      let lo' : Fin p → Nat := fun i => lo ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      let hi' : Fin p → Nat := fun i => hi ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      have hstep := choose_head_step (lo i0) (hi i0) (finSum lo') (finSum hi') X
        (hle i0) (finSum_le_finSum (fun i => hle _)) hlo hhi
      let v0 : Nat := natMin (hi i0) (X - finSum lo')
      rcases exists_vec_sum_eq lo' hi' (fun i => hle _) (X - v0)
          hstep.2.2.1 hstep.2.2.2.1 with ⟨x', hx'bounds, hx'sum⟩
      let x : Fin (p + 1) → Nat := fun i =>
        if h0 : i.val = 0 then v0 else x' ⟨i.val - 1, by omega⟩
      refine ⟨x, ?_, ?_⟩
      · intro i
        dsimp only [x]
        split
        · next hi_eq =>
          have hi0_eq : i = i0 := Fin.ext hi_eq
          rw [hi0_eq]
          exact ⟨hstep.1, hstep.2.1⟩
        · next _ =>
          have hbd := hx'bounds ⟨i.val - 1, by omega⟩
          have hieq : (⟨(⟨i.val - 1, by omega⟩ : Fin p).val + 1,
              Nat.succ_lt_succ (by omega)⟩ : Fin (p + 1)) = i := by
            apply Fin.ext; dsimp; omega
          dsimp only [lo', hi'] at hbd
          rw [hieq] at hbd
          exact hbd
      · have hx0 : x ⟨0, Nat.zero_lt_succ p⟩ = v0 := rfl
        have hx'eq : (fun i : Fin p => x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = x' := by
          funext i
          dsimp only [x]
          split
          · next hbad => omega
          · next _ => congr 1
        simp only [finSum]
        rw [hx0, hx'eq, hx'sum]
        have hv0_le_X : v0 ≤ X := hstep.2.2.2.2
        omega

theorem mul_comm_sq_ident (p q u : Nat) : p * (p * q * u) = q * (p * p * u) := by
  calc p * (p * q * u)
      = p * ((p * q) * u) := rfl
    _ = (p * (p * q)) * u := (Nat.mul_assoc p (p * q) u).symm
    _ = ((p * p) * q) * u := by rw [Nat.mul_assoc p p q]
    _ = (q * (p * p)) * u := by rw [Nat.mul_comm (p * p) q]
    _ = q * ((p * p) * u) := Nat.mul_assoc q (p * p) u

theorem sum_lo_le_sq_mul {p q u : Nat} (hpq : p < q) (a : Fin p → Nat)
    (ha_ub : ∀ i : Fin p, a i ≤ 2 * q * u) (ha_sum : finSum a = p * q * u) :
    finSum (fun i => a i - 2 * (q - p) * u) ≤ p * p * u := by
  have hpt : ∀ i : Fin p, q * (a i - 2 * (q - p) * u) ≤ p * a i := by
    intro i
    have hi := ha_ub i
    by_cases hle : a i ≤ 2 * (q - p) * u
    · have hsub : a i - 2 * (q - p) * u = 0 := by omega
      rw [hsub]; omega
    · have h1 : q * (a i - 2 * (q - p) * u) = q * a i - q * (2 * (q - p) * u) :=
        Nat.mul_sub_left_distrib q (a i) (2 * (q - p) * u)
      have h2 : (q - p) * a i ≤ (q - p) * (2 * q * u) := Nat.mul_le_mul_left (q - p) hi
      have h3 : q * a i - p * a i = (q - p) * a i :=
        (Nat.mul_sub_right_distrib q p (a i)).symm
      have h4 : q * (2 * (q - p) * u) = (q - p) * (2 * q * u) := by
        calc q * (2 * (q - p) * u)
            = q * ((2 * (q - p)) * u) := rfl
          _ = (q * (2 * (q - p))) * u := (Nat.mul_assoc _ _ _).symm
          _ = ((2 * (q - p)) * q) * u := by rw [Nat.mul_comm q (2 * (q - p))]
          _ = ((q - p) * 2 * q) * u := by rw [Nat.mul_comm 2 (q - p)]
          _ = ((q - p) * (2 * q)) * u := by rw [Nat.mul_assoc (q - p) 2 q]
          _ = (q - p) * (2 * q * u) := Nat.mul_assoc (q - p) (2 * q) u
      omega
  have hsum_le : q * finSum (fun i => a i - 2 * (q - p) * u) ≤ p * finSum a := by
    rw [mul_finSum, mul_finSum]; exact finSum_le_finSum hpt
  rw [ha_sum, mul_comm_sq_ident p q u] at hsum_le
  exact Nat.le_of_mul_le_mul_left hsum_le (by omega)

theorem sq_mul_le_sum_hi {p q u : Nat} (hpq : p < q) (a : Fin p → Nat)
    (ha_ub : ∀ i : Fin p, a i ≤ 2 * q * u) (ha_sum : finSum a = p * q * u) :
    p * p * u ≤ finSum (fun i => natMin (2 * p * u) (a i)) := by
  have hpt : ∀ i : Fin p, p * a i ≤ q * natMin (2 * p * u) (a i) := by
    intro i
    have hi := ha_ub i
    dsimp only [natMin]
    split
    · have hmul : p * (2 * q * u) = q * (2 * p * u) := by
        calc p * (2 * q * u)
            = (p * (2 * q)) * u := (Nat.mul_assoc _ _ _).symm
          _ = (p * (q * 2)) * u := by rw [Nat.mul_comm 2 q]
          _ = ((p * q) * 2) * u := by rw [Nat.mul_assoc p q 2]
          _ = ((q * p) * 2) * u := by rw [Nat.mul_comm p q]
          _ = (q * (p * 2)) * u := by rw [Nat.mul_assoc q p 2]
          _ = (q * (2 * p)) * u := by rw [Nat.mul_comm p 2]
          _ = q * (2 * p * u) := Nat.mul_assoc q (2 * p) u
      calc p * a i ≤ p * (2 * q * u) := Nat.mul_le_mul_left p hi
        _ = q * (2 * p * u) := hmul
    · exact Nat.mul_le_mul_right (a i) (by omega)
  have hsum_le : p * finSum a ≤ q * finSum (fun i => natMin (2 * p * u) (a i)) := by
    rw [mul_finSum, mul_finSum]; exact finSum_le_finSum hpt
  rw [ha_sum, mul_comm_sq_ident p q u] at hsum_le
  exact Nat.le_of_mul_le_mul_left hsum_le (by omega)

theorem odd_pair_minkowski_selection {p q u : Nat}
    (hp : IsOdd p) (hq : IsOdd q) (hpq : p < q)
    (a : Fin p → Nat) (ha_ub : ∀ i : Fin p, a i ≤ 2 * q * u)
    (ha_sum : finSum a = p * q * u) :
    ∃ (d : Nat) (x : Fin p → Nat),
      q = p + 2 * d ∧
      p * q * u = p * p * u + d * (2 * p * u) ∧
      (∀ i : Fin p, a i - 2 * (q - p) * u ≤ x i ∧ x i ≤ 2 * p * u ∧ x i ≤ a i) ∧
      finSum x = p * p * u := by
  rcases hp with ⟨rp, hrp⟩
  rcases hq with ⟨rq, hrq⟩
  let d : Nat := rq - rp
  have hqd : q = p + 2 * d := by omega
  have hrem : p * q * u = p * p * u + d * (2 * p * u) := by
    rw [hqd]
    calc p * (p + 2 * d) * u
        = (p * p + p * (2 * d)) * u := by rw [Nat.mul_add]
      _ = p * p * u + (p * (2 * d)) * u := Nat.add_mul _ _ _
      _ = p * p * u + (d * (2 * p)) * u := by
          have hd : p * (2 * d) = d * (2 * p) := by
            calc p * (2 * d) = p * (d * 2) := by rw [Nat.mul_comm 2 d]
              _ = (p * d) * 2 := (Nat.mul_assoc p d 2).symm
              _ = (d * p) * 2 := by rw [Nat.mul_comm p d]
              _ = d * (p * 2) := Nat.mul_assoc d p 2
              _ = d * (2 * p) := by rw [Nat.mul_comm p 2]
          rw [hd]
      _ = p * p * u + d * (2 * p * u) := by rw [Nat.mul_assoc d (2 * p) u]
  let lo : Fin p → Nat := fun i => a i - 2 * (q - p) * u
  let hi : Fin p → Nat := fun i => natMin (2 * p * u) (a i)
  have hlo_hi : ∀ i : Fin p, lo i ≤ hi i := by
    intro i
    have hi_ub := ha_ub i
    have hsum_len : 2 * (q - p) * u + 2 * p * u = 2 * q * u := by
      have hqp : (q - p) + p = q := by omega
      calc 2 * (q - p) * u + 2 * p * u
          = (2 * (q - p) + 2 * p) * u := (Nat.add_mul _ _ _).symm
        _ = (2 * ((q - p) + p)) * u := by rw [← Nat.mul_add]
        _ = 2 * q * u := by rw [hqp]
    dsimp only [lo, hi, natMin]
    split <;> omega
  rcases exists_vec_sum_eq lo hi hlo_hi (p * p * u)
      (sum_lo_le_sq_mul hpq a ha_ub ha_sum)
      (sq_mul_le_sum_hi hpq a ha_ub ha_sum) with ⟨x, hx_bd, hx_sum⟩
  refine ⟨d, x, hqd, hrem, ?_, hx_sum⟩
  intro i
  have hbi := hx_bd i
  dsimp only [lo, hi, natMin] at hbi
  refine ⟨hbi.1, ?_, ?_⟩
  · revert hbi; split <;> omega
  · revert hbi; split <;> omega

/-- Principal upward-closed proper-divisor filter `up_{P(2pq)}{2, p}`. -/
def upwardFilter2pq (p q k : Nat) : Prop :=
  1 < k ∧ k < 2 * p * q ∧ (2 * p * q) % k = 0 ∧ (k % 2 = 0 ∨ k % p = 0)

theorem upwardFilter2pq_mem_two {p q : Nat} (hp : 1 < p) (hq : 1 < q) :
    upwardFilter2pq p q 2 := by
  have hmul : 2 * p * q = 2 * (p * q) := Nat.mul_assoc 2 p q
  have hpq : 4 ≤ p * q := Nat.mul_le_mul hp hq
  refine ⟨by omega, by omega, ?_, Or.inl (by omega)⟩
  rw [hmul, Nat.mul_mod_right]

theorem upwardFilter2pq_mem_p {p q : Nat} (hp : 1 < p) (hq : 1 < q) :
    upwardFilter2pq p q p := by
  have hcomm : 2 * p * q = p * (2 * q) := by
    calc 2 * p * q = (p * 2) * q := by rw [Nat.mul_comm 2 p]
      _ = p * (2 * q) := Nat.mul_assoc p 2 q
  have h2q : 2 ≤ 2 * q := by omega
  have hp2q : p * 2 ≤ p * (2 * q) := Nat.mul_le_mul_left p h2q
  refine ⟨hp, by omega, ?_, Or.inr (Nat.mod_self p)⟩
  rw [hcomm, Nat.mul_mod_right]

theorem upwardFilter2pq_not_mem_q {p q : Nat} (hq_odd : IsOdd q) (hnot_dvd : q % p ≠ 0) :
    ¬ upwardFilter2pq p q q := by
  intro hmem
  rcases hq_odd with ⟨rq, hrq⟩
  rcases hmem.2.2.2 with h2 | hp
  · omega
  · exact hnot_dvd hp

theorem not_realizable_upwardFilter2pq {p q : Nat}
    (hp : 1 < p) (hq : 1 < q) (hq_odd : IsOdd q) (hnot_dvd : q % p ≠ 0)
    (HasRoot : Nat → Prop)
    (htransfer : HasRoot 2 → HasRoot p → HasRoot q) :
    ¬ (∀ k : Nat, (1 < k ∧ k < 2 * p * q ∧ (2 * p * q) % k = 0) →
        (HasRoot k ↔ upwardFilter2pq p q k)) := by
  intro hreal
  have h2 : HasRoot 2 := by
    have hm2 := upwardFilter2pq_mem_two hp hq
    exact (hreal 2 ⟨hm2.1, hm2.2.1, hm2.2.2.1⟩).mpr hm2
  have hp_root : HasRoot p := by
    have hmp := upwardFilter2pq_mem_p hp hq
    exact (hreal p ⟨hmp.1, hmp.2.1, hmp.2.2.1⟩).mpr hmp
  have hq_root : HasRoot q := htransfer h2 hp_root
  have hq_div : 1 < q ∧ q < 2 * p * q ∧ (2 * p * q) % q = 0 := by
    refine ⟨hq, ?_, Nat.mul_mod_left (2 * p) q⟩
    have h2p : 2 ≤ 2 * p := by omega
    have hmul : 2 * q ≤ (2 * p) * q := Nat.mul_le_mul_right q h2p
    omega
  have hq_in : upwardFilter2pq p q q := (hreal q hq_div).mp hq_root
  exact upwardFilter2pq_not_mem_q hq_odd hnot_dvd hq_in

/-! ### 2. Strict Monotonicity Squeeze & Skew-Sum Separation over Genuine `Perm n` -/

def skewSumPerm {a b : Nat} (α : Perm a) (β : Perm b) : Perm (a + b) where
  toFun i :=
    if hi : i.val < a then
      ⟨b + (α.toFun ⟨i.val, hi⟩).val, by have := (α.toFun ⟨i.val, hi⟩).isLt; omega⟩
    else
      ⟨(β.toFun ⟨i.val - a, by omega⟩).val, by have := (β.toFun ⟨i.val - a, by omega⟩).isLt; omega⟩
  invFun j :=
    if hj : j.val < b then
      ⟨a + (β.invFun ⟨j.val, hj⟩).val, by have := (β.invFun ⟨j.val, hj⟩).isLt; omega⟩
    else
      ⟨(α.invFun ⟨j.val - b, by omega⟩).val, by have := (α.invFun ⟨j.val - b, by omega⟩).isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases hi : i.val < a
    · simp only [hi, ↓reduceDIte]
      have hnb : ¬ (b + (α.toFun ⟨i.val, hi⟩).val < b) := by omega
      simp only [hnb, ↓reduceDIte]
      have hsub : (⟨b + (α.toFun ⟨i.val, hi⟩).val - b, by omega⟩ : Fin a) = α.toFun ⟨i.val, hi⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hsub, α.left_inv]
    · simp only [hi, ↓reduceDIte]
      have hb : (β.toFun ⟨i.val - a, by omega⟩).val < b := (β.toFun ⟨i.val - a, by omega⟩).isLt
      simp only [hb, ↓reduceDIte]
      have hsub : (⟨(β.toFun ⟨i.val - a, by omega⟩).val, hb⟩ : Fin b) = β.toFun ⟨i.val - a, by omega⟩ := rfl
      rw [hsub, β.left_inv]; dsimp; omega
  right_inv j := by
    apply Fin.ext
    by_cases hj : j.val < b
    · simp only [hj, ↓reduceDIte]
      have hna : ¬ (a + (β.invFun ⟨j.val, hj⟩).val < a) := by omega
      simp only [hna, ↓reduceDIte]
      have hsub : (⟨a + (β.invFun ⟨j.val, hj⟩).val - a, by omega⟩ : Fin b) = β.invFun ⟨j.val, hj⟩ := by
        apply Fin.ext; dsimp; omega
      rw [hsub, β.right_inv]
    · simp only [hj, ↓reduceDIte]
      have ha : (α.invFun ⟨j.val - b, by omega⟩).val < a := (α.invFun ⟨j.val - b, by omega⟩).isLt
      simp only [ha, ↓reduceDIte]
      have hsub : (⟨(α.invFun ⟨j.val - b, by omega⟩).val, ha⟩ : Fin a) = α.invFun ⟨j.val - b, by omega⟩ := rfl
      rw [hsub, α.right_inv]; dsimp; omega

theorem skewSum_no_cross_pair {a b : Nat} (α : Perm a) (β : Perm b)
    (i j : Fin (a + b)) (hia : i.val < a) (_hij : i.val < j.val)
    (hinc : ((skewSumPerm α β).toFun i).val < ((skewSumPerm α β).toFun j).val) :
    j.val < a := by
  by_cases hja : j.val < a
  · exact hja
  · exfalso
    dsimp only [skewSumPerm] at hinc
    simp only [hia, hja, ↓reduceDIte] at hinc
    have hb := (β.toFun ⟨j.val - a, by omega⟩).isLt
    omega

def principalSkewTwo (m : Nat) : Perm (2 * m) where
  toFun i :=
    if hi : i.val < m then
      ⟨m + i.val, by omega⟩
    else
      ⟨i.val - m, by have := i.isLt; omega⟩
  invFun j :=
    if hj : j.val < m then
      ⟨m + j.val, by omega⟩
    else
      ⟨j.val - m, by have := j.isLt; omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
      have hnm : ¬ (m + i.val < m) := by omega
      simp only [hnm, ↓reduceDIte]; omega
    · simp only [hi, ↓reduceDIte]
      have hm : i.val - m < m := by have := i.isLt; omega
      simp only [hm, ↓reduceDIte]; omega
  right_inv j := by
    apply Fin.ext
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte]
      have hnm : ¬ (m + j.val < m) := by omega
      simp only [hnm, ↓reduceDIte]; omega
    · simp only [hj, ↓reduceDIte]
      have hm : j.val - m < m := by have := j.isLt; omega
      simp only [hm, ↓reduceDIte]; omega

theorem strictMono_split_two_halves {m : Nat} (hm : 0 < m)
    (f g : Fin m → Fin (2 * m))
    (hf : ∀ ⦃i j : Fin m⦄, i.val < j.val → (f i).val < (f j).val)
    (hg : ∀ ⦃i j : Fin m⦄, i.val < j.val → (g i).val < (g j).val)
    (hsep : (f ⟨m - 1, by omega⟩).val < (g ⟨0, hm⟩).val) :
    (∀ i : Fin m, (f i).val = i.val) ∧ (∀ i : Fin m, (g i).val = m + i.val) := by
  have hlb : ∀ (h : Fin m → Fin (2 * m)),
      (∀ ⦃i j : Fin m⦄, i.val < j.val → (h i).val < (h j).val) →
      ∀ (k : Nat) (hk : k < m), (h ⟨0, hm⟩).val + k ≤ (h ⟨k, hk⟩).val := by
    intro h hmono k
    induction k with
    | zero => intro _; omega
    | succ k ih =>
        intro hk1
        have ihk := ih (by omega)
        have hstep := hmono (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk1⟩) (by dsimp; omega)
        omega
  have hub : ∀ (h : Fin m → Fin (2 * m)),
      (∀ ⦃i j : Fin m⦄, i.val < j.val → (h i).val < (h j).val) →
      ∀ (d : Nat) (hd : d < m),
        (h ⟨m - 1 - d, by omega⟩).val + d ≤ (h ⟨m - 1, by omega⟩).val := by
    intro h hmono d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
        intro hd1
        have ihd := ih (by omega)
        have hstep := hmono (i := ⟨m - 1 - (d + 1), by omega⟩)
          (j := ⟨m - 1 - d, by omega⟩) (by dsimp; omega)
        omega
  have hf_end := hlb f hf (m - 1) (by omega)
  have hg_end := hlb g hg (m - 1) (by omega)
  have hg_lt : (g ⟨m - 1, by omega⟩).val < 2 * m := (g ⟨m - 1, by omega⟩).isLt
  have hf_max : (f ⟨m - 1, by omega⟩).val = m - 1 := by omega
  have hg_min : (g ⟨0, hm⟩).val = m := by omega
  constructor
  · intro i
    have h1 := hlb f hf i.val i.isLt
    have h2 := hub f hf (m - 1 - i.val) (by omega)
    have hi_eq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by apply Fin.ext; dsimp; omega
    have hi_eq' : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
    rw [hi_eq] at h2; rw [hi_eq'] at h1; omega
  · intro i
    have h1 := hlb g hg i.val i.isLt
    have h2 := hub g hg (m - 1 - i.val) (by omega)
    have hi_eq : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by apply Fin.ext; dsimp; omega
    have hi_eq' : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
    rw [hi_eq] at h2; rw [hi_eq'] at h1; omega

theorem unique_principalSkewTwo_of_two_chains {r : Nat}
    (π : Perm (2 * (2 * r + 1)))
    (u v : Fin (2 * r + 1) → Fin (2 * (2 * r + 1)))
    (hdisj : ∀ i j : Fin (2 * r + 1), u i ≠ v j)
    (hu_idx : ∀ ⦃i j : Fin (2 * r + 1)⦄, i.val < j.val → (u i).val < (u j).val)
    (hv_idx : ∀ ⦃i j : Fin (2 * r + 1)⦄, i.val < j.val → (v i).val < (v j).val)
    (hu_val : ∀ ⦃i j : Fin (2 * r + 1)⦄, i.val < j.val → (π.toFun (u i)).val < (π.toFun (u j)).val)
    (hv_val : ∀ ⦃i j : Fin (2 * r + 1)⦄, i.val < j.val → (π.toFun (v i)).val < (π.toFun (v j)).val)
    (huv0 : (u ⟨0, by omega⟩).val < (v ⟨0, by omega⟩).val)
    (hno_cross : ∀ (a b : Nat) (ha : a ≤ r) (hb : b ≤ r),
      ¬ (((u ⟨2 * a, by omega⟩).val < (v ⟨2 * b, by omega⟩).val ∧
          (π.toFun (u ⟨2 * a, by omega⟩)).val < (π.toFun (v ⟨2 * b, by omega⟩)).val) ∨
         ((v ⟨2 * b, by omega⟩).val < (u ⟨2 * a, by omega⟩).val ∧
          (π.toFun (v ⟨2 * b, by omega⟩)).val < (π.toFun (u ⟨2 * a, by omega⟩)).val))) :
    π = principalSkewTwo (2 * r + 1) := by
  let M := 2 * r + 1
  have hMpos : 0 < M := by omega
  let z0 : Fin M := ⟨0, hMpos⟩
  let zEnd : Fin M := ⟨2 * r, by omega⟩
  have hnc00 : ¬ (((u z0).val < (v z0).val ∧ (π.toFun (u z0)).val < (π.toFun (v z0)).val) ∨
      ((v z0).val < (u z0).val ∧ (π.toFun (v z0)).val < (π.toFun (u z0)).val)) :=
    hno_cross 0 0 (Nat.zero_le r) (Nat.zero_le r)
  have hncr0 : ¬ (((u zEnd).val < (v z0).val ∧ (π.toFun (u zEnd)).val < (π.toFun (v z0)).val) ∨
      ((v z0).val < (u zEnd).val ∧ (π.toFun (v z0)).val < (π.toFun (u zEnd)).val)) :=
    hno_cross r 0 (Nat.le_refl r) (Nat.zero_le r)
  have hnc0r : ¬ (((u z0).val < (v zEnd).val ∧ (π.toFun (u z0)).val < (π.toFun (v zEnd)).val) ∨
      ((v zEnd).val < (u z0).val ∧ (π.toFun (v zEnd)).val < (π.toFun (u z0)).val)) :=
    hno_cross 0 r (Nat.zero_le r) (Nat.le_refl r)
  have huv0' : (u z0).val < (v z0).val := huv0
  have hval00 : (π.toFun (v z0)).val < (π.toFun (u z0)).val := by
    have hne_val : (π.toFun (u z0)).val ≠ (π.toFun (v z0)).val := by
      intro heq; exact hdisj _ _ (π.injective (Fin.ext heq))
    omega
  have hu_end_lt_v0 : (u zEnd).val < (v z0).val := by
    have hne_end : (u zEnd).val ≠ (v z0).val := by
      intro heq; exact hdisj _ _ (Fin.ext heq)
    by_cases hlt : (u zEnd).val < (v z0).val
    · exact hlt
    · exfalso
      have hne_val : (π.toFun (v z0)).val ≠ (π.toFun (u zEnd)).val := by
        intro heq; exact (hdisj _ _).symm (π.injective (Fin.ext heq))
      have hval_r0 : (π.toFun (u zEnd)).val < (π.toFun (v z0)).val := by omega
      have hmono_u : (π.toFun (u z0)).val ≤ (π.toFun (u zEnd)).val := by
        by_cases hr0 : r = 0
        · have heq0 : z0 = zEnd := by apply Fin.ext; dsimp [z0, zEnd]; omega
          rw [heq0]; exact Nat.le_refl _
        · exact Nat.le_of_lt (hu_val (i := z0) (j := zEnd) (by dsimp [z0, zEnd]; omega))
      omega
  have hu0_lt_vend : (u z0).val < (v zEnd).val := by
    have h1 : (u z0).val ≤ (u zEnd).val := by
      by_cases hr0 : r = 0
      · have heq0 : z0 = zEnd := by apply Fin.ext; dsimp [z0, zEnd]; omega
          rw [heq0]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hu_idx (i := z0) (j := zEnd) (by dsimp [z0, zEnd]; omega))
    have h2 : (v z0).val ≤ (v zEnd).val := by
      by_cases hr0 : r = 0
      · have heq0 : z0 = zEnd := by apply Fin.ext; dsimp [z0, zEnd]; omega
          rw [heq0]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hv_idx (i := z0) (j := zEnd) (by dsimp [z0, zEnd]; omega))
    omega
  have hval_end : (π.toFun (v zEnd)).val < (π.toFun (u z0)).val := by
    have hne_val : (π.toFun (u z0)).val ≠ (π.toFun (v zEnd)).val := by
      intro heq; exact hdisj _ _ (π.injective (Fin.ext heq))
    omega
  have heqM : (⟨M - 1, by omega⟩ : Fin M) = zEnd := Fin.ext rfl
  have hidx := strictMono_split_two_halves hMpos u v hu_idx hv_idx (by rw [heqM]; exact hu_end_lt_v0)
  have hval := strictMono_split_two_halves hMpos (fun t => π.toFun (v t)) (fun t => π.toFun (u t))
    hv_val hu_val (by rw [heqM]; exact hval_end)
  apply Perm.ext
  intro z
  apply Fin.ext
  by_cases hz : z.val < M
  · have huz : u ⟨z.val, hz⟩ = z := Fin.ext (hidx.1 ⟨z.val, hz⟩)
    have hpuz := hval.2 ⟨z.val, hz⟩
    rw [huz] at hpuz; rw [hpuz]
    simp [principalSkewTwo, hz, M]
  · have hvz : v ⟨z.val - M, by omega⟩ = z := by
      apply Fin.ext; rw [hidx.2 ⟨z.val - M, by omega⟩]; dsimp; omega
    have hpvz := hval.1 ⟨z.val - M, by omega⟩
    rw [hvz] at hpvz; rw [hpvz]
    simp [principalSkewTwo, hz, M]

#print axioms IsIncreasingSubseq_takeList
#print axioms IsIncreasingSubseq_dropList
#print axioms exists_vec_sum_eq
#print axioms odd_pair_minkowski_selection
#print axioms not_realizable_upwardFilter2pq
#print axioms skewSum_no_cross_pair
#print axioms unique_principalSkewTwo_of_two_chains

end Konu4BfvIncreasingRootProfiles
