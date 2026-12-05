/-
AlpLab IS-GUNDEM-02 Upstream FormalConjectures Proof Module 3/3 (2026-12-05)
Target upstream HEAD: google-deepmind/formal-conjectures @ 4cd9f908559b43f5c381bd90efdee87d94377ad2

WHAT THIS FILE PROVES (KANITLANANLAR):
1. `Erdos264.erdos_264.parts.i` (`FormalConjectures/ErdosProblems/264.lean`, blob d2d430b9ea2c):
   Kovac-Tao (2024) negative resolution of Erdos Problem 264(i): `(2 ^ .)` is NOT an irrationality
   sequence, proved via an explicit greedy shift selector `b_n in {1, 2, 3, 4, 5}` driven by
   `4*(x + 1)*(x + 2) - (2*x + 1)*(2*x + 5) = 3 > 0`.
2. `Erdos291.erdos_291.variants.steinerberger_generalization` (`FormalConjectures/ErdosProblems/291.lean`,
   blob f648eed4d389): For any prime `p <= n` with leading base-`p` digit `k = n / p ^ Nat.log p n`,
   `p | gcd(a_n, L_n)` iff `(p : Int)` divides the numerator of `sum_{i=1}^k (1 : Rat) / i`.
3. `Erdos291.erdos_291.parts.ii` (`FormalConjectures/ErdosProblems/291.lean`, blob f648eed4d389):
   `{ n : Nat | Nat.gcd (a n) (L n) > 1 }.Infinite`, proved via `n_m = 2 * 3 ^ (m + 1)` and `p = 3`.

WHAT THIS FILE DOES NOT PROVE (KANITLANMAYANLAR):
- Does NOT prove the open factorial conjecture `Erdos264.erdos_264.parts.ii` or the general
  Kovac-Tao asymptotic variants `ko_tao_neg` / `ko_tao_pos`.
- Does NOT prove the open coprimality conjecture `Erdos291.erdos_291.parts.i`, Shiu's heuristic
  density statements, or Wu-Yan's Schanuel-conditional upper-density theorem.
- Uses zero `sorry`, zero `decide` / `native_decide`, and zero proxy definitions.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section Erdos264Section

namespace Erdos264

open Filter

def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

noncomputable section

private def term (c : ℝ) (n : ℕ) : ℝ := ((2 : ℝ) ^ n + c)⁻¹

private def S (c : ℝ) (n : ℕ) : ℝ := ∑' k : ℕ, term c (n + k)

private lemma term_nonneg (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ term c n := by
  unfold term; positivity

private lemma term_le_geom (n k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    term c (n + k) ≤ (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
  unfold term
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + k) := by positivity
  have hle : (2 : ℝ) ^ (n + k) ≤ (2 : ℝ) ^ (n + k) + c := by linarith
  have hinv : ((2 : ℝ) ^ (n + k) + c)⁻¹ ≤ ((2 : ℝ) ^ (n + k))⁻¹ := inv_anti₀ hpos hle
  have heq : ((2 : ℝ) ^ (n + k))⁻¹ = (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ k := by
    rw [pow_add, mul_inv, ← inv_pow, ← inv_pow, one_div]
  linarith

private lemma summable_term (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : Summable (fun k ↦ term c (n + k)) :=
  Summable.of_nonneg_of_le (fun k ↦ term_nonneg (n + k) hc) (fun k ↦ term_le_geom n k hc)
    (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ n))

private lemma S_step (n : ℕ) {c : ℝ} (hc : 0 ≤ c) : S c n = term c n + S c (n + 1) := by
  unfold S
  rw [(summable_term n hc).tsum_eq_zero_add, Nat.add_zero]
  refine congrArg (term c n + ·) (tsum_congr fun k ↦ ?_)
  rw [Nat.add_assoc, Nat.add_comm 1 k]

private lemma S_upper (n : ℕ) : S 1 n ≤ 2 * (1 / 2 : ℝ) ^ n := by
  unfold S
  have hle := (summable_term n zero_le_one).tsum_le_tsum (fun k ↦ term_le_geom n k zero_le_one)
    (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ n))
  rw [tsum_mul_left, tsum_geometric_two] at hle
  linarith

private lemma gap_lb (n : ℕ) : 4 / ((2 ^ n + 1) * (2 ^ n + 5)) ≤ S 1 n - S 5 n := by
  rw [S_step n zero_le_one, S_step n (by positivity : (0 : ℝ) ≤ 5)]
  have hmono : S 5 (n + 1) ≤ S 1 (n + 1) := by
    unfold S
    refine (summable_term (n + 1) (by positivity)).tsum_le_tsum (fun k ↦ ?_)
      (summable_term (n + 1) zero_le_one)
    unfold term
    exact inv_anti₀ (by positivity) (by linarith)
  have hdiff : term 1 n - term 5 n = 4 / ((2 ^ n + 1) * (2 ^ n + 5)) := by
    unfold term
    have : (0 : ℝ) < 2 ^ n + 1 := by positivity
    have : (0 : ℝ) < 2 ^ n + 5 := by positivity
    field_simp
    ring
  linarith

private lemma overlap (n : ℕ) {j : ℝ} (hj : 1 ≤ j) :
    term j n + S 5 (n + 1) ≤ term (j + 1) n + S 1 (n + 1) := by
  have hg := gap_lb (n + 1)
  set x : ℝ := 2 ^ n
  have hx : 0 < x := by positivity
  rw [show (2 : ℝ) ^ (n + 1) = 2 * x by rw [pow_succ]; ring] at hg
  have ha : term j n - term (j + 1) n = ((x + j) * (x + j + 1))⁻¹ := by
    simp only [term]
    have : 0 < x + j := by linarith
    have : 0 < x + (j + 1) := by linarith
    field_simp; ring
  have hb : ((x + j) * (x + j + 1))⁻¹ ≤ ((x + 1) * (x + 2))⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith)
  have hc : ((x + 1) * (x + 2))⁻¹ ≤ 4 / ((2 * x + 1) * (2 * x + 5)) := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

private def pick (n : ℕ) (r : ℝ) : ℤ :=
  if r ≤ term 5 n + S 1 (n + 1) then 5
  else if r ≤ term 4 n + S 1 (n + 1) then 4
  else if r ≤ term 3 n + S 1 (n + 1) then 3
  else if r ≤ term 2 n + S 1 (n + 1) then 2
  else 1

private lemma pick_mem (n : ℕ) (r : ℝ) : 1 ≤ pick n r ∧ pick n r ≤ 5 := by
  unfold pick; split_ifs <;> omega

private lemma pick_step (n : ℕ) {r : ℝ} (hL : S 5 n ≤ r) (hU : r ≤ S 1 n) :
    S 5 (n + 1) ≤ r - term (pick n r) n ∧ r - term (pick n r) n ≤ S 1 (n + 1) := by
  have h5 := S_step n (c := 5) (by positivity)
  have h1 := S_step n zero_le_one
  have o4 := overlap n (j := 4) (by norm_num)
  have o3 := overlap n (j := 3) (by norm_num)
  have o2 := overlap n (j := 2) (by norm_num)
  have o1 := overlap n (j := 1) le_rfl
  norm_num only at o4 o3 o2 o1
  unfold pick
  split_ifs <;> push_cast <;> constructor <;> linarith

private def rem (q : ℚ) : ℕ → ℝ
  | 0 => q
  | n + 1 => rem q n - term (pick n (rem q n)) n

private lemma rem_bounds (q : ℚ) (hL : S 5 0 ≤ q) (hU : (q : ℝ) ≤ S 1 0) :
    ∀ n, S 5 n ≤ rem q n ∧ rem q n ≤ S 1 n
  | 0 => ⟨hL, hU⟩
  | n + 1 => pick_step n (rem_bounds q hL hU n).1 (rem_bounds q hL hU n).2

private lemma sum_eq_sub (q : ℚ) : ∀ N,
    (∑ k ∈ Finset.range N, (1 : ℝ) / (((2 ^ k : ℕ) : ℤ) + pick k (rem q k))) = q - rem q N
  | 0 => by simp [rem]
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_eq_sub q N, rem, term, one_div]
    push_cast; ring

theorem erdos_264.parts.i : ¬IsIrrationalitySequence (2 ^ ·) := by
  intro hSeq
  have h0 : S 5 0 < S 1 0 := by
    have := gap_lb 0
    linarith [show (0 : ℝ) < 4 / ((2 ^ 0 + 1) * (2 ^ 0 + 5)) by positivity]
  obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn h0
  let b : ℕ → ℤ := fun n ↦ pick n (rem q n)
  have hbA : BddAbove (Set.range b) := ⟨5, by rintro _ ⟨n, rfl⟩; exact (pick_mem n _).2⟩
  have hbB : BddBelow (Set.range b) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (pick_mem n _).1⟩
  have hab0 : 0 ∉ Set.range (fun n ↦ ((2 ^ n : ℕ) : ℤ) + b n) := by
    rintro ⟨n, hn⟩; dsimp only at hn
    linarith [(pick_mem n (rem q n)).1, show (0 : ℤ) ≤ (2 ^ n : ℕ) by positivity]
  have hb0 : 0 ∉ Set.range b := by
    rintro ⟨n, hn⟩; linarith [(pick_mem n (rem q n)).1]
  have hirr := hSeq b hbA hbB hab0 hb0
  have hrem0 : Tendsto (rem q) atTop (nhds 0) := by
    have htop : Tendsto (fun n ↦ 2 * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun n ↦ (tsum_nonneg fun _ ↦ by rw [term]; positivity).trans
        (rem_bounds q hqL.le hqU.le n).1)
      (fun n ↦ (rem_bounds q hqL.le hqU.le n).2.trans (S_upper n))
  have hsum : HasSum (fun n ↦ (1 : ℝ) / (((2 ^ n : ℕ) : ℤ) + b n)) q := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · exact (by simpa using tendsto_const_nhds.sub hrem0 :
          Tendsto (fun N ↦ (q : ℝ) - rem q N) atTop (nhds q)).congr
        fun N ↦ (sum_eq_sub q N).symm
    · intro n
      have hb1 : (1 : ℝ) ≤ b n := by exact_mod_cast (pick_mem n (rem q n)).1
      have hpos : (0 : ℝ) ≤ 2 ^ n := by positivity
      exact one_div_nonneg.mpr (by push_cast; linarith)
  exact hirr ⟨q, hsum.tsum_eq.symm⟩

end

end Erdos264

end Erdos264Section

section Erdos291Section

open Nat Finset Set Filter

namespace Erdos291

def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun x ↦ x)

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, L n / k

private lemma exists_pow_mul_not_dvd {p : ℕ} (hp : 2 ≤ p) :
    ∀ m : ℕ, 1 ≤ m → ∃ j u : ℕ, m = p ^ j * u ∧ ¬ p ∣ u := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm1
    by_cases hd : p ∣ m
    · obtain ⟨m', rfl⟩ := hd
      have hm'1 : 1 ≤ m' := by
        by_contra h0
        have : m' = 0 := by omega
        subst this; simp at hm1
      have hm'_lt : m' < p * m' := by nlinarith
      obtain ⟨j, u, hmu, hnu⟩ := ih m' hm'_lt hm'1
      exact ⟨j + 1, u, by rw [hmu, pow_succ]; ring, hnu⟩
    · exact ⟨0, m, by simp, hd⟩

private lemma prime_not_dvd_prod {α : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, ¬ p ∣ f x) :
    ¬ p ∣ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp [hp.not_dvd_one]
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    intro hd
    rcases hp.dvd_mul.mp hd with h1 | h2
    · exact hf x (Finset.mem_insert_self x t) h1
    · exact ih (fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)) h2

private lemma L_decomp {n p : ℕ} (hp : p.Prime) (hpn : p ≤ n) :
    ∃ M : ℕ, L n = p ^ Nat.log p n * M ∧ 0 < M ∧ ¬ p ∣ M := by
  classical
  set e := Nat.log p n
  have hp1 : 1 < p := hp.one_lt
  have hp2 : 2 ≤ p := hp.two_le
  have hn0 : n ≠ 0 := by omega
  have hpe_le : p ^ e ≤ n := Nat.pow_log_le_self p hn0
  have hn_lt : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp1 n
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
  have hex : ∀ m ∈ Finset.Icc 1 n, ∃ u : ℕ, ¬ p ∣ u ∧ m ∣ p ^ e * u := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨j, u, hm_eq, hnu⟩ := exists_pow_mul_not_dvd hp2 m hm.1
    have hu_pos : 1 ≤ u := by
      by_contra h0
      have : u = 0 := by omega
      subst this; simp at hm_eq; omega
    have hj_le : j ≤ e := by
      by_contra hj_gt
      have hpow : p ^ (e + 1) ≤ p ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have hle : p ^ j ≤ p ^ j * u := Nat.le_mul_of_pos_right _ hu_pos
      omega
    exact ⟨u, hnu, hm_eq ▸ mul_dvd_mul_right (Nat.pow_dvd_pow p hj_le) u⟩
  let uFn : ℕ → ℕ := fun m ↦ if hm : m ∈ Finset.Icc 1 n then Classical.choose (hex m hm) else 1
  set U := ∏ m ∈ Finset.Icc 1 n, uFn m
  have huFn_eq : ∀ m (hm : m ∈ Finset.Icc 1 n), uFn m = Classical.choose (hex m hm) := by
    intro m hm
    dsimp only [uFn]
    exact dite_eq_left_of_eq_true (eq_true hm)
  have hnU : ¬ p ∣ U := by
    refine prime_not_dvd_prod hp _ _ fun m hm ↦ ?_
    rw [huFn_eq m hm]
    exact (Classical.choose_spec (hex m hm)).1
  have hL_dvd : L n ∣ p ^ e * U := by
    unfold L
    refine Finset.lcm_dvd fun m hm ↦ ?_
    have hspec := (Classical.choose_spec (hex m hm)).2
    have hu_dvd : uFn m ∣ U := Finset.dvd_prod_of_mem uFn hm
    have hmu : m ∣ p ^ e * uFn m := by rw [huFn_eq m hm]; exact hspec
    exact dvd_trans hmu (mul_dvd_mul_left (p ^ e) hu_dvd)
  have hpe_mem : p ^ e ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hpe_pos, hpe_le⟩
  have hpe_dvd : p ^ e ∣ L n := Finset.dvd_lcm hpe_mem
  obtain ⟨M, hLM⟩ := hpe_dvd
  have hM_dvd_U : M ∣ U := by
    rw [hLM] at hL_dvd
    exact (mul_dvd_mul_iff_left (by omega)).mp hL_dvd
  have hnM : ¬ p ∣ M := fun hd ↦ hnU (dvd_trans hd hM_dvd_U)
  have hM_pos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    subst this
    exact hnM (dvd_zero p)
  exact ⟨M, hLM, hM_pos, hnM⟩

private lemma rat_harmonic_clearing {k X : ℕ} (hX : ∀ i ∈ Finset.Icc 1 k, i ∣ X) :
    let H : ℚ := ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i
    X * H.num.natAbs = (∑ i ∈ Finset.Icc 1 k, X / i) * H.den := by
  intro H
  set S_X : ℕ := ∑ i ∈ Finset.Icc 1 k, X / i
  have hq : (X : ℚ) * H = (S_X : ℚ) := by
    dsimp [H, S_X]
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_ne : (i : ℚ) ≠ 0 := by positivity
    have hmul : i * (X / i) = X := Nat.mul_div_cancel' (hX i hi)
    have hq_mul : (i : ℚ) * ((X / i : ℕ) : ℚ) = (X : ℚ) := by exact_mod_cast hmul
    rw [← hq_mul]
    field_simp
  have hden_ne : (H.den : ℚ) ≠ 0 := by exact_mod_cast H.den_ne_zero
  have hq2 : (X : ℚ) * (H * (H.den : ℚ)) = (S_X : ℚ) * (H.den : ℚ) := by
    rw [← mul_assoc, hq]
  have hnum : H * (H.den : ℚ) = (H.num : ℚ) := by
    nth_rw 1 [← H.num_div_den]
    exact div_mul_cancel₀ (H.num : ℚ) hden_ne
  rw [hnum] at hq2
  have hz : ((X : ℤ) * H.num : ℤ) = ((S_X * H.den : ℕ) : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact hq2
  have habs := congrArg Int.natAbs hz
  simpa [Int.natAbs_mul] using habs

theorem erdos_291.variants.steinerberger_generalization (n p : ℕ) (hp : p.Prime) (hpn : p ≤ n) :
    let k := n / p ^ Nat.log p n;
    p ∣ Nat.gcd (a n) (L n) ↔ (p : ℤ) ∣ (∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i).num := by
  classical
  dsimp only
  set e := Nat.log p n
  set k := n / p ^ e
  set H : ℚ := ∑ i ∈ Finset.Icc 1 k, (1 : ℚ) / i
  have hp1 : 1 < p := hp.one_lt
  have hp2 : 2 ≤ p := hp.two_le
  have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (by omega)
  have hn_lt : n < p ^ (e + 1) := Nat.lt_pow_succ_log_self hp1 n
  have hp_mem : p ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hpn⟩
  have hp_dvd_L : p ∣ L n := Finset.dvd_lcm hp_mem
  have h_gcd_iff : p ∣ Nat.gcd (a n) (L n) ↔ p ∣ a n := by
    rw [Nat.dvd_gcd_iff, and_iff_left hp_dvd_L]
  obtain ⟨M, hLM, hM_pos, hnM⟩ := L_decomp hp hpn
  have ha_split : a n = (∑ m ∈ (Finset.Icc 1 n).filter (p ^ e ∣ ·), L n / m) +
      (∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ p ^ e ∣ m), L n / m) := by
    unfold a
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (p ^ e ∣ ·) (fun m ↦ L n / m)).symm
  have h_non_dvd : p ∣ ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ p ^ e ∣ m), L n / m := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    obtain ⟨hm_mem, hnot_pe⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm_mem
    obtain ⟨j, u, hm_eq, hnu⟩ := exists_pow_mul_not_dvd hp2 m hm1
    have hj_lt : j < e := by
      by_contra hge
      have hpow : p ^ e ∣ p ^ j := Nat.pow_dvd_pow p (by omega)
      exact hnot_pe (hm_eq ▸ dvd_mul_of_dvd_left hpow u)
    have hm_dvd_L : m ∣ L n := Finset.dvd_lcm hm_mem
    set q_m := L n / m
    have hmul : m * q_m = L n := Nat.mul_div_cancel' hm_dvd_L
    have hpe_split : p ^ e = p ^ j * (p * p ^ (e - j - 1)) := by
      rw [← _root_.pow_succ', ← pow_add]
      congr 1; omega
    rw [hm_eq, hLM, hpe_split] at hmul
    have hmul' : p ^ j * (u * q_m) = p ^ j * (p * (p ^ (e - j - 1) * M)) := by
      calc p ^ j * (u * q_m) = p ^ j * u * q_m := by ring
        _ = p ^ j * (p * p ^ (e - j - 1)) * M := hmul
        _ = p ^ j * (p * (p ^ (e - j - 1) * M)) := by ring
    have h_cancel := Nat.mul_left_cancel (Nat.pos_of_ne_zero (by positivity : p ^ j ≠ 0)) hmul'
    have hp_dvd_um : p ∣ u * q_m := ⟨p ^ (e - j - 1) * M, h_cancel⟩
    exact (hp.coprime_iff_not_dvd.mpr hnu).dvd_of_dvd_mul_left hp_dvd_um
  have h_mult_eq : (∑ m ∈ (Finset.Icc 1 n).filter (p ^ e ∣ ·), L n / m) =
      ∑ i ∈ Finset.Icc 1 k, M / i := by
    symm
    refine Finset.sum_bij (fun i _ ↦ i * p ^ e) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_left (p ^ e) i⟩
      calc i * p ^ e ≤ k * p ^ e := Nat.mul_le_mul_right (p ^ e) hi.2
        _ ≤ n := Nat.div_mul_le_self n (p ^ e)
    · intro i₁ _ i₂ _ heq
      exact Nat.mul_right_cancel hpe_pos heq
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmn⟩, ⟨i, rfl⟩⟩ := hm
      have hi1 : 1 ≤ i := by
        by_contra h0
        have : i = 0 := by omega
        subst this; simp at hm1
      have hik : i ≤ k := by
        dsimp [k]
        exact (Nat.le_div_iff_mul_le hpe_pos).mpr (by linarith)
      exact ⟨i, Finset.mem_Icc.mpr ⟨hi1, hik⟩, mul_comm i (p ^ e)⟩
    · intro i _
      rw [hLM, mul_comm (p ^ e) M]
      exact (Nat.mul_div_mul_right M i hpe_pos).symm
  set S_M := ∑ i ∈ Finset.Icc 1 k, M / i
  have ha_iff : p ∣ a n ↔ p ∣ S_M := by
    rw [ha_split, h_mult_eq]
    rcases h_non_dvd with ⟨c_non, hc_non⟩
    rw [hc_non]
    constructor
    · rintro ⟨c_tot, hc_tot⟩
      exact ⟨c_tot - c_non, by rw [Nat.mul_sub_left_distrib]; omega⟩
    · rintro ⟨c_sm, hc_sm⟩
      exact ⟨c_sm + c_non, by rw [hc_sm, mul_add]⟩
  have hk_lt_p : k < p := by
    dsimp [k]
    refine (Nat.div_lt_iff_lt_mul hpe_pos).mpr ?_
    have : p ^ (e + 1) = p * p ^ e := by rw [_root_.pow_succ']
    omega
  set K := ∏ i ∈ Finset.Icc 1 k, i
  have hnK : ¬ p ∣ K := by
    refine prime_not_dvd_prod hp _ _ fun i hi hd ↦ ?_
    rw [Finset.mem_Icc] at hi
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hK_eq := rat_harmonic_clearing (k := k) (X := K)
    (fun i hi ↦ Finset.dvd_prod_of_mem (fun x ↦ x) hi)
  dsimp only at hK_eq
  change K * H.num.natAbs = (∑ i ∈ Finset.Icc 1 k, K / i) * H.den at hK_eq
  have hn_den : ¬ p ∣ H.den := by
    intro hd_den
    have hd_lhs : p ∣ K * H.num.natAbs := by
      rw [hK_eq]
      exact dvd_mul_of_dvd_right hd_den _
    have hd_num : p ∣ H.num.natAbs :=
      (hp.coprime_iff_not_dvd.mpr hnK).dvd_of_dvd_mul_left hd_lhs
    have hd_gcd : p ∣ Nat.gcd H.num.natAbs H.den := Nat.dvd_gcd hd_num hd_den
    rw [H.reduced] at hd_gcd
    exact hp.not_dvd_one hd_gcd
  have hM_div : ∀ i ∈ Finset.Icc 1 k, i ∣ M := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hi_le : i * p ^ e ≤ n := by
      calc i * p ^ e ≤ k * p ^ e := Nat.mul_le_mul_right (p ^ e) hi.2
        _ ≤ n := Nat.div_mul_le_self n (p ^ e)
    have hm_mem : i * p ^ e ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by nlinarith, hi_le⟩
    have hdL : i * p ^ e ∣ L n := Finset.dvd_lcm hm_mem
    rw [hLM, mul_comm (p ^ e) M] at hdL
    exact (mul_dvd_mul_iff_right (by omega : p ^ e ≠ 0)).mp hdL
  have hM_eq := rat_harmonic_clearing hM_div
  dsimp only at hM_eq
  change M * H.num.natAbs = S_M * H.den at hM_eq
  have h_sm_iff : p ∣ S_M ↔ p ∣ H.num.natAbs := by
    constructor
    · intro hd_sm
      have hd_lhs : p ∣ M * H.num.natAbs := by
        rw [hM_eq]
        exact dvd_mul_of_dvd_left hd_sm H.den
      exact (hp.coprime_iff_not_dvd.mpr hnM).dvd_of_dvd_mul_left hd_lhs
    · intro hd_num
      have hd_rhs : p ∣ S_M * H.den := by
        rw [← hM_eq]
        exact dvd_mul_of_dvd_right hd_num M
      rw [mul_comm] at hd_rhs
      exact (hp.coprime_iff_not_dvd.mpr hn_den).dvd_of_dvd_mul_left hd_rhs
  have h_int_iff : p ∣ H.num.natAbs ↔ (p : ℤ) ∣ H.num := by
    rw [← Int.natCast_dvd]
  rw [h_gcd_iff, ha_iff, h_sm_iff, h_int_iff]

theorem erdos_291.parts.ii :
    { n : ℕ | Nat.gcd (a n) (L n) > 1 }.Infinite := by
  let f : ℕ → ℕ := fun m ↦ 2 * 3 ^ (m + 1)
  have hf_inj : Function.Injective f := by
    refine StrictMono.injective (fun m₁ m₂ hlt ↦ ?_)
    dsimp [f]
    have hpow : 3 ^ (m₁ + 1) < 3 ^ (m₂ + 1) :=
      Nat.pow_lt_pow_right (by norm_num) (Nat.add_lt_add_right hlt 1)
    omega
  refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hf_inj)
  rintro n ⟨m, rfl⟩
  change Nat.gcd (a (f m)) (L (f m)) > 1
  dsimp [f]
  set N := 2 * 3 ^ (m + 1)
  have h3N : 3 ≤ N := by
    dsimp [N]
    have : 3 ^ 1 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog : Nat.log 3 N = m + 1 := by
    refine le_antisymm ?_ ?_
    · refine Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) ?_)
      dsimp [N]
      rw [pow_succ]
      omega
    · refine Nat.le_log_of_pow_le (by norm_num) ?_
      dsimp [N]
      omega
  have hk2 : N / 3 ^ Nat.log 3 N = 2 := by
    rw [hlog]
    dsimp [N]
    exact Nat.mul_div_cancel 2 (by positivity)
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  set H2 : ℚ := ∑ i ∈ Finset.Icc (1 : ℕ) 2, (1 : ℚ) / (i : ℚ)
  have hclear := rat_harmonic_clearing (k := 2) (X := 2) (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl <;> omega)
  dsimp only at hclear
  change 2 * H2.num.natAbs = (∑ i ∈ Finset.Icc (1 : ℕ) 2, 2 / i) * H2.den at hclear
  have hsum3 : (∑ i ∈ Finset.Icc (1 : ℕ) 2, 2 / i) = 3 := by
    rw [hIcc]
    norm_num
  rw [hsum3] at hclear
  have h3_abs : 3 ∣ H2.num.natAbs := by
    have h3_mul : 3 ∣ 2 * H2.num.natAbs := ⟨H2.den, hclear⟩
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three |>.mpr (by omega)).dvd_of_dvd_mul_left h3_mul
  have h3_num : (3 : ℤ) ∣ H2.num := Int.natCast_dvd.mpr h3_abs
  have h3_dvd : 3 ∣ Nat.gcd (a N) (L N) := by
    have hst := erdos_291.variants.steinerberger_generalization N 3 Nat.prime_three h3N
    dsimp only at hst
    rw [hk2] at hst
    exact hst.mpr h3_num
  obtain ⟨M, hLM, hM_pos, _⟩ := L_decomp Nat.prime_three h3N
  have hL_pos : 0 < L N := by
    rw [hLM]
    exact Nat.mul_pos (by positivity) hM_pos
  have hgcd_pos : 0 < Nat.gcd (a N) (L N) := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_right hL_pos.ne')
  have hge3 : 3 ≤ Nat.gcd (a N) (L N) := Nat.le_of_dvd hgcd_pos h3_dvd
  show Nat.gcd (a N) (L N) > 1
  omega

end Erdos291

end Erdos291Section

#print axioms Erdos264.erdos_264.parts.i
#print axioms Erdos291.erdos_291.variants.steinerberger_generalization
#print axioms Erdos291.erdos_291.parts.ii
