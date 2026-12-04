import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Equidistribution

open scoped Topology

def IsAccumulationPoint (x : ℝ) (s : ℕ → ℝ) : Prop :=
  x ∈ closure (Set.range s \ {x})

private noncomputable def s32 (n : ℕ) : ℝ := Int.fract ((3 / 2 : ℝ) ^ n)

private lemma odd_three_pow_int (n : ℕ) : (3 : ℤ) ^ n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Int.mul_emod, ih]
    rfl

private lemma s32_injective : Function.Injective s32 := by
  intro n m hnm
  by_contra hne
  wlog hlt : m < n generalizing n m
  · exact this hnm.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) hne)
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 hnm
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have key : ((3 : ℤ) ^ n - 3 ^ m * 2 ^ (n - m) : ℤ) = z * 2 ^ n := by
    have : ((3 : ℝ) ^ n - 3 ^ m * 2 ^ (n - m)) = z * 2 ^ n := by
      have hm : (2 : ℝ) ^ n = 2 ^ m * 2 ^ (n - m) := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      have e1 : (3 / 2 : ℝ) ^ n * 2 ^ n = 3 ^ n := by
        rw [div_pow, div_mul_cancel₀ _ h2]
      have e2 : (3 / 2 : ℝ) ^ m * 2 ^ n = 3 ^ m * 2 ^ (n - m) := by
        rw [hm, ← mul_assoc, div_pow, div_mul_cancel₀ _ (by positivity)]
      rw [← e1, ← e2, ← sub_mul, hz]
    exact_mod_cast this
  have h2n : (2 : ℤ) ^ n % 2 = 0 := by
    obtain ⟨k1, hk1⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [hk1, pow_succ]; omega
  have h2nm : (2 : ℤ) ^ (n - m) % 2 = 0 := by
    obtain ⟨k2, hk2⟩ : ∃ k, n - m = k + 1 := ⟨n - m - 1, by omega⟩
    rw [hk2, pow_succ]; omega
  have hsum : (3 : ℤ) ^ n = z * (2 : ℤ) ^ n + (3 : ℤ) ^ m * (2 : ℤ) ^ (n - m) := by omega
  have heven : (3 : ℤ) ^ n % 2 = 0 := by
    rw [hsum, Int.add_emod, Int.mul_emod z, h2n, Int.mul_emod ((3 : ℤ) ^ m), h2nm]
    norm_num
  have hodd := odd_three_pow_int n
  omega

private lemma s32_mem_Icc (n : ℕ) : s32 n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma exists_Icc_subseq (f : ℕ → ℝ) (hf : ∀ k, f k ∈ Set.Icc (0 : ℝ) 1) :
    ∃ b ∈ Set.Icc (0 : ℝ) 1, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Filter.Tendsto (f ∘ φ) Filter.atTop (𝓝 b) := by
  have hle : Filter.map f Filter.atTop ≤ Filter.principal (Set.Icc (0 : ℝ) 1) :=
    Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall hf))
  obtain ⟨b, hb_mem, hb_cl⟩ := isCompact_Icc hle
  have hmc : MapClusterPt b Filter.atTop f := hb_cl
  obtain ⟨φ, hφ, htb⟩ := hmc.tendsto_subseq
  exact ⟨b, hb_mem, φ, hφ, htb⟩

private lemma acc_of_tendsto {x : ℝ} {u : ℕ → ℕ} (hu : StrictMono u)
    (ht : Filter.Tendsto (s32 ∘ u) Filter.atTop (𝓝 x)) : IsAccumulationPoint x s32 := by
  rw [IsAccumulationPoint, mem_closure_iff_nhds]
  intro U hU
  have hev : ∀ᶠ k in Filter.atTop, s32 (u k) ∈ U := ht hU
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  have hne_idx : u K ≠ u (K + 1) := (hu (Nat.lt_succ_self K)).ne
  have hne_val : s32 (u K) ≠ s32 (u (K + 1)) := fun h => hne_idx (s32_injective h)
  by_cases hxK : s32 (u K) = x
  · refine ⟨s32 (u (K + 1)), hK (K + 1) (Nat.le_succ K), ⟨u (K + 1), rfl⟩, ?_⟩
    intro h2
    exact hne_val (hxK.trans h2.symm)
  · exact ⟨s32 (u K), hK K le_rfl, ⟨u K, rfl⟩, hxK⟩

private lemma exists_subseq_of_acc {x : ℝ} (hx : IsAccumulationPoint x s32) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ Filter.Tendsto (s32 ∘ u) Filter.atTop (𝓝 x) := by
  refine MapClusterPt.tendsto_subseq (mapClusterPt_iff_frequently.2 fun U hU => ?_)
  rw [Filter.frequently_atTop]
  intro N
  by_contra hcon
  have hcon' : ∀ n ≥ N, s32 n ∉ U := by simpa using hcon
  have hV : U ∩ ⋂ n ∈ Finset.range N, {y | s32 n ≠ x → y ≠ s32 n} ∈ 𝓝 x := by
    refine Filter.inter_mem hU ((Filter.biInter_finset_mem _).2 fun n _ => ?_)
    by_cases h : s32 n = x
    · exact Filter.mem_of_superset Filter.univ_mem fun y _ h' => absurd h h'
    · exact Filter.mem_of_superset (isOpen_compl_singleton.mem_nhds (Ne.symm h))
        fun y hy _ => hy
  obtain ⟨y, ⟨hyU, hyI⟩, ⟨n, rfl⟩, hyx⟩ := mem_closure_iff_nhds.1 hx _ hV
  rw [Set.mem_iInter₂] at hyI
  rcases Nat.lt_or_ge n N with hn | hn
  · exact hyI n (Finset.mem_range.2 hn) hyx rfl
  · exact hcon' n hn hyU

private lemma step_rel_s32 (n : ℕ) :
    ∃ z ∈ ({-2, -1, 0, 1} : Finset ℤ), 2 * s32 (n + 1) - 3 * s32 n = (z : ℝ) := by
  let z : ℤ := 3 * ⌊(3 / 2 : ℝ) ^ n⌋ - 2 * ⌊(3 / 2 : ℝ) ^ (n + 1)⌋
  have heq : 2 * s32 (n + 1) - 3 * s32 n = (z : ℝ) := by
    simp only [s32, Int.fract, z, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, pow_succ]
    ring
  have h0a : 0 ≤ s32 (n + 1) := Int.fract_nonneg _
  have h1a : s32 (n + 1) < 1 := Int.fract_lt_one _
  have h0b : 0 ≤ s32 n := Int.fract_nonneg _
  have h1b : s32 n < 1 := Int.fract_lt_one _
  have hlo : (-3 : ℝ) < (z : ℝ) := by linarith
  have hhi : (z : ℝ) < 2 := by linarith
  have hzlo : (-3 : ℤ) < z := by exact_mod_cast hlo
  have hzhi : z < 2 := by exact_mod_cast hhi
  refine ⟨z, ?_, heq⟩
  have hcases : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hcases with h | h | h | h <;> simp [h]

private lemma exists_prev_acc {a : ℝ} (ha : IsAccumulationPoint a s32) :
    ∃ b, IsAccumulationPoint b s32 ∧ ∃ z : ℤ, 2 * a - 3 * b = (z : ℝ) := by
  obtain ⟨u, hu, htu⟩ := exists_subseq_of_acc ha
  let v : ℕ → ℕ := fun k => u (k + 1) - 1
  have hv_succ : ∀ k, v k + 1 = u (k + 1) := by
    intro k
    have h1 : k + 1 ≤ u (k + 1) := hu.id_le (k + 1)
    dsimp only [v]
    omega
  have hv_mono : StrictMono v := by
    intro i j hij
    have hij' : u (i + 1) < u (j + 1) := hu (Nat.add_lt_add_right hij 1)
    have h1 : i + 1 ≤ u (i + 1) := hu.id_le (i + 1)
    dsimp only [v]
    omega
  obtain ⟨b, _, φ, hφ, htb⟩ := exists_Icc_subseq (s32 ∘ v) (fun k => s32_mem_Icc (v k))
  have hb_acc : IsAccumulationPoint b s32 := acc_of_tendsto (hv_mono.comp hφ) htb
  have hφ_succ : StrictMono (fun k => φ k + 1) := fun i j hij => Nat.add_lt_add_right (hφ hij) 1
  have hta : Filter.Tendsto (fun k => s32 (v (φ k) + 1)) Filter.atTop (𝓝 a) := by
    have heq : (fun k => s32 (v (φ k) + 1)) = (s32 ∘ u) ∘ (fun k => φ k + 1) := by
      funext k; simp [Function.comp, hv_succ]
    rw [heq]
    exact htu.comp hφ_succ.tendsto_atTop
  have htg : Filter.Tendsto (fun k => 2 * s32 (v (φ k) + 1) - 3 * s32 (v (φ k)))
      Filter.atTop (𝓝 (2 * a - 3 * b)) :=
    (hta.const_mul 2).sub (htb.const_mul 3)
  let S4 : Set ℝ := (({-2, -1, 0, 1} : Finset ℤ) : Set ℤ).image (fun z : ℤ => (z : ℝ))
  have hS4_closed : IsClosed S4 :=
    ((Finset.finite_toSet _).image _).isClosed
  have hmem : 2 * a - 3 * b ∈ S4 :=
    hS4_closed.mem_of_tendsto htg (Filter.Eventually.of_forall fun k => by
      obtain ⟨z, hz, heq⟩ := step_rel_s32 (v (φ k))
      exact ⟨z, hz, heq.symm⟩)
  rcases hmem with ⟨z, _, hz⟩
  exact ⟨b, hb_acc, z, hz.symm⟩

private lemma eventually_near_acc {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop, ∃ a, IsAccumulationPoint a s32 ∧ |s32 n - a| < ε := by
  by_contra hnot
  have hfreq : ∃ᶠ n in Filter.atTop, ∀ a, IsAccumulationPoint a s32 → ε ≤ |s32 n - a| := by
    rw [Filter.not_eventually] at hnot
    refine hnot.mono fun n hn a ha => not_lt.mp fun hlt => hn ⟨a, ha, hlt⟩
  rw [Filter.frequently_atTop] at hfreq
  let step : ℕ → ℕ := fun m => Classical.choose (hfreq (m + 1))
  have hstep_ge : ∀ m, m + 1 ≤ step m := fun m => (Classical.choose_spec (hfreq (m + 1))).1
  have hstep_far : ∀ m a, IsAccumulationPoint a s32 → ε ≤ |s32 (step m) - a| := fun m =>
    (Classical.choose_spec (hfreq (m + 1))).2
  let w : ℕ → ℕ := fun k => Nat.rec (Classical.choose (hfreq 0)) (fun _ prev => step prev) k
  have hw_mono : StrictMono w :=
    strictMono_nat_of_lt_succ fun k => hstep_ge (w k)
  have hw_far : ∀ k a, IsAccumulationPoint a s32 → ε ≤ |s32 (w k) - a| := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ k => exact hstep_far (w k)
  obtain ⟨c, _, ψ, hψ, htc⟩ := exists_Icc_subseq (s32 ∘ w) (fun k => s32_mem_Icc (w k))
  have hc_acc : IsAccumulationPoint c s32 := acc_of_tendsto (hw_mono.comp hψ) htc
  have hdist_tend : Filter.Tendsto (fun k => |s32 (w (ψ k)) - c|) Filter.atTop (𝓝 0) := by
    simpa using (htc.sub (tendsto_const_nhds (x := c))).abs
  have hge : (0 : ℝ) ≥ ε :=
    ge_of_tendsto hdist_tend (Filter.Eventually.of_forall fun k => hw_far (ψ k) c hc_acc)
  linarith

private lemma lt_two_pow_nat (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega

private lemma finset_prod_pos_dvd {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ S, 0 < f x) :
    0 < (∏ x ∈ S, f x) ∧ ∀ x ∈ S, f x ∣ (∏ y ∈ S, f y) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : 0 < f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ x ∈ s, 0 < f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨ih_pos, ih_dvd⟩ := ih hs
    rw [Finset.prod_insert has]
    refine ⟨Nat.mul_pos ha ih_pos, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact dvd_mul_right (f x) _
    · exact dvd_mul_of_dvd_right (ih_dvd x hxs) (f a)

theorem isAccumulationPoint_three_halves_pow_infinite :
    {x | IsAccumulationPoint x (fun n => Int.fract <| (3 / 2 : ℝ)^n)}.Infinite := by
  change {x | IsAccumulationPoint x s32}.Infinite
  intro hfin
  classical
  let F : Finset ℝ := hfin.toFinset
  have h_rat : ∀ a ∈ F, ∃ q : ℕ, 0 < q ∧ ∃ z : ℤ, (q : ℝ) * a = (z : ℝ) := by
    intro a0 ha0
    let A := {x : ℝ // x ∈ F}
    let nxt : A → A := fun y =>
      let hy : IsAccumulationPoint y.1 s32 := hfin.mem_toFinset.mp y.2
      ⟨Classical.choose (exists_prev_acc hy),
        hfin.mem_toFinset.mpr (Classical.choose_spec (exists_prev_acc hy)).1⟩
    have hnxt : ∀ y : A, ∃ z : ℤ, 2 * (y : ℝ) - 3 * (nxt y : ℝ) = (z : ℝ) := fun y =>
      let hy : IsAccumulationPoint y.1 s32 := hfin.mem_toFinset.mp y.2
      (Classical.choose_spec (exists_prev_acc hy)).2
    have hiter : ∀ (m : ℕ) (y : A),
        ∃ Z : ℤ, (2 : ℝ) ^ m * (y : ℝ) - (3 : ℝ) ^ m * ((nxt^[m] y : A) : ℝ) = (Z : ℝ) := by
      intro m
      induction m with
      | zero => intro y; exact ⟨0, by simp⟩
      | succ m ih =>
        intro y
        obtain ⟨Z1, hZ1⟩ := ih y
        obtain ⟨Z2, hZ2⟩ := hnxt (nxt^[m] y)
        refine ⟨2 * Z1 + 3 ^ m * Z2, ?_⟩
        rw [Function.iterate_succ_apply']
        push_cast
        calc (2 : ℝ) ^ (m + 1) * (y : ℝ) - (3 : ℝ) ^ (m + 1) * ((nxt (nxt^[m] y) : A) : ℝ)
            = 2 * ((2 : ℝ) ^ m * (y : ℝ) - (3 : ℝ) ^ m * ((nxt^[m] y : A) : ℝ)) +
              (3 : ℝ) ^ m * (2 * ((nxt^[m] y : A) : ℝ) - 3 * ((nxt (nxt^[m] y) : A) : ℝ)) := by ring
          _ = 2 * (Z1 : ℝ) + (3 : ℝ) ^ m * (Z2 : ℝ) := by rw [hZ1, hZ2]
    let x0 : A := ⟨a0, ha0⟩
    have hcard_lt : F.card < (Finset.range (F.card + 1)).card := by simp
    have hmaps : ∀ k ∈ Finset.range (F.card + 1), ((nxt^[k] x0 : A) : ℝ) ∈ F := fun k _ =>
      (nxt^[k] x0).2
    obtain ⟨i, -, j, -, hij_ne, hij_val⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
    have hij_eq : nxt^[i] x0 = nxt^[j] x0 := Subtype.ext hij_val
    wlog hij : i < j generalizing i j
    · exact this j i hij_ne.symm hij_val.symm hij_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
    let d : ℕ := j - i
    have hd_pos : 0 < d := Nat.sub_pos_of_lt hij
    have h_loop : nxt^[d] (nxt^[i] x0) = nxt^[i] x0 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le, hij_eq]
    obtain ⟨Zd, hZd⟩ := hiter d (nxt^[i] x0)
    rw [h_loop] at hZd
    have h32_gt : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by norm_num) hd_pos.ne'
    let D1 : ℕ := 3 ^ d - 2 ^ d
    have hD1_pos : 0 < D1 := Nat.sub_pos_of_lt h32_gt
    have hD1_cast : (D1 : ℝ) * ((nxt^[i] x0 : A) : ℝ) = (-Zd : ℤ) := by
      have hcast : (D1 : ℝ) = (3 : ℝ) ^ d - (2 : ℝ) ^ d := by
        rw [Nat.cast_sub h32_gt.le, Nat.cast_pow, Nat.cast_pow]; norm_num
      rw [hcast, Int.cast_neg]
      linarith
    obtain ⟨Zi, hZi⟩ := hiter i x0
    refine ⟨2 ^ i * D1, Nat.mul_pos (by positivity) hD1_pos, (D1 : ℤ) * Zi + 3 ^ i * (-Zd), ?_⟩
    change ((2 ^ i * D1 : ℕ) : ℝ) * (x0 : ℝ) = _
    push_cast
    calc (2 : ℝ) ^ i * (D1 : ℝ) * (x0 : ℝ)
        = (D1 : ℝ) * ((2 : ℝ) ^ i * (x0 : ℝ) - (3 : ℝ) ^ i * ((nxt^[i] x0 : A) : ℝ)) +
          (3 : ℝ) ^ i * ((D1 : ℝ) * ((nxt^[i] x0 : A) : ℝ)) := by ring
      _ = (D1 : ℝ) * (Zi : ℝ) + (3 : ℝ) ^ i * ((-Zd : ℤ) : ℝ) := by rw [hZi, hD1_cast]
      _ = _ := by push_cast; ring
  let qFn : ℝ → ℕ := fun a => if ha : a ∈ F then Classical.choose (h_rat a ha) else 1
  have hq_pos : ∀ a ∈ F, 0 < qFn a := by
    intro a ha; simp only [qFn, ha, ↓reduceDIte]; exact (Classical.choose_spec (h_rat a ha)).1
  obtain ⟨hQ_pos, hQ_dvd⟩ := finset_prod_pos_dvd F qFn hq_pos
  let Q : ℕ := ∏ a ∈ F, qFn a
  have hQ_int : ∀ a, IsAccumulationPoint a s32 → ∃ z : ℤ, (Q : ℝ) * a = (z : ℝ) := by
    intro a ha_acc
    have ha : a ∈ F := hfin.mem_toFinset.mpr ha_acc
    let qa : ℕ := Classical.choose (h_rat a ha)
    have hqa_eq : qFn a = qa := by simp [qFn, ha, qa]
    obtain ⟨z, hz⟩ : ∃ z : ℤ, (qa : ℝ) * a = (z : ℝ) := (Classical.choose_spec (h_rat a ha)).2
    rcases hQ_dvd a ha with ⟨m, hm⟩
    refine ⟨(m : ℤ) * z, ?_⟩
    have hQR : (Q : ℝ) = (qa : ℝ) * (m : ℝ) := by
      change ((∏ y ∈ F, qFn y : ℕ) : ℝ) = _
      rw [hm, hqa_eq, Nat.cast_mul]
    calc (Q : ℝ) * a = (m : ℝ) * ((qa : ℝ) * a) := by rw [hQR]; ring
      _ = (m : ℝ) * (z : ℝ) := by rw [hz]
      _ = (((m : ℤ) * z : ℤ) : ℝ) := by push_cast; ring
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hev := eventually_near_acc (show (0 : ℝ) < 1 / (6 * (Q : ℝ)) by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have h_decomp : ∀ n ≥ N, ∃ M : ℤ, |(Q : ℝ) * (3 / 2 : ℝ) ^ n - (M : ℝ)| < 1 / 6 := by
    intro n hn
    obtain ⟨a, ha, hdist⟩ := hN n hn
    obtain ⟨za, hza⟩ := hQ_int a ha
    refine ⟨(Q : ℤ) * ⌊(3 / 2 : ℝ) ^ n⌋ + za, ?_⟩
    have heq : (Q : ℝ) * (3 / 2 : ℝ) ^ n - (((Q : ℤ) * ⌊(3 / 2 : ℝ) ^ n⌋ + za : ℤ) : ℝ) =
        (Q : ℝ) * (s32 n - a) := by
      have hs : s32 n = (3 / 2 : ℝ) ^ n - ⌊(3 / 2 : ℝ) ^ n⌋ := rfl
      rw [hs]
      push_cast
      calc (Q : ℝ) * (3 / 2 : ℝ) ^ n - ((Q : ℝ) * (⌊(3 / 2 : ℝ) ^ n⌋ : ℝ) + (za : ℝ))
          = (Q : ℝ) * (3 / 2 : ℝ) ^ n - (Q : ℝ) * (⌊(3 / 2 : ℝ) ^ n⌋ : ℝ) - ((Q : ℝ) * a) := by
              rw [hza]; ring
        _ = (Q : ℝ) * ((3 / 2 : ℝ) ^ n - (⌊(3 / 2 : ℝ) ^ n⌋ : ℝ) - a) := by ring
    rw [heq, abs_mul, abs_of_pos hQR_pos]
    have hlt := mul_lt_mul_of_pos_left hdist hQR_pos
    have hcancel : (Q : ℝ) * (1 / (6 * (Q : ℝ))) = 1 / 6 := by field_simp
    linarith
  let Mfn : ℕ → ℤ := fun k => Classical.choose (h_decomp (N + k) (Nat.le_add_right N k))
  have hM_err : ∀ k, |(Q : ℝ) * (3 / 2 : ℝ) ^ (N + k) - (Mfn k : ℝ)| < 1 / 6 := fun k =>
    (Classical.choose_spec (h_decomp (N + k) (Nat.le_add_right N k)))
  have hM_step : ∀ k, 2 * Mfn (k + 1) = 3 * Mfn k := by
    intro k
    have e0 := hM_err k
    have e1 := hM_err (k + 1)
    have hpow : (3 / 2 : ℝ) ^ (N + (k + 1)) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (N + k) := by
      rw [← Nat.add_assoc, pow_succ, mul_comm]
    have hdiff : |((2 * Mfn (k + 1) - 3 * Mfn k : ℤ) : ℝ)| < 1 := by
      have halg : ((2 * Mfn (k + 1) - 3 * Mfn k : ℤ) : ℝ) =
          3 * ((Q : ℝ) * (3 / 2 : ℝ) ^ (N + k) - (Mfn k : ℝ)) -
          2 * ((Q : ℝ) * (3 / 2 : ℝ) ^ (N + (k + 1)) - (Mfn (k + 1) : ℝ)) := by
        rw [hpow]; push_cast; ring
      rw [halg]
      have htri := abs_sub (3 * ((Q : ℝ) * (3 / 2 : ℝ) ^ (N + k) - (Mfn k : ℝ)))
        (2 * ((Q : ℝ) * (3 / 2 : ℝ) ^ (N + (k + 1)) - (Mfn (k + 1) : ℝ)))
      rw [abs_mul, abs_mul, show |(3 : ℝ)| = 3 by norm_num, show |(2 : ℝ)| = 2 by norm_num] at htri
      linarith
    have hz_lt : |2 * Mfn (k + 1) - 3 * Mfn k| < (1 : ℤ) := by exact_mod_cast hdiff
    have hbounds := abs_lt.mp hz_lt
    omega
  have hM_div : ∀ r k, ∃ t : ℤ, Mfn k = (2 : ℤ) ^ r * t := by
    intro r
    induction r with
    | zero => intro k; exact ⟨Mfn k, by simp⟩
    | succ r ih =>
      intro k
      obtain ⟨t0, ht0⟩ := ih k
      obtain ⟨t1, ht1⟩ := ih (k + 1)
      have hrel : 2 * ((2 : ℤ) ^ r * t1) = 3 * ((2 : ℤ) ^ r * t0) := by
        rw [← ht1, ← ht0, hM_step k]
      have h2ne : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hcancel : 2 * t1 = 3 * t0 := mul_left_cancel₀ h2ne (by linarith)
      refine ⟨t1 - t0, ?_⟩
      rw [ht0, pow_succ]
      calc (2 : ℤ) ^ r * t0 = (2 : ℤ) ^ r * (2 * (t1 - t0)) := by
            congr 1; omega
        _ = (2 : ℤ) ^ r * 2 * (t1 - t0) := by ring
  have hM0_zero : Mfn 0 = 0 := by
    by_contra hne
    let K : ℕ := (Mfn 0).natAbs + 1
    obtain ⟨t, ht⟩ := hM_div K 0
    have hdvd0 : (2 : ℤ) ^ K ∣ Mfn 0 := ⟨t, ht⟩
    have hnat_dvd : 2 ^ K ∣ (Mfn 0).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hdvd0
    have hle : 2 ^ K ≤ (Mfn 0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat_dvd
    have hgt : (Mfn 0).natAbs < 2 ^ K := lt_trans (Nat.lt_succ_self _) (lt_two_pow_nat K)
    omega
  have herr0 := hM_err 0
  simp only [Nat.add_zero, hM0_zero, Int.cast_zero, sub_zero] at herr0
  have hge1 : (1 : ℝ) ≤ (Q : ℝ) * (3 / 2 : ℝ) ^ N := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
    have hp1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    nlinarith
  rw [abs_of_pos (by linarith)] at herr0
  linarith

end Equidistribution
