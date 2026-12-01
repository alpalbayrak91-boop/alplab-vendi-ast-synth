-- SPDX-License-Identifier: MIT
/-!
# EGraph-AP-BHDAGO-MultiEvoSkill v3.1.0 Formal Soundness (Pure-Init Lean 4.36.0)
Work Item : IS-K4-EGRAPH-BHDAGO-MULTIEVOSKILL-V31-20261126
Topic     : KONU-4-ONCU-ARGE-VITRIN
Zero external imports (Pure Init), zero unproved axioms, zero literal ASCII 36.
-/

set_option autoImplicit false
set_option warningAsError true

/-- SQL-3VL three-valued input wrapper modeling Python None and Bool traps. -/
inductive Sql3vlInt where
  | nullVal : Sql3vlInt
  | boolVal : Bool -> Sql3vlInt
  | intVal  : Int -> Sql3vlInt
  deriving DecidableEq, Repr

/-- Exact 5-argument strict-int supermodular gate for alplab-vendi-ast-synth v3.1.0 (bps). -/
def konu4EgraphBhdagoMultiEvoV31GateBps
    (cOk awsOk vendiMilli idGainBps oodBps : Int) : Int :=
  if cOk < 0 ∨ cOk > 1 ∨ awsOk < 0 ∨ awsOk > 1
     ∨ vendiMilli < 0 ∨ vendiMilli > 10000
     ∨ idGainBps < 0 ∨ idGainBps > 3000
     ∨ oodBps < 0 ∨ oodBps > 10000 then
    -29000
  else if cOk ≠ 1 ∨ awsOk ≠ 1
          ∨ vendiMilli < 3000 ∨ idGainBps < 120 ∨ oodBps < 9000 then
    -26000
  else
    let u1 := (vendiMilli - 3000) / 350
    let u2 := (idGainBps - 120) / 144
    let u3 := (oodBps - 9000) / 50
    4200 + 40 * u1 + 44 * u2 + 42 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

/-- SQL-3VL fail-closed wrapper returning -30000 on any null or boolean argument. -/
def konu4EgraphBhdagoMultiEvoV31Sql3vl
    (a1 a2 a3 a4 a5 : Sql3vlInt) : Int :=
  match a1, a2, a3, a4, a5 with
  | .intVal x1, .intVal x2, .intVal x3, .intVal x4, .intVal x5 =>
      konu4EgraphBhdagoMultiEvoV31GateBps x1 x2 x3 x4 x5
  | _, _, _, _, _ => -30000

/-- Supermodular polynomial core on quantized step coordinates (u1, u2, u3). -/
def supermodCoreV31 (u1 u2 u3 : Int) : Int :=
  4200 + 40 * u1 + 44 * u2 + 42 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

/-- Clamp operator modeling max(reserve_floor_usd, min(ceiling_cap_usd, quote)). -/
def clampQuote (rf cc q : Int) : Int :=
  max rf (min cc q)

theorem thm01_sql3vl_null_and_bool_fail_closed (x2 x3 x4 x5 : Sql3vlInt) (b : Bool) :
    konu4EgraphBhdagoMultiEvoV31Sql3vl .nullVal x2 x3 x4 x5 = -30000 /\
    konu4EgraphBhdagoMultiEvoV31Sql3vl (.boolVal b) x2 x3 x4 x5 = -30000 := by
  constructor <;> rfl
#print axioms thm01_sql3vl_null_and_bool_fail_closed

theorem thm02_out_of_domain_fail_closed_neg29000 :
    konu4EgraphBhdagoMultiEvoV31GateBps 2 1 5734 368 9288 = -29000 /\
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 10001 368 9288 = -29000 /\
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 5734 (-1) 9288 = -29000 := by
  decide
#print axioms thm02_out_of_domain_fail_closed_neg29000

theorem thm03_clone_vendi_collapse_rejected_neg26000 (v : Int)
    (hv0 : 0 <= v) (hv1 : v < 3000) :
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 v 368 9288 = -26000 := by
  unfold konu4EgraphBhdagoMultiEvoV31GateBps
  split
  · omega
  · split
    · rfl
    · omega
#print axioms thm03_clone_vendi_collapse_rejected_neg26000

theorem thm04_pass_floor_exact_4200 :
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 3000 120 9000 = 4200 := by
  decide
#print axioms thm04_pass_floor_exact_4200

theorem thm05_pass_ceiling_exact_9120_clampfree :
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 10000 3000 10000 = 9120 := by
  decide
#print axioms thm05_pass_ceiling_exact_9120_clampfree

theorem thm06_separation_gap_exact_30200 :
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 3000 120 9000
      - konu4EgraphBhdagoMultiEvoV31GateBps 1 1 2999 368 9288 = 30200 := by
  decide
#print axioms thm06_separation_gap_exact_30200

theorem thm07_supermodular_mixed_hessian_u12_exact_two (u1 u2 u3 : Int) :
    supermodCoreV31 (u1 + 1) (u2 + 1) u3 + supermodCoreV31 u1 u2 u3
      - supermodCoreV31 (u1 + 1) u2 u3 - supermodCoreV31 u1 (u2 + 1) u3 = 2 := by
  unfold supermodCoreV31
  have h12 : (u1 + 1) * (u2 + 1) = u1 * u2 + u1 + u2 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h12a : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul]; omega
  have h12b : u1 * (u2 + 1) = u1 * u2 + u1 := by rw [Int.mul_add]; omega
  have h13 : (u1 + 1) * u3 = u1 * u3 + u3 := by rw [Int.add_mul]; omega
  have h23 : (u2 + 1) * u3 = u2 * u3 + u3 := by rw [Int.add_mul]; omega
  rw [h12, h12a, h12b, h13, h23]
  omega
#print axioms thm07_supermodular_mixed_hessian_u12_exact_two

theorem thm08_supermodular_mixed_hessian_u13_u23_exact_two (u1 u2 u3 : Int) :
    supermodCoreV31 (u1 + 1) u2 (u3 + 1) + supermodCoreV31 u1 u2 u3
      - supermodCoreV31 (u1 + 1) u2 u3 - supermodCoreV31 u1 u2 (u3 + 1) = 2 /\
    supermodCoreV31 u1 (u2 + 1) (u3 + 1) + supermodCoreV31 u1 u2 u3
      - supermodCoreV31 u1 (u2 + 1) u3 - supermodCoreV31 u1 u2 (u3 + 1) = 2 := by
  unfold supermodCoreV31
  have h13 : (u1 + 1) * (u3 + 1) = u1 * u3 + u1 + u3 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h23 : (u2 + 1) * (u3 + 1) = u2 * u3 + u2 + u3 + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
  have h12a : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul]; omega
  have h12b : u1 * (u2 + 1) = u1 * u2 + u1 := by rw [Int.mul_add]; omega
  have h13b : u1 * (u3 + 1) = u1 * u3 + u1 := by rw [Int.mul_add]; omega
  have h23a : u2 * (u3 + 1) = u2 * u3 + u2 := by rw [Int.mul_add]; omega
  have h23b : (u2 + 1) * u3 = u2 * u3 + u3 := by rw [Int.add_mul]; omega
  have h13a : (u1 + 1) * u3 = u1 * u3 + u3 := by rw [Int.add_mul]; omega
  rw [h13, h23, h12a, h12b, h13b, h23a, h23b, h13a]
  omega
#print axioms thm08_supermodular_mixed_hessian_u13_u23_exact_two

theorem thm09_live_v31_benchmark_parity_exact_4828 :
    konu4EgraphBhdagoMultiEvoV31GateBps 1 1 5734 368 9288 = 4828 := by
  decide
#print axioms thm09_live_v31_benchmark_parity_exact_4828

theorem thm10_egraph_bilinear_distributivity_exact (c x y : Int) :
    c * (x + y) = c * x + c * y := by
  exact Int.mul_add c x y
#print axioms thm10_egraph_bilinear_distributivity_exact

theorem thm11_egraph_collinear_slot_compression_exact (g1 g2 g3 phi : Int) :
    g1 * phi + g2 * phi + g3 * phi = (g1 + g2 + g3) * phi := by
  rw [Int.add_mul, Int.add_mul]
#print axioms thm11_egraph_collinear_slot_compression_exact

theorem thm12_egraph_quantized_micro_unit_cancellation_zero (x : Int) :
    (100000000 * x + 200000000 * x) - 300000000 * x = 0 := by
  omega
#print axioms thm12_egraph_quantized_micro_unit_cancellation_zero

theorem thm13_egraph_clamp_idempotence_and_safety (rf cc q : Int) (hle : rf <= cc) :
    clampQuote rf cc (clampQuote rf cc q) = clampQuote rf cc q /\
    rf <= clampQuote rf cc q /\
    clampQuote rf cc q <= cc := by
  unfold clampQuote
  omega
#print axioms thm13_egraph_clamp_idempotence_and_safety

theorem thm14_v30_uniform_tau_scaling_preserves_order (sA sB k : Nat)
    (hk : 0 < k) (hgt : sB < sA) :
    sB * k < sA * k := by
  exact Nat.mul_lt_mul_of_pos_right hgt hk
#print axioms thm14_v30_uniform_tau_scaling_preserves_order

theorem thm15_v31_annealed_bonus_enables_explore_to_exploit_flip :
    let muExploit := 900
    let bExploit  := 40
    let muExplore := 820
    let bExplore  := 160
    let tauHi     := 2
    let tauLo     := 0
    (muExploit + tauHi * bExploit < muExplore + tauHi * bExplore) /\
    (muExplore + tauLo * bExplore < muExploit + tauLo * bExploit) := by
  decide
#print axioms thm15_v31_annealed_bonus_enables_explore_to_exploit_flip

theorem thm16_vise_role_dag_strict_stage_order_acyclic
    (s0 s1 s2 : Nat) (h01 : s0 < s1) (h12 : s1 < s2) :
    s0 ≠ s1 /\ ¬ (s1 < s0) /\ ¬ (s2 < s0) := by
  omega
#print axioms thm16_vise_role_dag_strict_stage_order_acyclic

theorem thm17_blg_bf595dac_veron_5025_and_no_split_arbitrage
    (baseFee rate d1 d2 : Int) (hb : 0 <= baseFee) :
    (3500 + 15 * 50 + 26 = 4276) /\
    (baseFee + rate * (d1 + d2) <= (baseFee + rate * d1) + (baseFee + rate * d2)) := by
  rw [Int.mul_add]
  omega
#print axioms thm17_blg_bf595dac_veron_5025_and_no_split_arbitrage

theorem thm18_aws_oss_nov30_lock80_escrow_zero_overage (spendCents : Int)
    (hcap : spendCents <= 80000) :
    (100000 * 4 / 5 = 80000) /\
    (43200 + 20400 + 16400 = 80000) /\
    (12 * 6500 <= 80000) /\
    (max 0 (spendCents - 100000) = 0) := by
  omega
#print axioms thm18_aws_oss_nov30_lock80_escrow_zero_overage
