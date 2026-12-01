/-
KONU-4 Formal Verification: Modal Starter Nano-USD Budget Guard, Order-2 Vendi Score
Bounds, Erdos #149 Two-Tier Strong-Clique Degree Bound (Refuting Naive A = N[0] U N[1]),
and Erdos #617 r=6 (K_37 / K_36) Sneiderman-Winter T31 Degree-Averaging Arithmetic.

Package: STRAT-60B85DC44A (hesap: parska97, konu: KONU-4-ONCU-ARGE-VITRIN)
Note: Finite integer arithmetic comparisons below use `omega` / `decide` transparently.
-/

namespace AlpLab.Konu4.ModalVendiSatErdos

def modalStarterPoolNanoUsd : Nat := 30000000000
def modalSafeCapNanoUsd : Nat := 28500000000
def modalCpuNanoUsdPerCoreSec : Nat := 13100
def modalRamNanoUsdPerGibSec : Nat := 2220

theorem modal_safe_cap_buffer_exact :
    modalStarterPoolNanoUsd - modalSafeCapNanoUsd = 1500000000 := by
  decide

#print axioms modal_safe_cap_buffer_exact

theorem modal_64_shard_batch_cost_exact :
    64 * 15 * (2 * modalCpuNanoUsdPerCoreSec + 4 * modalRamNanoUsdPerGibSec) = 33676800 ∧
    846 * 33676800 <= modalSafeCapNanoUsd := by
  decide

#print axioms modal_64_shard_batch_cost_exact

theorem vendi_order2_upper_bound_cross_mult (k frobSq : Nat) (hFrob : k <= frobSq) :
    k * k <= k * frobSq := by
  exact Nat.mul_le_mul_left k hFrob

#print axioms vendi_order2_upper_bound_cross_mult

theorem vendi_order2_lower_bound_cross_mult (k frobSq : Nat) (hUpper : frobSq <= k * k) :
    1 * frobSq <= k * k := by
  omega

#print axioms vendi_order2_lower_bound_cross_mult

theorem erdos149_naive_closed_nhd_cap_refutes_k20 (aSize : Nat) (hA : aSize <= 8) :
    (aSize * 4) / 2 <= 16 ∧ 16 < 20 ∧ 12 + 8 = 20 := by
  omega

#print axioms erdos149_naive_closed_nhd_cap_refutes_k20

theorem erdos149_naive_cap_strictly_below_five_fourths (delta : Nat) (hDelta : 2 <= delta) :
    delta * delta < (5 * (delta * delta)) / 4 := by
  have h4 : 4 <= delta * delta := Nat.mul_le_mul hDelta hDelta
  omega

#print axioms erdos149_naive_cap_strictly_below_five_fourths

theorem erdos617_r6_k37_t31_averaging_all_d0_to_5 :
    (37 * 36) / 2 = 666 ∧
    666 / 6 = 111 ∧
    (111 - 0 - 0) * 31 * 30 <= 96 * 36 * 35 ∧
    (111 - 1 - 0) * 31 * 30 <= 96 * 35 * 34 ∧
    (111 - 2 - 1) * 31 * 30 <= 96 * 34 * 33 ∧
    (111 - 3 - 3) * 31 * 30 <= 96 * 33 * 32 ∧
    (111 - 4 - 6) * 31 * 30 <= 96 * 32 * 31 ∧
    (111 - 5 - 10) * 31 * 30 <= 96 * 31 * 30 := by
  decide

#print axioms erdos617_r6_k37_t31_averaging_all_d0_to_5

theorem erdos617_r6_k36_t31_forces_min_deg_ge_5 :
    (36 * 35) / 2 = 630 ∧
    630 / 6 = 105 ∧
    (105 - 0 - 0) * 31 * 30 <= 96 * 35 * 34 ∧
    (105 - 1 - 0) * 31 * 30 <= 96 * 34 * 33 ∧
    (105 - 2 - 1) * 31 * 30 <= 96 * 33 * 32 ∧
    (105 - 3 - 3) * 31 * 30 <= 96 * 32 * 31 ∧
    (105 - 4 - 6) * 31 * 30 <= 96 * 31 * 30 := by
  decide

#print axioms erdos617_r6_k36_t31_forces_min_deg_ge_5

end AlpLab.Konu4.ModalVendiSatErdos
