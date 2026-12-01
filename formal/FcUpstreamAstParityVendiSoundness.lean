-- SPDX-License-Identifier: MIT
/-!
# FcUpstreamAstParityVendiSoundness (Pure-Init Core Lean 4, --trust=0)

Formal soundness proofs for the KONU-4 FormalConjectures Upstream AST-Parity,
Anti-Proxy Signature Lock, Transitive Axiom Hygiene, and 6-Ring Supermodular Gate.
Zero external imports, zero sorryAx, zero currency symbols (chr36 = 0).
-/

namespace AlpLab.Konu4.FcUpstreamParityGate

structure DeclAuditInput where
  upstreamNsHash   : Nat
  candidateNsHash  : Nat
  upstreamKindTag  : Nat
  candidateKindTag : Nat
  upstreamNameHash : Nat
  candidateNameHash: Nat
  upstreamSigHash  : Nat
  candidateSigHash : Nat
  hasSorry         : Bool
  hasAdmit         : Bool
  hasTaslakSkeleton: Bool
  hasSorryAx       : Bool
  usesDecide       : Bool
  disclosedDecide  : Bool
  deriving DecidableEq, Repr

def checkUpstreamParity (d : DeclAuditInput) : Bool :=
  (d.upstreamNsHash == d.candidateNsHash) &&
  (d.upstreamKindTag == d.candidateKindTag) &&
  (d.upstreamNameHash == d.candidateNameHash) &&
  (d.upstreamSigHash == d.candidateSigHash) &&
  (!d.hasSorry) &&
  (!d.hasAdmit) &&
  (!d.hasTaslakSkeleton) &&
  (!d.hasSorryAx) &&
  ((!d.usesDecide) || d.disclosedDecide)

theorem proxy_signature_mismatch_rejected (d : DeclAuditInput)
    (hmis : d.upstreamSigHash ≠ d.candidateSigHash) :
    checkUpstreamParity d = false := by
  unfold checkUpstreamParity
  have hbeq : (d.upstreamSigHash == d.candidateSigHash) = false :=
    beq_false_of_ne hmis
  simp [hbeq]

theorem namespace_spoof_rejected (d : DeclAuditInput)
    (hmis : d.upstreamNsHash ≠ d.candidateNsHash) :
    checkUpstreamParity d = false := by
  unfold checkUpstreamParity
  have hbeq : (d.upstreamNsHash == d.candidateNsHash) = false :=
    beq_false_of_ne hmis
  simp [hbeq]

theorem sorry_or_admit_or_taslak_rejected (d : DeclAuditInput)
    (hbad : d.hasSorry = true ∨ d.hasAdmit = true ∨ d.hasTaslakSkeleton = true ∨ d.hasSorryAx = true) :
    checkUpstreamParity d = false := by
  unfold checkUpstreamParity
  rcases hbad with hs | ha | ht | hx
  · simp [hs]
  · simp [ha]
  · simp [ht]
  · simp [hx]

theorem undisclosed_decide_rejected (d : DeclAuditInput)
    (hdec : d.usesDecide = true) (hdisc : d.disclosedDecide = false) :
    checkUpstreamParity d = false := by
  unfold checkUpstreamParity
  simp [hdec, hdisc]

theorem parity_accept_implies_all_locks (d : DeclAuditInput)
    (hok : checkUpstreamParity d = true) :
    d.upstreamNsHash = d.candidateNsHash ∧
    d.upstreamKindTag = d.candidateKindTag ∧
    d.upstreamNameHash = d.candidateNameHash ∧
    d.upstreamSigHash = d.candidateSigHash ∧
    d.hasSorry = false ∧
    d.hasAdmit = false ∧
    d.hasTaslakSkeleton = false ∧
    d.hasSorryAx = false ∧
    (d.usesDecide = true → d.disclosedDecide = true) := by
  unfold checkUpstreamParity at hok
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  intro hdec
  rcases h9 with hnot | hdisc
  · rw [hdec] at hnot; contradiction
  · exact hdisc

/-- Scaled integer Schur-Hadamard diagonal preservation: (1000 * 1000) / 1000 = 1000. -/
theorem schur_unit_diagonal_preserved (kDiag gDiag : Nat)
    (hk : kDiag = 1000) (hg : gDiag = 1000) :
    (kDiag * gDiag) / 1000 = 1000 := by
  subst hk; subst hg; rfl

/-- 6-Ring cyclic supermodular gate over [60..100]^6 -> [40800..120000] bps. -/
def gate6FcVendiBps (hasBoolFlag : Bool) (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  match hasBoolFlag with
  | true => -38000
  | false =>
    if r0 < 0 ∨ r0 > 100 ∨ r1 < 0 ∨ r1 > 100 ∨ r2 < 0 ∨ r2 > 100 ∨
       r3 < 0 ∨ r3 > 100 ∨ r4 < 0 ∨ r4 > 100 ∨ r5 < 0 ∨ r5 > 100 then
      -34000
    else if r0 < 60 ∨ r1 < 60 ∨ r2 < 60 ∨ r3 < 60 ∨ r4 < 60 ∨ r5 < 60 then
      -26000
    else
      let d0 := r0 - 60
      let d1 := r1 - 60
      let d2 := r2 - 60
      let d3 := r3 - 60
      let d4 := r4 - 60
      let d5 := r5 - 60
      let lin := 250 * (d0 + d1 + d2 + d3 + d4 + d5)
      let cyc := 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
      40800 + lin + cyc

theorem gate6_rejects_bool_flag (r0 r1 r2 r3 r4 r5 : Int) :
    gate6FcVendiBps true r0 r1 r2 r3 r4 r5 = -38000 := rfl

theorem gate6_rejects_out_of_bounds (r1 r2 r3 r4 r5 : Int) :
    gate6FcVendiBps false 101 r1 r2 r3 r4 r5 = -34000 := by
  unfold gate6FcVendiBps
  dsimp only
  split <;> omega

theorem gate6_rejects_below_floor (r1 r2 r3 r4 r5 : Int)
    (h1 : 0 ≤ r1 ∧ r1 ≤ 100) (h2 : 0 ≤ r2 ∧ r2 ≤ 100)
    (h3 : 0 ≤ r3 ∧ r3 ≤ 100) (h4 : 0 ≤ r4 ∧ r4 ≤ 100) (h5 : 0 ≤ r5 ∧ r5 ≤ 100) :
    gate6FcVendiBps false 59 r1 r2 r3 r4 r5 = -26000 := by
  unfold gate6FcVendiBps
  dsimp only
  split
  · omega
  · split <;> omega

theorem gate6_valid_min_at_60 :
    gate6FcVendiBps false 60 60 60 60 60 60 = 40800 := rfl

theorem gate6_valid_max_at_100 :
    gate6FcVendiBps false 100 100 100 100 100 100 = 120000 := rfl

theorem gate6_cliff_margin_66800 :
    gate6FcVendiBps false 60 60 60 60 60 60 - (-26000) = 66800 := rfl

theorem gate6_adjacent_hessian_pos_two (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 ≤ r0 ∧ r0 ≤ 99) (h1 : 60 ≤ r1 ∧ r1 ≤ 99)
    (h2 : 60 ≤ r2 ∧ r2 ≤ 100) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) :
    gate6FcVendiBps false (r0 + 1) (r1 + 1) r2 r3 r4 r5 -
    gate6FcVendiBps false (r0 + 1) r1 r2 r3 r4 r5 -
    gate6FcVendiBps false r0 (r1 + 1) r2 r3 r4 r5 +
    gate6FcVendiBps false r0 r1 r2 r3 r4 r5 = 2 := by
  have eval_valid : ∀ a b : Int, 60 ≤ a → a ≤ 100 → 60 ≤ b → b ≤ 100 →
      gate6FcVendiBps false a b r2 r3 r4 r5 =
      40800 + 250 * ((a - 60) + (b - 60) + (r2 - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60)) +
      2 * ((a - 60) * (b - 60) + (b - 60) * (r2 - 60) + (r2 - 60) * (r3 - 60) +
           (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (a - 60)) := by
    intro a b ha1 ha2 hb1 hb2
    unfold gate6FcVendiBps
    dsimp only
    split
    · omega
    · split
      · omega
      · rfl
  rw [eval_valid (r0 + 1) (r1 + 1) (by omega) (by omega) (by omega) (by omega),
      eval_valid (r0 + 1) r1 (by omega) (by omega) (by omega) (by omega),
      eval_valid r0 (r1 + 1) (by omega) (by omega) (by omega) (by omega),
      eval_valid r0 r1 (by omega) (by omega) (by omega) (by omega)]
  have hmul : ((r0 + 1 - 60) * (r1 + 1 - 60)) - ((r0 + 1 - 60) * (r1 - 60)) -
      ((r0 - 60) * (r1 + 1 - 60)) + ((r0 - 60) * (r1 - 60)) = 1 := by
    have ha : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    have hb : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [ha, hb, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul]
    omega
  have hr5 : ((r5 - 60) * (r0 + 1 - 60)) - ((r5 - 60) * (r0 - 60)) = r5 - 60 := by
    have ha : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [ha, Int.mul_add]
    omega
  have hr2 : ((r1 + 1 - 60) * (r2 - 60)) - ((r1 - 60) * (r2 - 60)) = r2 - 60 := by
    have hb : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [hb, Int.add_mul]
    omega
  omega

theorem gate6_nonadjacent_hessian_zero (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 ≤ r0 ∧ r0 ≤ 99) (h1 : 60 ≤ r1 ∧ r1 ≤ 100)
    (h2 : 60 ≤ r2 ∧ r2 ≤ 99) (h3 : 60 ≤ r3 ∧ r3 ≤ 100)
    (h4 : 60 ≤ r4 ∧ r4 ≤ 100) (h5 : 60 ≤ r5 ∧ r5 ≤ 100) :
    gate6FcVendiBps false (r0 + 1) r1 (r2 + 1) r3 r4 r5 -
    gate6FcVendiBps false (r0 + 1) r1 r2 r3 r4 r5 -
    gate6FcVendiBps false r0 r1 (r2 + 1) r3 r4 r5 +
    gate6FcVendiBps false r0 r1 r2 r3 r4 r5 = 0 := by
  have eval_valid : ∀ a c : Int, 60 ≤ a → a ≤ 100 → 60 ≤ c → c ≤ 100 →
      gate6FcVendiBps false a r1 c r3 r4 r5 =
      40800 + 250 * ((a - 60) + (r1 - 60) + (c - 60) + (r3 - 60) + (r4 - 60) + (r5 - 60)) +
      2 * ((a - 60) * (r1 - 60) + (r1 - 60) * (c - 60) + (c - 60) * (r3 - 60) +
           (r3 - 60) * (r4 - 60) + (r4 - 60) * (r5 - 60) + (r5 - 60) * (a - 60)) := by
    intro a c ha1 ha2 hc1 hc2
    unfold gate6FcVendiBps
    dsimp only
    split
    · omega
    · split
      · omega
      · rfl
  rw [eval_valid (r0 + 1) (r2 + 1) (by omega) (by omega) (by omega) (by omega),
      eval_valid (r0 + 1) r2 (by omega) (by omega) (by omega) (by omega),
      eval_valid r0 (r2 + 1) (by omega) (by omega) (by omega) (by omega),
      eval_valid r0 r2 (by omega) (by omega) (by omega) (by omega)]
  omega

end AlpLab.Konu4.FcUpstreamParityGate

#print axioms AlpLab.Konu4.FcUpstreamParityGate.proxy_signature_mismatch_rejected
#print axioms AlpLab.Konu4.FcUpstreamParityGate.namespace_spoof_rejected
#print axioms AlpLab.Konu4.FcUpstreamParityGate.sorry_or_admit_or_taslak_rejected
#print axioms AlpLab.Konu4.FcUpstreamParityGate.undisclosed_decide_rejected
#print axioms AlpLab.Konu4.FcUpstreamParityGate.parity_accept_implies_all_locks
#print axioms AlpLab.Konu4.FcUpstreamParityGate.schur_unit_diagonal_preserved
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_rejects_bool_flag
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_rejects_out_of_bounds
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_rejects_below_floor
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_valid_min_at_60
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_valid_max_at_100
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_cliff_margin_66800
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_adjacent_hessian_pos_two
#print axioms AlpLab.Konu4.FcUpstreamParityGate.gate6_nonadjacent_hessian_zero
