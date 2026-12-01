-- SPDX-License-Identifier: MIT
/-!
# KONU-4 & EYLEM-12641: Zero-Regex Two-Pass `%25` + Split-Nibble RFC 3986 Traversal Guard Soundness
Pure-Init Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`).
12 public theorems, 0 sorryAx, 0 propext, 0 Classical.choice, 0 Quot.sound, 0 decide tactic.
Cost: 0.0000 USD | KURAL-3: 0 ASCII-36 bytes.
-/

namespace Konu4Link4TwoPassGuard

def asciiToLower (c : Nat) : Nat :=
  cond (Nat.ble 65 c && Nat.ble c 90) (c + 32) c

def listToLower : List Nat → List Nat
  | [] => []
  | c :: cs => asciiToLower c :: listToLower cs

def hexNibbleOpt (c : Nat) : Option Nat :=
  cond (Nat.ble 48 c && Nat.ble c 57) (some (c - 48))
    (cond (Nat.ble 65 c && Nat.ble c 70) (some (c - 55))
      (cond (Nat.ble 97 c && Nat.ble c 102) (some (c - 87)) none))

def startsWithDotDot (b1 : Nat) : List Nat → Bool
  | [] => false
  | b2 :: _ => Nat.beq b1 46 && Nat.beq b2 46

def startsWithPct2e (b1 : Nat) : List Nat → Bool
  | [] => false
  | b2 :: rest =>
    match rest with
    | [] => false
    | b3 :: _ => Nat.beq b1 37 && Nat.beq b2 50 && Nat.beq b3 101

def startsWithPct5c (b1 : Nat) : List Nat → Bool
  | [] => false
  | b2 :: rest =>
    match rest with
    | [] => false
    | b3 :: _ => Nat.beq b1 37 && Nat.beq b2 53 && Nat.beq b3 99

def hasSinglePassTraversal : List Nat → Bool
  | [] => false
  | b1 :: rest =>
    startsWithDotDot b1 rest ||
    startsWithPct2e b1 rest ||
    startsWithPct5c b1 rest ||
    Nat.beq b1 92 ||
    hasSinglePassTraversal rest

def unfoldPct25Aux : Nat → List Nat → List Nat
  | 0, s => s
  | Nat.succ _, [] => []
  | Nat.succ k, b1 :: rest1 =>
    match rest1 with
    | [] => [b1]
    | b2 :: rest2 =>
      match rest2 with
      | [] => [b1, b2]
      | b3 :: rest3 =>
        cond (Nat.beq b1 37 && Nat.beq b2 50 && Nat.beq b3 53)
          (37 :: unfoldPct25Aux k rest3)
          (b1 :: unfoldPct25Aux k (b2 :: b3 :: rest3))

def unfoldPct25Once (s : List Nat) : List Nat :=
  unfoldPct25Aux s.length s

def unfoldHexPctAux : Nat → List Nat → List Nat
  | 0, s => s
  | Nat.succ _, [] => []
  | Nat.succ k, b1 :: rest1 =>
    match rest1 with
    | [] => [b1]
    | b2 :: rest2 =>
      match rest2 with
      | [] => [b1, b2]
      | b3 :: rest3 =>
        cond (Nat.beq b1 37)
          (match hexNibbleOpt b2 with
           | none => b1 :: unfoldHexPctAux k (b2 :: b3 :: rest3)
           | some hi =>
             match hexNibbleOpt b3 with
             | none => b1 :: unfoldHexPctAux k (b2 :: b3 :: rest3)
             | some lo =>
               let val := hi * 16 + lo
               cond (Nat.ble val 127)
                 (val :: unfoldHexPctAux k rest3)
                 (b1 :: unfoldHexPctAux k (b2 :: b3 :: rest3)))
          (b1 :: unfoldHexPctAux k (b2 :: b3 :: rest3))

def unfoldAsciiHexPctOnce (s : List Nat) : List Nat :=
  unfoldHexPctAux s.length s

def hasPct25TwoPassGuard (raw : List Nat) : Bool :=
  let low := listToLower raw
  hasSinglePassTraversal low || hasSinglePassTraversal (unfoldPct25Once low)

def hasCombinedTraversalGuard (raw : List Nat) : Bool :=
  let low := listToLower raw
  hasSinglePassTraversal low ||
  hasSinglePassTraversal (unfoldPct25Once low) ||
  hasSinglePassTraversal (listToLower (unfoldAsciiHexPctOnce low))

theorem or_true_mid_bool (a c : Bool) : (a || true || c) = true := by
  cases a with
  | false => rfl
  | true => rfl

theorem or_true_tail4_bool (a1 a2 a3 a4 : Bool) : (a1 || a2 || a3 || a4 || true) = true := by
  cases a1 with
  | true => rfl
  | false =>
    cases a2 with
    | true => rfl
    | false =>
      cases a3 with
      | true => rfl
      | false =>
        cases a4 with
        | true => rfl
        | false => rfl

theorem thm1_two_pass_pct25_dominates_single_pass (raw : List Nat)
    (h : hasSinglePassTraversal (listToLower raw) = true) :
    hasPct25TwoPassGuard raw = true := by
  unfold hasPct25TwoPassGuard
  dsimp only
  rw [h]
  rfl

theorem thm2_combined_guard_dominates_single_pass (raw : List Nat)
    (h : hasSinglePassTraversal (listToLower raw) = true) :
    hasCombinedTraversalGuard raw = true := by
  unfold hasCombinedTraversalGuard
  dsimp only
  rw [h]
  rfl

theorem thm3_combined_guard_dominates_pct25_two_pass (raw : List Nat)
    (h : hasSinglePassTraversal (unfoldPct25Once (listToLower raw)) = true) :
    hasCombinedTraversalGuard raw = true := by
  unfold hasCombinedTraversalGuard
  dsimp only
  rw [h]
  exact or_true_mid_bool _ _

/-- `/%252e%252e/` as ASCII bytes. -/
def pct252eSlashBytes : List Nat :=
  [47, 37, 50, 53, 50, 101, 37, 50, 53, 50, 101, 47]

/-- `/%252e%252e%252f` as ASCII bytes. -/
def pct252ePct252fBytes : List Nat :=
  [47, 37, 50, 53, 50, 101, 37, 50, 53, 50, 101, 37, 50, 53, 50, 102]

/-- `/%252E%252E%252F` uppercase ASCII bytes. -/
def pct252EUpperBytes : List Nat :=
  [47, 37, 50, 53, 50, 69, 37, 50, 53, 50, 69, 37, 50, 53, 50, 70]

/-- `/%25%32%65%25%32%65/` split-nibble RFC 3986 double-encoded traversal bytes. -/
def splitNibbleBytes : List Nat :=
  [47, 37, 50, 53, 37, 51, 50, 37, 54, 53, 37, 50, 53, 37, 51, 50, 37, 54, 53, 47]

/-- `/%25252e/` triple-encoded dot showing exact single-step unfolding. -/
def triplePct25252eBytes : List Nat :=
  [47, 37, 50, 53, 50, 53, 50, 101, 47]

/-- `/go/100%25-ok` benign percent-25 path. -/
def benignPct25Bytes : List Nat :=
  [47, 103, 111, 47, 49, 48, 48, 37, 50, 53, 45, 111, 107]

/-- `/tr/m%C3%BCh` benign UTF-8 percent-encoded non-ASCII bytes (>127). -/
def benignUtf8Bytes : List Nat :=
  [47, 116, 114, 47, 109, 37, 67, 51, 37, 66, 67, 104]

theorem thm4_pct252e_slash_caught_by_unfold_pct25_once :
    hasSinglePassTraversal pct252eSlashBytes = false ∧
    unfoldPct25Once pct252eSlashBytes = [47, 37, 50, 101, 37, 50, 101, 47] ∧
    hasPct25TwoPassGuard pct252eSlashBytes = true ∧
    hasCombinedTraversalGuard pct252eSlashBytes = true :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

theorem thm5_pct252e_pct252f_caught_by_unfold_pct25_once :
    hasSinglePassTraversal pct252ePct252fBytes = false ∧
    unfoldPct25Once pct252ePct252fBytes = [47, 37, 50, 101, 37, 50, 101, 37, 50, 102] ∧
    hasPct25TwoPassGuard pct252ePct252fBytes = true ∧
    hasCombinedTraversalGuard pct252ePct252fBytes = true :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

theorem thm6_uppercase_pct252E_pct252F_caught :
    hasPct25TwoPassGuard pct252EUpperBytes = true ∧
    hasCombinedTraversalGuard pct252EUpperBytes = true :=
  ⟨rfl, rfl⟩

theorem thm7_operator_separation_split_nibble_pct25_32_65 :
    hasSinglePassTraversal splitNibbleBytes = false ∧
    hasPct25TwoPassGuard splitNibbleBytes = false ∧
    unfoldAsciiHexPctOnce splitNibbleBytes = [47, 37, 50, 101, 37, 50, 101, 47] ∧
    hasCombinedTraversalGuard splitNibbleBytes = true :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

theorem thm8_triple_encoding_single_step_non_recursive :
    unfoldPct25Once triplePct25252eBytes = [47, 37, 50, 53, 50, 101, 47] :=
  rfl

theorem thm9_benign_pct25_and_utf8_zero_false_positive :
    hasCombinedTraversalGuard benignPct25Bytes = false ∧
    hasCombinedTraversalGuard benignUtf8Bytes = false :=
  ⟨rfl, rfl⟩

theorem thm10_strict_two_tier_expressiveness_hierarchy :
    (∃ s : List Nat, hasSinglePassTraversal (listToLower s) = false ∧ hasPct25TwoPassGuard s = true) ∧
    (∃ t : List Nat, hasPct25TwoPassGuard t = false ∧ hasCombinedTraversalGuard t = true) :=
  ⟨⟨pct252eSlashBytes, ⟨rfl, rfl⟩⟩, ⟨splitNibbleBytes, ⟨rfl, rfl⟩⟩⟩

theorem thm11_any_byte_prefix_preserves_single_pass_detection (b1 : Nat) (rest : List Nat)
    (h : hasSinglePassTraversal (listToLower rest) = true) :
    hasCombinedTraversalGuard (b1 :: rest) = true := by
  have hlow : hasSinglePassTraversal (listToLower (b1 :: rest)) = true := by
    unfold listToLower hasSinglePassTraversal
    rw [h]
    exact or_true_tail4_bool _ _ _ _
  exact thm2_combined_guard_dominates_single_pass (b1 :: rest) hlow

theorem thm12_empty_path_safe :
    hasCombinedTraversalGuard [] = false :=
  rfl

#print axioms thm1_two_pass_pct25_dominates_single_pass
#print axioms thm2_combined_guard_dominates_single_pass
#print axioms thm3_combined_guard_dominates_pct25_two_pass
#print axioms thm4_pct252e_slash_caught_by_unfold_pct25_once
#print axioms thm5_pct252e_pct252f_caught_by_unfold_pct25_once
#print axioms thm6_uppercase_pct252E_pct252F_caught
#print axioms thm7_operator_separation_split_nibble_pct25_32_65
#print axioms thm8_triple_encoding_single_step_non_recursive
#print axioms thm9_benign_pct25_and_utf8_zero_false_positive
#print axioms thm10_strict_two_tier_expressiveness_hierarchy
#print axioms thm11_any_byte_prefix_preserves_single_pass_detection
#print axioms thm12_empty_path_safe

end Konu4Link4TwoPassGuard
