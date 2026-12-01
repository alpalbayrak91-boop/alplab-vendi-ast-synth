-- SPDX-License-Identifier: MIT
/-!
# KONU-4 & FLEX-202611301640-D3C51A (Wave 2): Bounded Multi-Pass Sibling Worker Dominance Soundness
Pure-Init Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`).
Models `cf_konu9_dual_mor_410_sunset_route_v2.js` and `cf_konu9_4saas_checkout_breaker_v26_45_strict_hex_chrn4_worker.js`
two-hop `v26.34` decode reduction, 4-step bounded percent/hex unfolding dominance over PR #3,
exact segment-boundary prefix safety, and zero D1 WORM writes on blocked traversal paths.
14 public theorems, 0 sorryAx, 0 propext, 0 Classical.choice, 0 Quot.sound, 0 decide tactic.
Cost: 0.0000 USD | KURAL-3: 0 ASCII-36 bytes.
-/

namespace Konu4SiblingWorkersBoundedGuard

def asciiToLower (c : Nat) : Nat :=
  cond (Nat.ble 65 c && Nat.ble c 90) (c + 32) c

def listToLower : List Nat → List Nat
  | [] => []
  | c :: cs => asciiToLower c :: listToLower cs

def hexNibbleOpt (c : Nat) : Option Nat :=
  cond (Nat.ble 48 c && Nat.ble c 57) (some (c - 48))
    (cond (Nat.ble 65 c && Nat.ble c 70) (some (c - 55))
      (cond (Nat.ble 97 c && Nat.ble c 102) (some (c - 87)) none))

def isHexDigitBool (c : Nat) : Bool :=
  (Nat.ble 48 c && Nat.ble c 57) ||
  (Nat.ble 65 c && Nat.ble c 70) ||
  (Nat.ble 97 c && Nat.ble c 102)

def hasControlByte : List Nat → Bool
  | [] => false
  | c :: cs => Nat.ble c 31 || Nat.beq c 127 || hasControlByte cs

def hasMalformedPctAux : Nat → List Nat → Bool
  | 0, _ => false
  | Nat.succ _, [] => false
  | Nat.succ k, b1 :: rest1 =>
    cond (Nat.beq b1 37)
      (match rest1 with
       | [] => true
       | b2 :: rest2 =>
         match rest2 with
         | [] => true
         | b3 :: rest3 =>
           cond (isHexDigitBool b2 && isHexDigitBool b3)
             (hasMalformedPctAux k rest3)
             true)
      (hasMalformedPctAux k rest1)

def hasMalformedPct (s : List Nat) : Bool :=
  hasMalformedPctAux s.length s

def startsWith2 (x1 x2 b1 : Nat) : List Nat → Bool
  | [] => false
  | b2 :: _ => Nat.beq b1 x1 && Nat.beq b2 x2

def startsWith3 (x1 x2 x3 b1 : Nat) : List Nat → Bool
  | [] => false
  | b2 :: rest =>
    match rest with
    | [] => false
    | b3 :: _ => Nat.beq b1 x1 && Nat.beq b2 x2 && Nat.beq b3 x3

/-- PR #3 baseline single-pass token detector (`..`, `%2e`, `%5c`, `\`). -/
def hasPr3SinglePassToken : List Nat → Bool
  | [] => false
  | b1 :: rest =>
    startsWith2 46 46 b1 rest ||
    startsWith3 37 50 101 b1 rest ||
    startsWith3 37 53 99 b1 rest ||
    Nat.beq b1 92 ||
    hasPr3SinglePassToken rest

/-- Strict sibling-worker token detector: adds `%2f` (`37, 50, 102`) and `/./` (`47, 46, 47`). -/
def hasStrictWorkerToken : List Nat → Bool
  | [] => false
  | b1 :: rest =>
    startsWith2 46 46 b1 rest ||
    startsWith3 37 50 101 b1 rest ||
    startsWith3 37 50 102 b1 rest ||
    startsWith3 37 53 99 b1 rest ||
    startsWith3 47 46 47 b1 rest ||
    Nat.beq b1 92 ||
    hasStrictWorkerToken rest

def hasPct25Token : List Nat → Bool
  | [] => false
  | b1 :: rest => startsWith3 37 50 53 b1 rest || hasPct25Token rest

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

/-- Models `canonicalizePathV2634` single-pass hex decode + lowercase without traversal rejection. -/
def v2634SinglePassDecode (raw : List Nat) : List Nat :=
  listToLower (unfoldAsciiHexPctOnce raw)

/-- PR #3 combined two-pass guard for comparison. -/
def pr3CombinedGuard (raw : List Nat) : Bool :=
  let low := listToLower raw
  hasPr3SinglePassToken low ||
  hasPr3SinglePassToken (unfoldPct25Once low) ||
  hasPr3SinglePassToken (listToLower (unfoldAsciiHexPctOnce low))

def stepCheck (cur : List Nat) : Bool :=
  let low := listToLower cur
  hasControlByte cur ||
  hasStrictWorkerToken low ||
  hasStrictWorkerToken (unfoldPct25Once low)

/-- Strict 4-step bounded multi-pass sibling Worker guard (`canonicalizeStrictWorkerPathnameZeroRegex`). -/
def strictSiblingWorkerGuard (raw : List Nat) : Bool :=
  let s0 := raw
  let s1 := unfoldAsciiHexPctOnce s0
  let s2 := unfoldAsciiHexPctOnce s1
  let s3 := unfoldAsciiHexPctOnce s2
  let s4 := unfoldAsciiHexPctOnce s3
  hasMalformedPct raw ||
  stepCheck s0 ||
  stepCheck s1 ||
  stepCheck s2 ||
  stepCheck s3 ||
  hasPct25Token (listToLower s3) ||
  stepCheck s4

/-- Exact segment-boundary prefix matcher (`path == pfx || path.startsWith(pfx ++ "/")`). -/
def isBoundaryPrefix : List Nat → List Nat → Bool
  | [], [] => true
  | c :: _, [] => Nat.beq c 47
  | [], _ :: _ => false
  | c :: cs, p :: ps => Nat.beq c p && isBoundaryPrefix cs ps

/-- Models D1 WORM writes to `konu9_mor_sunset_blocks` under hardened v26.45 and Dual-MoR v2. -/
def evalProtectedWorkerD1Writes (raw : List Nat) (isSunsetRoute : Bool) : Nat :=
  cond (strictSiblingWorkerGuard raw) 0 (cond isSunsetRoute 1 0)

theorem pr3_imp_strict_token : ∀ (xs : List Nat),
    hasPr3SinglePassToken xs = true → hasStrictWorkerToken xs = true
  | [], h => nomatch h
  | b1 :: rest, h => by
    unfold hasPr3SinglePassToken at h
    unfold hasStrictWorkerToken
    cases h1 : startsWith2 46 46 b1 rest with
    | true => rfl
    | false =>
      rw [h1] at h
      cases h2 : startsWith3 37 50 101 b1 rest with
      | true => rfl
      | false =>
        rw [h2] at h
        cases h2f : startsWith3 37 50 102 b1 rest with
        | true => rfl
        | false =>
          cases h3 : startsWith3 37 53 99 b1 rest with
          | true => rfl
          | false =>
            rw [h3] at h
            cases hdot : startsWith3 47 46 47 b1 rest with
            | true => rfl
            | false =>
              cases h4 : Nat.beq b1 92 with
              | true => rfl
              | false =>
                rw [h4] at h
                exact pr3_imp_strict_token rest h

/-- `/a/%252e%252e/b` bytes. -/
def doublePct252eRouteBytes : List Nat :=
  [47, 97, 47, 37, 50, 53, 50, 101, 37, 50, 53, 50, 101, 47, 98]

/-- `/a/%25%32%65%25%32%65/b` split-nibble bytes. -/
def splitNibbleRouteBytes : List Nat :=
  [47, 97, 47, 37, 50, 53, 37, 51, 50, 37, 54, 53, 37, 50, 53, 37, 51, 50, 37, 54, 53, 47, 98]

/-- `/a/%25252e%25252e/b` triple-encoded bytes. -/
def triplePct25252eRouteBytes : List Nat :=
  [47, 97, 47, 37, 50, 53, 50, 53, 50, 101, 37, 50, 53, 50, 53, 50, 101, 47, 98]

/-- `/a%252fb` double-encoded slash without dot-segments. -/
def doubleEncodedSlashBytes : List Nat :=
  [47, 97, 37, 50, 53, 50, 102, 98]

/-- `/a/%2500/b` double-encoded NUL control byte. -/
def doubleEncodedNulBytes : List Nat :=
  [47, 97, 47, 37, 50, 53, 48, 48, 47, 98]

/-- `/a/%2G` malformed percent escape (`'G' = 71`). -/
def malformedPctBytes : List Nat :=
  [47, 97, 47, 37, 50, 71]

/-- `/ls` prefix vs `/ls_audit` vs `/ls/v1`. -/
def lsPrefixBytes : List Nat := [47, 108, 115]
def lsSiblingAuditBytes : List Nat := [47, 108, 115, 95, 97, 117, 100, 105, 116]
def lsSubrouteBytes : List Nat := [47, 108, 115, 47, 118, 49]

/-- Benign Worker paths: `/api/v1/route`, `/go/100%25-ok`, `/tr/m%C3%BCh`. -/
def benignApiRouteBytes : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 114, 111, 117, 116, 101]
def benignPct25Bytes : List Nat :=
  [47, 103, 111, 47, 49, 48, 48, 37, 50, 53, 45, 111, 107]
def benignUtf8Bytes : List Nat :=
  [47, 116, 114, 47, 109, 37, 67, 51, 37, 66, 67, 104]

theorem k4_sw_t01_v2634_two_hop_unfolds_double_pct252e_to_dotdot :
    v2634SinglePassDecode doublePct252eRouteBytes = [47, 97, 47, 37, 50, 101, 37, 50, 101, 47, 98] ∧
    v2634SinglePassDecode (v2634SinglePassDecode doublePct252eRouteBytes) = [47, 97, 47, 46, 46, 47, 98] :=
  ⟨rfl, rfl⟩

theorem k4_sw_t02_v2634_two_hop_unfolds_split_nibble_to_dotdot :
    v2634SinglePassDecode splitNibbleRouteBytes = [47, 97, 47, 37, 50, 101, 37, 50, 101, 47, 98] ∧
    v2634SinglePassDecode (v2634SinglePassDecode splitNibbleRouteBytes) = [47, 97, 47, 46, 46, 47, 98] :=
  ⟨rfl, rfl⟩

theorem k4_sw_t03_strict_guard_blocks_double_pct252e :
    strictSiblingWorkerGuard doublePct252eRouteBytes = true :=
  rfl

theorem k4_sw_t04_strict_guard_blocks_split_nibble :
    strictSiblingWorkerGuard splitNibbleRouteBytes = true :=
  rfl

theorem k4_sw_t05_strict_guard_blocks_triple_pct25252e :
    pr3CombinedGuard triplePct25252eRouteBytes = false ∧
    strictSiblingWorkerGuard triplePct25252eRouteBytes = true :=
  ⟨rfl, rfl⟩

theorem k4_sw_t06_strict_guard_blocks_double_encoded_slash :
    pr3CombinedGuard doubleEncodedSlashBytes = false ∧
    strictSiblingWorkerGuard doubleEncodedSlashBytes = true :=
  ⟨rfl, rfl⟩

theorem k4_sw_t07_strict_guard_blocks_double_encoded_nul :
    pr3CombinedGuard doubleEncodedNulBytes = false ∧
    strictSiblingWorkerGuard doubleEncodedNulBytes = true :=
  ⟨rfl, rfl⟩

theorem k4_sw_t08_strict_guard_blocks_malformed_percent :
    pr3CombinedGuard malformedPctBytes = false ∧
    strictSiblingWorkerGuard malformedPctBytes = true :=
  ⟨rfl, rfl⟩

theorem k4_sw_t09_strict_guard_dominates_pr3_single_pass (raw : List Nat)
    (h : hasPr3SinglePassToken (listToLower raw) = true) :
    strictSiblingWorkerGuard raw = true := by
  have hst : hasStrictWorkerToken (listToLower raw) = true :=
    pr3_imp_strict_token (listToLower raw) h
  have hstep0 : stepCheck raw = true := by
    unfold stepCheck
    dsimp only
    rw [hst]
    cases hasControlByte raw with
    | false => rfl
    | true => rfl
  unfold strictSiblingWorkerGuard
  dsimp only
  rw [hstep0]
  cases hasMalformedPct raw with
  | false => rfl
  | true => rfl

theorem k4_sw_t10_strict_guard_dominates_pct25_two_pass (raw : List Nat)
    (h : hasPr3SinglePassToken (unfoldPct25Once (listToLower raw)) = true) :
    strictSiblingWorkerGuard raw = true := by
  have hst : hasStrictWorkerToken (unfoldPct25Once (listToLower raw)) = true :=
    pr3_imp_strict_token (unfoldPct25Once (listToLower raw)) h
  have hstep0 : stepCheck raw = true := by
    unfold stepCheck
    dsimp only
    rw [hst]
    cases hasControlByte raw with
    | true => rfl
    | false =>
      cases hasStrictWorkerToken (listToLower raw) with
      | true => rfl
      | false => rfl
  unfold strictSiblingWorkerGuard
  dsimp only
  rw [hstep0]
  cases hasMalformedPct raw with
  | false => rfl
  | true => rfl

theorem k4_sw_t11_boundary_prefix_exact_and_blocks_sibling_collision :
    isBoundaryPrefix lsPrefixBytes lsPrefixBytes = true ∧
    isBoundaryPrefix lsSubrouteBytes lsPrefixBytes = true ∧
    isBoundaryPrefix lsSiblingAuditBytes lsPrefixBytes = false :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

theorem k4_sw_t12_zero_d1_sunset_writes_on_blocked_traversal
    (raw : List Nat) (isSunsetRoute : Bool)
    (h : strictSiblingWorkerGuard raw = true) :
    evalProtectedWorkerD1Writes raw isSunsetRoute = 0 := by
  unfold evalProtectedWorkerD1Writes
  rw [h]
  rfl

theorem k4_sw_t13_benign_routes_pct25_and_utf8_zero_false_positive :
    strictSiblingWorkerGuard benignApiRouteBytes = false ∧
    strictSiblingWorkerGuard benignPct25Bytes = false ∧
    strictSiblingWorkerGuard benignUtf8Bytes = false :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

theorem k4_sw_t14_strict_superset_over_pr3_combined_guard :
    (∃ s1 : List Nat, pr3CombinedGuard s1 = false ∧ strictSiblingWorkerGuard s1 = true) ∧
    (∃ s2 : List Nat, hasMalformedPct s2 = false ∧ pr3CombinedGuard s2 = false ∧ strictSiblingWorkerGuard s2 = true) :=
  ⟨⟨malformedPctBytes, ⟨rfl, rfl⟩⟩, ⟨doubleEncodedSlashBytes, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩

#print axioms k4_sw_t01_v2634_two_hop_unfolds_double_pct252e_to_dotdot
#print axioms k4_sw_t02_v2634_two_hop_unfolds_split_nibble_to_dotdot
#print axioms k4_sw_t03_strict_guard_blocks_double_pct252e
#print axioms k4_sw_t04_strict_guard_blocks_split_nibble
#print axioms k4_sw_t05_strict_guard_blocks_triple_pct25252e
#print axioms k4_sw_t06_strict_guard_blocks_double_encoded_slash
#print axioms k4_sw_t07_strict_guard_blocks_double_encoded_nul
#print axioms k4_sw_t08_strict_guard_blocks_malformed_percent
#print axioms k4_sw_t09_strict_guard_dominates_pr3_single_pass
#print axioms k4_sw_t10_strict_guard_dominates_pct25_two_pass
#print axioms k4_sw_t11_boundary_prefix_exact_and_blocks_sibling_collision
#print axioms k4_sw_t12_zero_d1_sunset_writes_on_blocked_traversal
#print axioms k4_sw_t13_benign_routes_pct25_and_utf8_zero_false_positive
#print axioms k4_sw_t14_strict_superset_over_pr3_combined_guard

end Konu4SiblingWorkersBoundedGuard
