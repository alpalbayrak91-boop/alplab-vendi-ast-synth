-- SPDX-License-Identifier: MIT
/-!
# KONU-4 & FLEX-202611301640-D3C51A: Sibling Cloudflare Workers Double-Encoding, WHATWG URL.pathname Setter Differential, and Boundary-Safe Sunset WORM Guard Soundness
Pure-Init Lean 4.36.0 formalization (`--trust=0 -DwarningAsError=true`).
16 public theorems, 0 axioms, 0 brute-force tactics, 0 ASCII-36 bytes (0.0000 USD).
-/

namespace Konu4SiblingWorkersGuard

def asciiToLower (c : Nat) : Nat :=
  cond (Nat.ble 65 c && Nat.ble c 90) (c + 32) c

def listToLower : List Nat → List Nat
  | [] => []
  | c :: cs => asciiToLower c :: listToLower cs

def hexNibbleOpt (c : Nat) : Option Nat :=
  cond (Nat.ble 48 c && Nat.ble c 57) (some (c - 48))
    (cond (Nat.ble 65 c && Nat.ble c 70) (some (c - 55))
      (cond (Nat.ble 97 c && Nat.ble c 102) (some (c - 87)) none))

def isControlOrInvisibleByte (c : Nat) : Bool :=
  Nat.ble c 31 ||
  Nat.beq c 127 ||
  Nat.beq c 160 ||
  Nat.beq c 173 ||
  Nat.beq c 1564 ||
  (Nat.ble 8203 c && Nat.ble c 8207) ||
  (Nat.ble 8232 c && Nat.ble c 8238) ||
  Nat.beq c 8288 ||
  (Nat.ble 8294 c && Nat.ble c 8297) ||
  Nat.beq c 65279

def hasControlOrInvisible : List Nat → Bool
  | [] => false
  | c :: cs => isControlOrInvisibleByte c || hasControlOrInvisible cs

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
           match hexNibbleOpt b2 with
           | none => true
           | some _ =>
             match hexNibbleOpt b3 with
             | none => true
             | some _ => hasMalformedPctAux k rest3)
      (hasMalformedPctAux k rest1)

def hasMalformedPercent (s : List Nat) : Bool :=
  hasMalformedPctAux s.length s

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

def startsWith2 (a b : Nat) (s : List Nat) : Bool :=
  match s with
  | [] => false
  | x :: rest =>
    match rest with
    | [] => false
    | y :: _ => Nat.beq x a && Nat.beq y b

def startsWith3 (a b c : Nat) (s : List Nat) : Bool :=
  match s with
  | [] => false
  | x :: rest1 =>
    match rest1 with
    | [] => false
    | y :: rest2 =>
      match rest2 with
      | [] => false
      | z :: _ => Nat.beq x a && Nat.beq y b && Nat.beq z c

def isSingleton46 (s : List Nat) : Bool :=
  match s with
  | [] => false
  | x :: rest =>
    match rest with
    | [] => Nat.beq x 46
    | _ :: _ => false

def hasStrictTraversalToken : List Nat → Bool
  | [] => false
  | x :: xs =>
    startsWith2 46 46 (x :: xs) ||
    startsWith3 37 50 101 (x :: xs) ||
    startsWith3 37 50 102 (x :: xs) ||
    startsWith3 37 53 99 (x :: xs) ||
    Nat.beq x 92 ||
    startsWith3 47 46 47 (x :: xs) ||
    (Nat.beq x 47 && isSingleton46 xs) ||
    hasStrictTraversalToken xs

def hasPct25Substr : List Nat → Bool
  | [] => false
  | x :: xs => startsWith3 37 50 53 (x :: xs) || hasPct25Substr xs

def stepViolation (s : List Nat) : Bool :=
  let low := listToLower s
  hasControlOrInvisible s ||
  hasStrictTraversalToken low ||
  hasStrictTraversalToken (unfoldPct25Once low)

def hasFourPassViolation (raw : List Nat) : Bool :=
  let u0 := raw
  let u1 := unfoldAsciiHexPctOnce u0
  let u2 := unfoldAsciiHexPctOnce u1
  let u3 := unfoldAsciiHexPctOnce u2
  let u4 := unfoldAsciiHexPctOnce u3
  stepViolation u0 ||
  stepViolation u1 ||
  stepViolation u2 ||
  stepViolation u3 ||
  hasPct25Substr (listToLower u3) ||
  stepViolation u4

def startsWithSlash (s : List Nat) : Bool :=
  match s with
  | [] => false
  | c :: _ => Nat.beq c 47

def strictGuardRejects (raw : List Nat) : Bool :=
  !(startsWithSlash raw) ||
  Nat.ble 2049 raw.length ||
  hasControlOrInvisible raw ||
  hasMalformedPercent raw ||
  hasFourPassViolation raw

def collapseSlashesAux (prevSlash : Bool) : List Nat → List Nat
  | [] => []
  | c :: cs =>
    cond (Nat.beq c 47)
      (cond prevSlash (collapseSlashesAux true cs) (47 :: collapseSlashesAux true cs))
      (c :: collapseSlashesAux false cs)

def initIfLastSlash : List Nat → List Nat
  | [] => []
  | x :: rest =>
    match rest with
    | [] => cond (Nat.beq x 47) [] [x]
    | y :: ys => x :: initIfLastSlash (y :: ys)

def trimTrailingSlash (s : List Nat) : List Nat :=
  match s with
  | [] => [47]
  | c :: rest =>
    match rest with
    | [] => [c]
    | y :: ys => c :: initIfLastSlash (y :: ys)

def unfold4 (raw : List Nat) : List Nat :=
  unfoldAsciiHexPctOnce (unfoldAsciiHexPctOnce (unfoldAsciiHexPctOnce (unfoldAsciiHexPctOnce raw)))

def strictCanonicalPath (raw : List Nat) : List Nat :=
  cond (strictGuardRejects raw) []
    (trimTrailingSlash (collapseSlashesAux false (listToLower (unfold4 raw))))

def strictCanonicalizeStatus (raw : List Nat) : Nat :=
  cond (strictGuardRejects raw) 400 200

def listEq : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | x :: xs, y :: ys => Nat.beq x y && listEq xs ys

def listStartsWith : List Nat → List Nat → Bool
  | _, [] => true
  | [], _ :: _ => false
  | x :: xs, p :: ps => Nat.beq x p && listStartsWith xs ps

def appendByte (s : List Nat) (b : Nat) : List Nat :=
  match s with
  | [] => [b]
  | x :: xs => x :: appendByte xs b

def isBoundaryPrefix (path prefixBytes : List Nat) : Bool :=
  listEq path prefixBytes || listStartsWith path (appendByte prefixBytes 47)

def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

/-- WHATWG URL Standard Section 4.3 double-dot path segment check (includes `%2e%2e`). -/
def isWhatwgDoubleDotSeg (seg : List Nat) : Bool :=
  let low := listToLower seg
  listEq low [46, 46] ||
  listEq low [46, 37, 50, 101] ||
  listEq low [37, 50, 101, 46] ||
  listEq low [37, 50, 101, 37, 50, 101]

def splitSlashAux (cur : List Nat) : List Nat → List (List Nat)
  | [] => [revAcc cur []]
  | c :: cs =>
    cond (Nat.beq c 47)
      (revAcc cur [] :: splitSlashAux [] cs)
      (splitSlashAux (c :: cur) cs)

def splitBySlash (s : List Nat) : List (List Nat) :=
  match s with
  | [] => []
  | c :: rest =>
    cond (Nat.beq c 47) (splitSlashAux [] rest) (splitSlashAux [] (c :: rest))

def dropLastSeg : List (List Nat) → List (List Nat)
  | [] => []
  | x :: rest =>
    match rest with
    | [] => []
    | y :: ys => x :: dropLastSeg (y :: ys)

def appendSeg : List (List Nat) → List Nat → List (List Nat)
  | [], seg => [seg]
  | x :: xs, seg => x :: appendSeg xs seg

def whatwgStackStep (stk : List (List Nat)) (seg : List Nat) : List (List Nat) :=
  cond (isWhatwgDoubleDotSeg seg) (dropLastSeg stk) (appendSeg stk seg)

def whatwgFoldSegs : List (List Nat) → List (List Nat) → List (List Nat)
  | stk, [] => stk
  | stk, seg :: segs => whatwgFoldSegs (whatwgStackStep stk seg) segs

def concatBytes : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => x :: concatBytes xs ys

def joinRestWithSlash : List (List Nat) → List Nat
  | [] => []
  | s :: ss => 47 :: concatBytes s (joinRestWithSlash ss)

def joinWithLeadingSlash : List (List Nat) → List Nat
  | [] => [47]
  | seg :: segs => 47 :: concatBytes seg (joinRestWithSlash segs)

def whatwgResolvePathnameSetter (mapped : List Nat) : List Nat :=
  joinWithLeadingSlash (whatwgFoldSegs [] (splitBySlash mapped))

/-- Canonical route prefixes and test byte sequences. -/
def webhooksLsPrefix : List Nat :=
  [47, 119, 101, 98, 104, 111, 111, 107, 115, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def checkoutLsPrefix : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def pPct252eWebhooksLs : List Nat :=
  [47, 112, 47, 37, 50, 53, 50, 101, 37, 50, 53, 50, 101, 47, 119, 101, 98, 104, 111, 111, 107, 115, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def pSplitNibbleWebhooksLs : List Nat :=
  [47, 112, 47, 37, 50, 53, 37, 51, 50, 37, 54, 53, 37, 50, 53, 37, 51, 50, 37, 54, 53, 47, 119, 101, 98, 104, 111, 111, 107, 115, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def checkoutPct6cLs : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 37, 54, 99, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def checkoutPct256cLs : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 37, 50, 53, 54, 99, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def checkoutSplit6cLs : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 37, 50, 53, 37, 51, 54, 37, 54, 51, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121]

def checkoutUpperSlashesLs : List Nat :=
  [47, 47, 65, 80, 73, 47, 86, 49, 47, 47, 67, 72, 69, 67, 75, 79, 85, 84, 47, 76, 69, 77, 79, 78, 83, 81, 85, 69, 69, 90, 89, 47]

def checkoutCollisionOther : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121, 95, 111, 116, 104, 101, 114]

def checkoutSubItem : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121, 47, 105, 116, 101, 109]

def sunsetSuffixPct252e : List Nat :=
  [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 108, 101, 109, 111, 110, 115, 113, 117, 101, 101, 122, 121, 47, 37, 50, 53, 50, 101, 37, 50, 53, 50, 101, 47, 114, 111, 117, 116, 101]

def triplePct25252e : List Nat :=
  [47, 37, 50, 53, 50, 53, 50, 101, 37, 50, 53, 50, 53, 50, 101, 47]

def quadPct2525252e : List Nat :=
  [47, 37, 50, 53, 50, 53, 50, 53, 50, 101, 47]

def quintPct25Chain : List Nat :=
  [47, 37, 50, 53, 50, 53, 50, 53, 50, 53, 50, 101, 47]

def encSlash1 : List Nat := [47, 97, 112, 105, 37, 50, 102, 118, 49]
def encSlash2 : List Nat := [47, 97, 112, 105, 37, 50, 53, 50, 102, 118, 49]
def encSlashSplit : List Nat := [47, 97, 112, 105, 37, 50, 53, 37, 51, 50, 37, 54, 54, 118, 49]
def encNull1 : List Nat := [47, 97, 112, 105, 47, 118, 49, 37, 48, 48]
def encNull2 : List Nat := [47, 97, 112, 105, 47, 118, 49, 37, 50, 53, 48, 48]
def encNullSplit : List Nat := [47, 97, 112, 105, 47, 118, 49, 37, 50, 53, 37, 51, 48, 37, 51, 48]
def malformedPctZZ : List Nat := [47, 97, 112, 105, 47, 118, 49, 47, 37, 90, 90]
def malformedPctTail : List Nat := [47, 97, 112, 105, 47, 118, 49, 47, 37, 50]
def benignHealthz : List Nat := [47, 104, 101, 97, 108, 116, 104, 122]
def benignRoute : List Nat := [47, 97, 112, 105, 47, 118, 49, 47, 99, 104, 101, 99, 107, 111, 117, 116, 47, 114, 111, 117, 116, 101]
def benignPct25 : List Nat := [47, 103, 111, 47, 49, 48, 48, 37, 50, 53, 45, 105, 110, 100, 105, 114, 105, 109]
def benignUtf8 : List Nat := [47, 116, 114, 47, 109, 37, 67, 51, 37, 66, 67, 104]

def isAnySunsetCanonical (canon : List Nat) : Bool :=
  isBoundaryPrefix canon checkoutLsPrefix || isBoundaryPrefix canon webhooksLsPrefix

def hardenedWorkerHttpStatus (raw : List Nat) : Nat :=
  cond (strictGuardRejects raw) 400
    (cond (isAnySunsetCanonical (strictCanonicalPath raw)) 410 404)

def hardenedD1Writes (raw : List Nat) : Nat :=
  cond (strictGuardRejects raw) 0
    (cond (isAnySunsetCanonical (strictCanonicalPath raw)) 1 0)

def hardenedDelegatesDownstream (raw : List Nat) : Bool :=
  cond (strictGuardRejects raw) false
    (!(isAnySunsetCanonical (strictCanonicalPath raw)))

def unpatchedPrefixFirstSunset (raw : List Nat) : Bool :=
  let stage2 := listToLower (unfoldAsciiHexPctOnce raw)
  listStartsWith stage2 checkoutLsPrefix || listStartsWith stage2 webhooksLsPrefix

def unpatchedD1Writes (raw : List Nat) : Nat :=
  cond (unpatchedPrefixFirstSunset raw) 1 0

/-- Left-associative Boolean disjunction helpers (`((a || b) || c)`). -/
theorem or_true_r (a : Bool) : (a || true) = true := by
  cases a with
  | true => rfl
  | false => rfl

theorem or_mid3 (a c : Bool) : (a || true || c) = true := by
  cases a with
  | true => rfl
  | false => rfl

theorem or_mid5_pos3 (a b d e : Bool) : (a || b || true || d || e) = true := by
  rw [or_true_r (a || b)]
  rfl

theorem or_mid5_pos4 (a b c e : Bool) : (a || b || c || true || e) = true := by
  rw [or_true_r (a || b || c)]
  rfl

theorem or_mid6_pos2 (a c d e f : Bool) : (a || true || c || d || e || f) = true := by
  rw [or_true_r a]
  rfl

/-- Theorem 1: Unpatched v26.45 Stage-2 misses `/p/%252e%252e/webhooks/lemonsqueezy`, while Stage-3 WHATWG setter collapses it to `/webhooks/lemonsqueezy`. -/
theorem thm01_unpatched_stage2_pct252e_misses_sunset_yet_whatwg_collapses :
    unpatchedPrefixFirstSunset pPct252eWebhooksLs = false ∧
    whatwgResolvePathnameSetter (listToLower (unfoldAsciiHexPctOnce pPct252eWebhooksLs)) = webhooksLsPrefix ∧
    isBoundaryPrefix (whatwgResolvePathnameSetter (listToLower (unfoldAsciiHexPctOnce pPct252eWebhooksLs))) webhooksLsPrefix = true :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

/-- Theorem 2: Unpatched v26.45 Stage-2 misses split-nibble `/p/%25%32%65%25%32%65/webhooks/lemonsqueezy`, while Stage-3 WHATWG setter collapses it to `/webhooks/lemonsqueezy`. -/
theorem thm02_unpatched_stage2_split_nibble_misses_sunset_yet_whatwg_collapses :
    unpatchedPrefixFirstSunset pSplitNibbleWebhooksLs = false ∧
    whatwgResolvePathnameSetter (listToLower (unfoldAsciiHexPctOnce pSplitNibbleWebhooksLs)) = webhooksLsPrefix ∧
    isBoundaryPrefix (whatwgResolvePathnameSetter (listToLower (unfoldAsciiHexPctOnce pSplitNibbleWebhooksLs))) webhooksLsPrefix = true :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

/-- Theorem 3: Single-pass hex unfolding misses double-hex `/api/v1/checkout/%256cemonsqueezy`, whereas 2-pass unfolding canonicalizes it to `/api/v1/checkout/lemonsqueezy`. -/
theorem thm03_unpatched_single_pass_misses_double_hex_sunset :
    isBoundaryPrefix (listToLower (unfoldAsciiHexPctOnce checkoutPct256cLs)) checkoutLsPrefix = false ∧
    isBoundaryPrefix (listToLower (unfoldAsciiHexPctOnce (unfoldAsciiHexPctOnce checkoutPct256cLs))) checkoutLsPrefix = true :=
  ⟨rfl, rfl⟩

/-- Theorem 4: Unpatched prefix-first sunset handler leaks 1 D1 WORM write on `/api/v1/checkout/lemonsqueezy/%252e%252e/route`, whereas hardened guard-first blocks with 400 and 0 writes. -/
theorem thm04_unpatched_suffix_traversal_triggers_spurious_d1_worm_write :
    unpatchedD1Writes sunsetSuffixPct252e = 1 ∧
    hardenedWorkerHttpStatus sunsetSuffixPct252e = 400 ∧
    hardenedD1Writes sunsetSuffixPct252e = 0 :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

/-- Theorem 5: Universal rejection of any raw control or invisible codepoint. -/
theorem thm05_strict_guard_rejects_any_raw_control_char (raw : List Nat)
    (h : hasControlOrInvisible raw = true) :
    strictCanonicalizeStatus raw = 400 := by
  unfold strictCanonicalizeStatus strictGuardRejects
  rw [h]
  rw [or_mid5_pos3]
  rfl

/-- Theorem 6: Universal rejection of any malformed wire percent escape (`%ZZ`, truncated `%2`). -/
theorem thm06_strict_guard_rejects_any_malformed_percent (raw : List Nat)
    (h : hasMalformedPercent raw = true) :
    strictCanonicalizeStatus raw = 400 := by
  unfold strictCanonicalizeStatus strictGuardRejects
  rw [h]
  rw [or_mid5_pos4]
  rfl

/-- Theorem 7: Universal dominance over single-pass traversal detection. -/
theorem thm07_strict_guard_dominates_single_pass_traversal (raw : List Nat)
    (h : hasStrictTraversalToken (listToLower raw) = true) :
    strictGuardRejects raw = true := by
  have hstep : stepViolation raw = true := by
    unfold stepViolation
    dsimp only
    rw [h]
    exact or_mid3 _ _
  have hfour : hasFourPassViolation raw = true := by
    unfold hasFourPassViolation
    dsimp only
    rw [hstep]
    rfl
  unfold strictGuardRejects
  rw [hfour]
  exact or_true_r _

/-- Theorem 8: Universal dominance over two-pass `%25` traversal unfolding. -/
theorem thm08_strict_guard_dominates_pct25_two_pass (raw : List Nat)
    (h : hasStrictTraversalToken (unfoldPct25Once (listToLower raw)) = true) :
    strictGuardRejects raw = true := by
  have hstep : stepViolation raw = true := by
    unfold stepViolation
    dsimp only
    rw [h]
    exact or_true_r _
  have hfour : hasFourPassViolation raw = true := by
    unfold hasFourPassViolation
    dsimp only
    rw [hstep]
    rfl
  unfold strictGuardRejects
  rw [hfour]
  exact or_true_r _

/-- Theorem 9: Universal dominance over split-nibble RFC 3986 hex unfolding. -/
theorem thm09_strict_guard_dominates_split_nibble_pass (raw : List Nat)
    (h : hasStrictTraversalToken (listToLower (unfoldAsciiHexPctOnce raw)) = true) :
    strictGuardRejects raw = true := by
  have hstep1 : stepViolation (unfoldAsciiHexPctOnce raw) = true := by
    unfold stepViolation
    dsimp only
    rw [h]
    exact or_mid3 _ _
  have hfour : hasFourPassViolation raw = true := by
    unfold hasFourPassViolation
    dsimp only
    rw [hstep1]
    exact or_mid6_pos2 _ _ _ _ _
  unfold strictGuardRejects
  rw [hfour]
  exact or_true_r _

/-- Theorem 10: Hardened guard blocks both parser-differential bypasses with HTTP 400, 0 D1 writes, and 0 downstream delegation. -/
theorem thm10_strict_guard_blocks_parser_differential_pct252e_and_split_nibble :
    hardenedWorkerHttpStatus pPct252eWebhooksLs = 400 ∧
    hardenedD1Writes pPct252eWebhooksLs = 0 ∧
    hardenedDelegatesDownstream pPct252eWebhooksLs = false ∧
    hardenedWorkerHttpStatus pSplitNibbleWebhooksLs = 400 ∧
    hardenedD1Writes pSplitNibbleWebhooksLs = 0 ∧
    hardenedDelegatesDownstream pSplitNibbleWebhooksLs = false :=
  ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩

/-- Theorem 11: Hardened guard blocks triple (`%25252e`), quadruple (`%2525252e`), and 5+ deep `%25` chains. -/
theorem thm11_strict_guard_blocks_triple_quadruple_and_deep_pct25_chains :
    strictCanonicalizeStatus triplePct25252e = 400 ∧
    strictCanonicalizeStatus quadPct2525252e = 400 ∧
    strictCanonicalizeStatus quintPct25Chain = 400 :=
  ⟨rfl, ⟨rfl, rfl⟩⟩

/-- Theorem 12: Hardened guard blocks single/double/split-nibble encoded slashes (`%2f`), null bytes (`%00`), and malformed percent escapes. -/
theorem thm12_strict_guard_blocks_encoded_slashes_and_encoded_null_bytes :
    strictCanonicalizeStatus encSlash1 = 400 ∧
    strictCanonicalizeStatus encSlash2 = 400 ∧
    strictCanonicalizeStatus encSlashSplit = 400 ∧
    strictCanonicalizeStatus encNull1 = 400 ∧
    strictCanonicalizeStatus encNull2 = 400 ∧
    strictCanonicalizeStatus encNullSplit = 400 ∧
    strictCanonicalizeStatus malformedPctZZ = 400 ∧
    strictCanonicalizeStatus malformedPctTail = 400 :=
  ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩

/-- Theorem 13: Single-hex, double-hex, split-nibble-hex, and multi-slash uppercase sunset routes all converge to `/api/v1/checkout/lemonsqueezy` and enforce 410 + 1 WORM row. -/
theorem thm13_strict_guard_canonicalizes_single_double_and_split_hex_sunset_to_410 :
    strictCanonicalPath checkoutPct6cLs = checkoutLsPrefix ∧
    strictCanonicalPath checkoutPct256cLs = checkoutLsPrefix ∧
    strictCanonicalPath checkoutSplit6cLs = checkoutLsPrefix ∧
    strictCanonicalPath checkoutUpperSlashesLs = checkoutLsPrefix ∧
    hardenedWorkerHttpStatus checkoutPct6cLs = 410 ∧
    hardenedWorkerHttpStatus checkoutPct256cLs = 410 ∧
    hardenedWorkerHttpStatus checkoutSplit6cLs = 410 ∧
    hardenedWorkerHttpStatus checkoutUpperSlashesLs = 410 ∧
    hardenedD1Writes checkoutPct256cLs = 1 :=
  ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩⟩⟩⟩

/-- Theorem 14: Segment-boundary prefix eliminates false-positive prefix collision (`/lemonsqueezy_other` -> 404) while matching exact and child subpaths (`410`). -/
theorem thm14_boundary_prefix_prevents_false_collision :
    hardenedWorkerHttpStatus checkoutCollisionOther = 404 ∧
    hardenedD1Writes checkoutCollisionOther = 0 ∧
    hardenedWorkerHttpStatus checkoutLsPrefix = 410 ∧
    hardenedWorkerHttpStatus checkoutSubItem = 410 :=
  ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩

/-- Theorem 15: Universal WORM-safety and delegation-safety on every rejected pathname. -/
theorem thm15_universal_zero_d1_writes_and_zero_delegation_when_rejected (raw : List Nat)
    (h : strictGuardRejects raw = true) :
    hardenedD1Writes raw = 0 ∧ hardenedDelegatesDownstream raw = false := by
  refine ⟨?_, ?_⟩
  · unfold hardenedD1Writes
    rw [h]
    rfl
  · unfold hardenedDelegatesDownstream
    rw [h]
    rfl

/-- Theorem 16: Benign ASCII, `%25` literal percent, and UTF-8 multi-byte routes succeed (`200`) with zero false positives. -/
theorem thm16_benign_routes_and_utf8_preserved_zero_false_positive :
    strictCanonicalizeStatus benignHealthz = 200 ∧
    strictCanonicalizeStatus benignRoute = 200 ∧
    strictCanonicalizeStatus benignPct25 = 200 ∧
    strictCanonicalizeStatus benignUtf8 = 200 ∧
    strictCanonicalPath benignHealthz = benignHealthz ∧
    strictCanonicalPath benignRoute = benignRoute :=
  ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, ⟨rfl, rfl⟩⟩⟩⟩⟩

#print axioms thm01_unpatched_stage2_pct252e_misses_sunset_yet_whatwg_collapses
#print axioms thm02_unpatched_stage2_split_nibble_misses_sunset_yet_whatwg_collapses
#print axioms thm03_unpatched_single_pass_misses_double_hex_sunset
#print axioms thm04_unpatched_suffix_traversal_triggers_spurious_d1_worm_write
#print axioms thm05_strict_guard_rejects_any_raw_control_char
#print axioms thm06_strict_guard_rejects_any_malformed_percent
#print axioms thm07_strict_guard_dominates_single_pass_traversal
#print axioms thm08_strict_guard_dominates_pct25_two_pass
#print axioms thm09_strict_guard_dominates_split_nibble_pass
#print axioms thm10_strict_guard_blocks_parser_differential_pct252e_and_split_nibble
#print axioms thm11_strict_guard_blocks_triple_quadruple_and_deep_pct25_chains
#print axioms thm12_strict_guard_blocks_encoded_slashes_and_encoded_null_bytes
#print axioms thm13_strict_guard_canonicalizes_single_double_and_split_hex_sunset_to_410
#print axioms thm14_boundary_prefix_prevents_false_collision
#print axioms thm15_universal_zero_d1_writes_and_zero_delegation_when_rejected
#print axioms thm16_benign_routes_and_utf8_preserved_zero_false_positive

end Konu4SiblingWorkersGuard
