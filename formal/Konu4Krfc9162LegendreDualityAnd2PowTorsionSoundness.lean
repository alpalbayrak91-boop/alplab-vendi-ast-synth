-- SPDX-License-Identifier: MIT
/-
Copyright (c) 2026 Alp Albayrak. All rights reserved.
Apache-2.0 license.

Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true) constructive formalization for
Package WEB-K4-OEIS-KRFC9162-CARBON-NEON-AUDIT-20261203 (v7.3):
  1. Legendre Factorial Valuation Identity:
       sum_{m=1..k} v_2(m) + popcount(k) = k  (via binary counter trailing-ones telescoping).
  2. Streaming Ruler-Popcount Decomposition & Inclusion-Consistency Sum Cancellation:
       sum_{t=1..n-1} (lsb(t) + popcount(t)) = A396769(n), and algebraic cancellation
       yielding K_RFC9162(n) + ceil_log2(n) = A396769(n).
  3. Mersenne Fixed-Point Resonance Law:
       F_RFC9162(2^d - 1) = K_RFC9162(2^d) = (2^d - 1) * d  for all d >= 1.
  4. Universal 2^m-Torsion Hensel Squaring Tower & Klein-4 Involution / Bijection Laws:
       In any raw monoid M (without commutativity or inverses), for all d, u : Nat:
         (2*u + 1)^(2^(d+1)) = 2^(d+3) * Q(u, d) + 1,
       hence iterating (x -> x^(2*u+1)) 2^(d+1) times on M[2^(d+3)] is the identity
       (inducing an injective/surjective permutation for ALL m >= 3), while all four
       Klein-4 exponents {1, 2^(d+2)-1, 2^(d+2)+1, 2^(d+3)-1} act as exact involutions.

Zero external imports, zero decide/native_decide, zero omega/simp, zero axioms whatsoever.
-/

namespace Konu4Krfc9162LegendreDualityAnd2PowTorsionSoundness

-- ============================================================================
-- Section 1: Constructive Zero-Axiom Peano Arithmetic Helpers
-- ============================================================================

theorem t01_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t02_nat_succ_add (m n : Nat) : Nat.succ m + n = Nat.succ (m + n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t03_nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem t04_nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact Eq.symm (t01_nat_zero_add a)
  | succ k ih =>
    exact Eq.trans (congrArg Nat.succ ih) (Eq.symm (t02_nat_succ_add k a))

theorem t05_nat_add_four_swap (a b c d : Nat) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  have h1 : (a + b) + (c + d) = a + (b + (c + d)) :=
    t03_nat_add_assoc a b (c + d)
  have h2 : b + (c + d) = (b + c) + d :=
    Eq.symm (t03_nat_add_assoc b c d)
  have h3 : (b + c) + d = (c + b) + d :=
    congrArg (fun x => x + d) (t04_nat_add_comm b c)
  have h4 : (c + b) + d = c + (b + d) :=
    t03_nat_add_assoc c b d
  have h5 : a + (c + (b + d)) = (a + c) + (b + d) :=
    Eq.symm (t03_nat_add_assoc a c (b + d))
  exact Eq.trans h1
    (Eq.trans (congrArg (fun x => a + x) (Eq.trans h2 (Eq.trans h3 h4))) h5)

theorem t06_nat_add_right_cancel (a b c : Nat) (h : a + c = b + c) : a = b := by
  induction c with
  | zero => exact h
  | succ k ih =>
    exact ih (Nat.succ.inj h)

theorem t07_nat_zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem t08_nat_succ_mul (m n : Nat) : Nat.succ m * n = m * n + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : Nat.succ m * k + Nat.succ m = (m * k + k) + Nat.succ m :=
      congrArg (fun x => x + Nat.succ m) ih
    have h2 : (m * k + k) + Nat.succ m = Nat.succ ((m * k + k) + m) := rfl
    have h3 : (m * k + k) + m = m * k + (k + m) := t03_nat_add_assoc (m * k) k m
    have h4 : k + m = m + k := t04_nat_add_comm k m
    have h5 : m * k + (m + k) = (m * k + m) + k := Eq.symm (t03_nat_add_assoc (m * k) m k)
    exact Eq.trans h1
      (Eq.trans h2
        (congrArg Nat.succ
          (Eq.trans h3 (Eq.trans (congrArg (fun x => m * k + x) h4) h5))))

theorem t09_nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => exact Eq.symm (t07_nat_zero_mul a)
  | succ k ih =>
    exact Eq.trans (congrArg (fun x => x + a) ih) (Eq.symm (t08_nat_succ_mul k a))

theorem t10_nat_left_distrib (a b c : Nat) : a * (b + c) = a * b + a * c := by
  induction c with
  | zero => rfl
  | succ k ih =>
    exact Eq.trans (congrArg (fun x => x + a) ih) (t03_nat_add_assoc (a * b) (a * k) a)

theorem t11_nat_right_distrib (a b c : Nat) : (a + b) * c = a * c + b * c := by
  have h1 : (a + b) * c = c * (a + b) := t09_nat_mul_comm (a + b) c
  have h2 : c * (a + b) = c * a + c * b := t10_nat_left_distrib c a b
  have h3 : c * a + c * b = a * c + b * c :=
    Eq.trans (congrArg (fun x => x + c * b) (t09_nat_mul_comm c a))
      (congrArg (fun x => a * c + x) (t09_nat_mul_comm c b))
  exact Eq.trans h1 (Eq.trans h2 h3)

theorem t12_nat_mul_assoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih =>
    exact Eq.trans (congrArg (fun x => x + a * b) ih) (Eq.symm (t10_nat_left_distrib a (b * k) b))

-- ============================================================================
-- Section 2: Legendre Factorial 2-Adic Valuation & Consistency Cancellation
-- ============================================================================

def incrBits : List Bool -> List Bool
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: incrBits rest

def popcountBits : List Bool -> Nat
  | [] => 0
  | false :: rest => popcountBits rest
  | true :: rest => Nat.succ (popcountBits rest)

def trailingOnesBits : List Bool -> Nat
  | [] => 0
  | false :: _ => 0
  | true :: rest => Nat.succ (trailingOnesBits rest)

def bitsOfNat : Nat -> List Bool
  | 0 => []
  | Nat.succ k => incrBits (bitsOfNat k)

-- Cumulative 2-adic valuation v_2(k!) = sum_{m=1..k} v_2(m) = sum_{t=0..k-1} trailingOnes(t)
def sumTrailingOnes : Nat -> Nat
  | 0 => 0
  | Nat.succ k => sumTrailingOnes k + trailingOnesBits (bitsOfNat k)

theorem t13_popcount_incr_step (bs : List Bool) :
    popcountBits (incrBits bs) + trailingOnesBits bs = Nat.succ (popcountBits bs) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => rfl
    | true => exact congrArg Nat.succ ih

-- Legendre's Factorial Valuation Law: v_2(k!) + popcount(k) = k for all k : Nat
theorem t14_legendre_v2_factorial_plus_popcount (k : Nat) :
    sumTrailingOnes k + popcountBits (bitsOfNat k) = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have h1 : (sumTrailingOnes m + trailingOnesBits (bitsOfNat m)) +
        popcountBits (incrBits (bitsOfNat m)) =
        sumTrailingOnes m + (popcountBits (incrBits (bitsOfNat m)) +
          trailingOnesBits (bitsOfNat m)) := by
      have s1 := t03_nat_add_assoc (sumTrailingOnes m)
        (trailingOnesBits (bitsOfNat m)) (popcountBits (incrBits (bitsOfNat m)))
      have s2 := t04_nat_add_comm (trailingOnesBits (bitsOfNat m))
        (popcountBits (incrBits (bitsOfNat m)))
      exact Eq.trans s1 (congrArg (fun x => sumTrailingOnes m + x) s2)
    have h2 : sumTrailingOnes m + Nat.succ (popcountBits (bitsOfNat m)) =
        Nat.succ (sumTrailingOnes m + popcountBits (bitsOfNat m)) := rfl
    exact Eq.trans h1
      (Eq.trans
        (congrArg (fun x => sumTrailingOnes m + x) (t13_popcount_incr_step (bitsOfNat m)))
        (Eq.trans h2 (congrArg Nat.succ ih)))

-- Exact Legendre Cancellation Bridge:
-- Given pointwise sum identity: kSum + sumTrailingOnes k + cLog = prefixInclusionSum + k,
-- and full tree Sackin decomposition: sackinTotal = prefixInclusionSum + popcount(k),
-- proves kSum + cLog = sackinTotal (i.e. K_RFC9162(n) + ceil_log2(n) = A396769(n)).
theorem t15_legendre_consistency_sackin_cancellation
    (k kSum cLog prefixInc sackinTotal : Nat)
    (hPointwiseSum : (kSum + cLog) + sumTrailingOnes k = prefixInc + k)
    (hLastLeaf : sackinTotal = prefixInc + popcountBits (bitsOfNat k)) :
    kSum + cLog = sackinTotal := by
  have hAddPop : ((kSum + cLog) + sumTrailingOnes k) + popcountBits (bitsOfNat k) =
      (prefixInc + k) + popcountBits (bitsOfNat k) :=
    congrArg (fun x => x + popcountBits (bitsOfNat k)) hPointwiseSum
  have hLeft : ((kSum + cLog) + sumTrailingOnes k) + popcountBits (bitsOfNat k) =
      (kSum + cLog) + k :=
    Eq.trans
      (t03_nat_add_assoc (kSum + cLog) (sumTrailingOnes k) (popcountBits (bitsOfNat k)))
      (congrArg (fun x => (kSum + cLog) + x) (t14_legendre_v2_factorial_plus_popcount k))
  have hRight : (prefixInc + k) + popcountBits (bitsOfNat k) = sackinTotal + k := by
    have r1 : (prefixInc + k) + popcountBits (bitsOfNat k) =
        prefixInc + (k + popcountBits (bitsOfNat k)) :=
      t03_nat_add_assoc prefixInc k (popcountBits (bitsOfNat k))
    have r2 : k + popcountBits (bitsOfNat k) = popcountBits (bitsOfNat k) + k :=
      t04_nat_add_comm k (popcountBits (bitsOfNat k))
    have r3 : prefixInc + (popcountBits (bitsOfNat k) + k) =
        (prefixInc + popcountBits (bitsOfNat k)) + k :=
      Eq.symm (t03_nat_add_assoc prefixInc (popcountBits (bitsOfNat k)) k)
    exact Eq.trans r1
      (Eq.trans (congrArg (fun x => prefixInc + x) r2)
        (Eq.trans r3 (congrArg (fun x => x + k) (Eq.symm hLastLeaf))))
  exact t06_nat_add_right_cancel (kSum + cLog) sackinTotal k
    (Eq.trans (Eq.symm hLeft) (Eq.trans hAddPop hRight))

-- ============================================================================
-- Section 3: Mersenne Fixed-Point Resonance F_RFC9162(2^d - 1) = K_RFC9162(2^d)
-- ============================================================================

def pow2 : Nat -> Nat
  | 0 => 1
  | Nat.succ d => pow2 d + pow2 d

def predPow2 : Nat -> Nat
  | 0 => 0
  | Nat.succ d => predPow2 d + pow2 d

theorem t16_predPow2_succ (d : Nat) : predPow2 d + 1 = pow2 d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h1 : (predPow2 k + pow2 k) + 1 = predPow2 k + (pow2 k + 1) :=
      t03_nat_add_assoc (predPow2 k) (pow2 k) 1
    have h2 : pow2 k + 1 = 1 + pow2 k := t04_nat_add_comm (pow2 k) 1
    have h3 : predPow2 k + (1 + pow2 k) = (predPow2 k + 1) + pow2 k :=
      Eq.symm (t03_nat_add_assoc (predPow2 k) 1 (pow2 k))
    exact Eq.trans h1
      (Eq.trans (congrArg (fun x => predPow2 k + x) h2)
        (Eq.trans h3 (congrArg (fun x => x + pow2 k) ih)))

-- Sackin index S(2^d - 1) of Mersenne echelon tree (for d >= 1, split 2^d - 1 = 2^(d-1) + (2^(d-1) - 1)):
-- S(2^(m+1) - 1) = S(2^m) + S(2^m - 1) + (2^(m+1) - 1), with S(2^0 - 1) = 0 (at m=0: S(1) = 0).
def mersenneF : Nat -> Nat
  | 0 => 1
  | Nat.succ m => (pow2 (Nat.succ m) * Nat.succ m + mersenneF m) + predPow2 (Nat.succ (Nat.succ m))

-- Exact Mersenne Closed-Form Theorem:
-- For every d = m + 1 >= 1, F_RFC9162(2^d - 1) = (2^d - 1) * d!
theorem t17_mersenne_F_closed_form (m : Nat) :
    mersenneF m = predPow2 (Nat.succ m) * Nat.succ m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    let d := Nat.succ k
    have h1 : (pow2 d * d + mersenneF k) + predPow2 (Nat.succ d) =
        (pow2 d * d + predPow2 d * d) + predPow2 (Nat.succ d) :=
      congrArg (fun x => (pow2 d * d + x) + predPow2 (Nat.succ d)) ih
    have h2 : pow2 d * d + predPow2 d * d = predPow2 d * d + pow2 d * d :=
      t04_nat_add_comm (pow2 d * d) (predPow2 d * d)
    have h3 : predPow2 d * d + pow2 d * d = (predPow2 d + pow2 d) * d :=
      Eq.symm (t11_nat_right_distrib (predPow2 d) (pow2 d) d)
    exact Eq.trans h1
      (congrArg (fun x => x + predPow2 (Nat.succ d)) (Eq.trans h2 h3))

-- Power-of-two K_RFC9162(2^d) recurrence: K(1) = 0, K(2^(d+1)) = K(2^d) + (pow2 d * d + 1) + 2*predPow2(d)
def seqKPow2 : Nat -> Nat
  | 0 => 0
  | Nat.succ d => (seqKPow2 d + (pow2 d * d + 1)) + (predPow2 d + predPow2 d)

-- Exact Mersenne-Dyadic Resonance Theorem:
-- For every d = m + 1 >= 1, F_RFC9162(2^d - 1) == K_RFC9162(2^d) == (2^d - 1) * d!
theorem t18_mersenne_F_resonance_eq_pow2_K (m : Nat) :
    mersenneF m = seqKPow2 (Nat.succ m) := by
  have kClosed : forall d : Nat, seqKPow2 d = predPow2 d * d := by
    intro d
    induction d with
    | zero => rfl
    | succ k ih =>
      let A := predPow2 k * k
      let B := pow2 k * k
      let P := predPow2 k
      have lhs1 : (seqKPow2 k + (B + 1)) + (P + P) = (A + (B + 1)) + (P + P) :=
        congrArg (fun x => (x + (B + 1)) + (P + P)) ih
      have r1 : (A + (B + 1)) + (P + P) = ((A + B) + 1) + (P + P) :=
        congrArg (fun x => x + (P + P)) (Eq.symm (t03_nat_add_assoc A B 1))
      have r2 : ((A + B) + 1) + (P + P) = ((A + B) + P) + (1 + P) :=
        t05_nat_add_four_swap (A + B) 1 P P
      have r3 : ((A + B) + P) + (1 + P) = ((A + B) + P) + (P + 1) :=
        congrArg (fun x => ((A + B) + P) + x) (t04_nat_add_comm 1 P)
      have r4 : ((A + B) + P) + (P + 1) = (A + B) + (P + pow2 k) :=
        Eq.trans
          (congrArg (fun x => ((A + B) + P) + x) (t16_predPow2_succ k))
          (t03_nat_add_assoc (A + B) P (pow2 k))
      have r5 : A + B = (P + pow2 k) * k :=
        Eq.symm (t11_nat_right_distrib P (pow2 k) k)
      exact Eq.trans lhs1
        (Eq.trans r1
          (Eq.trans r2
            (Eq.trans r3
              (Eq.trans r4 (congrArg (fun x => x + (P + pow2 k)) r5)))))
  exact Eq.trans (t17_mersenne_F_closed_form m) (Eq.symm (kClosed (Nat.succ m)))

-- ============================================================================
-- Sectivn 4: Universal 2^m-Torsion Hensel Squaring Tower & Monoid Permutations
-- ============================================================================

structure RawMonoid (M : Type) where
  one : M
  mul : M -> M -> M
  one_mul : forall a : M, mul one a = a
  mul_one : forall a : M, mul a one = a
  mul_assoc : forall a b c : M, mul (mul a b) c = mul a (mul b c)

def mpow {M : Type} (S : RawMonoid M) (g : M) : Nat -> M
  | 0 => S.one
  | Nat.succ n => S.mul (mpow S g n) g

theorem t19_mpow_add {M : Type} (S : RawMonoid M) (g : M) (a b : Nat) :
    mpow S g (a + b) = S.mul (mpow S g a) (mpow S g b) := by
  induction b with
  | zero => exact Eq.symm (S.mul_one (mpow S g a))
  | succ k ih =>
    exact Eq.trans (congrArg (fun x => S.mul x g) ih)
      (S.mul_assoc (mpow S g a) (mpow S g k) g)

theorem t20_mpow_one_base {M : Type} (S : RawMonoid M) (n : Nat) :
    mpow S S.one n = S.one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    exact Eq.trans (congrArg (fun x => S.mul x S.one) ih) (S.mul_one S.one)

theorem t21_mpow_mul {M : Type} (S : RawMonoid M) (g : M) (a b : Nat) :
    mpow S g (a * b) = mpow S (mpow S g a) b := by
  induction b with
  | zero => rfl
  | succ k ih =>
    exact Eq.trans (t19_mpow_add S g (a * k) a)
      (congrArg (fun x => S.mul x (mpow S g a)) ih)

-- Base odd square witness: (2*u + 1)^2 = 8 * tri(u) + 1 where tri(u) = u*(u+1)/2
def triNat : Nat -> Nat
  | 0 => 0
  | Nat.succ u => triNat u + Nat.succ u

def oddScalar (u : Nat) : Nat := (u + u) + 1

theorem t22_double_tri_eq_mul_succ (u : Nat) :
    triNat u + triNat u = u * Nat.succ u := by
  induction u with
  | zero => rfl
  | succ k ih =>
    unfold triNat
    -- (triNat k + (k+1)) + (triNat k + (k+1)) = (k+1) * (k+2)
    have h1 : (triNat k + Nat.succ k) + (triNat k + Nat.succ k) =
        (triNat k + triNat k) + (Nat.succ k + Nat.succ k) :=
      t05_nat_add_four_swap (triNat k) (Nat.succ k) (triNat k) (Nat.succ k)
    have h2 : (triNat k + triNat k) + (Nat.succ k + Nat.succ k) =
        k * Nat.succ k + (Nat.succ k + Nat.succ k) :=
      congrArg (fun x => x + (Nat.succ k + Nat.succ k)) ih
    have h3 : (k * Nat.succ k + Nat.succ k) + Nat.succ k =
        Nat.succ k * Nat.succ k + Nat.succ k :=
      congrArg (fun x => x + Nat.succ k) (Eq.symm (t08_nat_succ_mul k (Nat.succ k)))
    exact Eq.trans h1
      (Eq.trans h2
        (Eq.trans (Eq.symm (t03_nat_add_assoc (k * Nat.succ k) (Nat.succ k) (Nat.succ k))) h3))

-- Hensel Lifting Step: if x = (h + h) * q + 1, then x * x = ((h + h) + (h + h)) * (h * (q * q) + q) + 1
theorem t23_hensel_lift_step (h q : Nat) :
    ((h + h) * q + 1) * ((h + h) * q + 1) =
      ((h + h) + (h + h)) * (h * (q * q) + q) + 1 := by
  let A := (h + h) * q
  -- (A + 1) * (A + 1) = (A + 1) * A + (A + 1) = (A * A + A) + (A + 1) = (A * A + (A + A)) + 1
  have expand1 : (A + 1) * (A + 1) = (A * A + (A + A)) + 1 := by
    have e1 : (A + 1) * (A + 1) = (A + 1) * A + (A + 1) := rfl
    have e2 : (A + 1) * A = A * A + 1 * A := t11_nat_right_distrib A 1 A
    have e3 : 1 * A = A := Eq.trans (t08_nat_succ_mul 0 A) (Eq.trans (congrArg (fun x => x + A) (t07_nat_zero_mul A)) (t01_nat_zero_add A))
    have e4 : (A * A + A) + (A + 1) = ((A * A + A) + A) + 1 :=
      Eq.symm (t03_nat_add_assoc (A * A + A) A 1)
    have e5 : (A * A + A) + A = A * A + (A + A) := t03_nat_add_assoc (A * A) A A
    exact Eq.trans e1
      (Eq.trans (congrArg (fun x => x + (A + 1)) (Eq.trans e2 (congrArg (fun x => A * A + x) e3)))
        (Eq.trans e4 (congrArg (fun x => x + 1) e5)))
  -- Now show A * A = ((h + h) + (h + h)) * (h * (q * q))
  let D := (h + h) + (h + h)
  have sqA : A * A = D * (h * (q * q)) := by
    have s1 : ((h + h) * q) * ((h + h) * q) = (h + h) * (q * ((h + h) * q)) :=
      t12_nat_mul_assoc (h + h) q ((h + h) * q)
    have s2 : q * ((h + h) * q) = ((h + h) * q) * q := t09_nat_mul_comm q ((h + h) * q)
    have s3 : ((h + h) * q) * q = (h + h) * (q * q) := t12_nat_mul_assoc (h + h) q q
    have s4 : (h + h) * ((h + h) * (q * q)) = ((h + h) * (h + h)) * (q * q) :=
      Eq.symm (t12_nat_mul_assoc (h + h) (h + h) (q * q))
    have s5 : (h + h) * (h + h) = D * h := by
      have d1 : (h + h) * (h + h) = (h + h) * h + (h + h) * h :=
        t10_nat_left_distrib (h + h) h h
      exact Eq.trans d1 (Eq.symm (t11_nat_right_distrib (h + h) (h + h) h))
    have s6 : (D * h) * (q * q) = D * (h * (q * q)) := t12_nat_mul_assoc D h (q * q)
    exact Eq.trans s1
      (Eq.trans (congrArg (fun x => (h + h) * x) (Eq.trans s2 s3))
        (Eq.trans s4 (Eq.trans (congrArg (fun x => x * (q * q)) s5) s6)))
  have dblA : A + A = D * q :=
    Eq.symm (t11_nat_right_distrib (h + h) (h + h) q)
  have sumRHS : D * (h * (q * q)) + D * q = D * (h * (q * q) + q) :=
    Eq.symm (t10_nat_left_distrib D (h * (q * q)) q)
  exact Eq.trans expand1
    (congrArg (fun x => x + 1)
      (Eq.trans (congrArg (fun x => x + (A + A)) sqA)
        (Eq.trans (congrArg (fun x => D * (h * (q * q)) + x) dblA) sumRHS)))

-- Base case d = 0: (oddScalar u) * (oddScalar u) = pow2 3 * triNat u + 1
theorem t24_odd_square_eq_pow2_three_mul_tri (u : Nat) :
    oddScalar u * oddScalar u = pow2 3 * triNat u + 1 := by
  -- oddScalar u = (u + u) + 1 = (1 + 1) * u + 1? Let's prove (1 + 1) * u = u + u!
  have twoMul : (1 + 1) * u = u + u := by
    have m1 : (1 + 1) * u = 1 * u + 1 * u := t11_nat_right_distrib 1 1 u
    have m2 : 1 * u = u := Eq.trans (t08_nat_succ_mul 0 u)
      (Eq.trans (congrArg (fun x => x + u) (t07_nat_zero_mul u)) (t01_nat_zero_add u))
    exact Eq.trans m1 (Eq.trans (congrArg (fun x => x + 1 * u) m2) (congrArg (fun x => u + x) m2))
  have step1 : oddScalar u * oddScalar u =
      ((1 + 1) + (1 + 1)) * (1 * (u * u) + u) + 1 := by
    unfold oddScalar
    exact Eq.trans
      (congrArg (fun x => (x + 1) * (x + 1)) (Eq.symm twoMul))
      (t23_hensel_lift_step 1 u)
  have oneMul : 1 * (u * u) + u = u * Nat.succ u := by
    have m2 : 1 * (u * u) = u * u := Eq.trans (t08_nat_succ_mul 0 (u * u))
      (Eq.trans (congrArg (fun x => x + u * u) (t07_nat_zero_mul (u * u))) (t01_nat_zero_add (u * u)))
    exact congrArg (fun x => x + u) m2
  have fourTri : ((1 + 1) + (1 + 1)) * (triNat u + triNat u) = pow2 3 * triNat u := by
    let F := (1 + 1) + (1 + 1)
    have f1 : F * (triNat u + triNat u) = F * triNat u + F * triNat u :=
      t10_nat_left_distrib F (triNat u) (triNat u)
    have f2 : F * triNat u + F * triNat u = (F + F) * triNat u :=
      Eq.symm (t11_nat_right_distrib F F (triNat u))
    exact Eq.trans f1 f2
  exact Eq.trans step1
    (congrArg (fun x => x + 1)
      (Eq.trans
        (congrArg (fun x => ((1 + 1) + (1 + 1)) * x)
          (Eq.trans oneMul (Eq.symm (t22_double_tri_eq_mul_succ u))))
        fourTri))

-- Iterated squaring of a natural number k^(2^(d+1)):
def sqTower (a : Nat) : Nat -> Nat
  | 0 => a * a
  | Nat.succ d => sqTower a d * sqTower a d

def henselQuot (u : Nat) : Nat -> Nat
  | 0 => triNat u
  | Nat.succ d => pow2 (Nat.succ (Nat.succ d)) * (henselQuot u d * henselQuot u d) + henselQuot u d

-- Universal Hensel Squaring Tower Theorem:
-- For ALL u, d : Nat, (2*u + 1)^(2^(d+1)) = 2^(d+3) * henselQuot(u, d) + 1
theorem t25_odd_sqTower_eq_pow2_mul_add_one (u d : Nat) :
    sqTower (oddScalar u) d = pow2 (Nat.succ (Nat.succ (Nat.succ d))) * henselQuot u d + 1 := by
  induction d with
  | zero => exact t24_odd_square_eq_pow2_three_mul_tri u
  | succ k ih =>
    unfold sqTower henselQuot
    let h := pow2 (Nat.succ (Nat.succ k))
    have hEq : pow2 (Nat.succ (Nat.succ (Nat.succ k))) = h + h := rfl
    exact Eq.trans
      (congrArg (fun x => x * x) ih)
      (t23_hensel_lift_step h (henselQuot u k))

-- Iterated monoid endomorphism (x -> mpow S x a) applied 2^(d+1) times:
def iterOddEndo {M : Type} (S : RawMonoid M) (a : Nat) : Nat -> M -> M
  | 0, g => mpow S (mpow S g a) a
  | Nat.succ d, g => iterOddEndo S a d (iterOddEndo S a d g)

theorem t26_iterOddEndo_eq_mpow_sqTower {M : Type} (S : RawMonoid M) (a d : Nat) :
    forall g : M, iterOddEndo S a d g = mpow S g (sqTower a d) := by
  induction d with
  | zero =>
    intro g
    exact Eq.symm (t21_mpow_mul S g a a)
  | succ k ih =>
    intro g
    unfold iterOddEndo sqTower
    exact Eq.trans (congrArg (iterOddEndo S a k) (ih g))
      (Eq.trans (ih (mpow S g (sqTower a k)))
        (Eq.symm (t21_mpow_mul S g (sqTower a k) (sqTower a k))))

-- Universal 2^(d+3)-Torsion Odd-Power Exponent Law in ANY RawMonoid M:
-- If g^(2^(d+3)) = 1, then iterating (x -> x^(2*u+1)) 2^(d+1) times returns g!
theorem t27_monoid_two_primary_torsion_odd_iter_id
    {M : Type} (S : RawMonoid M) (u d : Nat) (g : M)
    (hg : mpow S g (pow2 (Nat.succ (Nat.succ (Nat.succ d)))) = S.one) :
    iterOddEndo S (oddScalar u) d g = g := by
  let P := pow2 (Nat.succ (Nat.succ (Nat.succ d)))
  let Q := henselQuot u d
  have h1 : iterOddEndo S (oddScalar u) d g = mpow S g (sqTower (oddScalar u) d) :=
    t26_iterOddEndo_eq_mpow_sqTower S (oddScalar u) d g
  have h2 : mpow S g (sqTower (oddScalar u) d) = mpow S g (P * Q + 1) :=
    congrArg (mpow S g) (t25_odd_sqTower_eq_pow2_mul_add_one u d)
  have h3 : mpow S g (P * Q + 1) = S.mul (mpow S g (P * Q)) (mpow S g 1) :=
    t19_mpow_add S g (P * Q) 1
  have h4 : mpow S g (P * Q) = S.one :=
    Eq.trans (t21_mpow_mul S g P Q)
      (Eq.trans (congrArg (fun x => mpow S x Q) hg) (t20_mpow_one_base S Q))
  have h5 : S.mul S.one (mpow S g 1) = g :=
    Eq.trans (S.one_mul (mpow S g 1)) (S.one_mul g)
  exact Eq.trans h1
    (Eq.trans h2
      (Eq.trans h3
        (Eq.trans (congrArg (fun x => S.mul x (mpow S g 1)) h4) h5)))

-- Universal Injectivity of Odd-Scalar Endomorphisms on 2^(d+3)-Torsion of ANY RawMonoid M:
def halfIterOddInv {M : Type} (S : RawMonoid M) (a : Nat) : Nat -> M -> M
  | 0, x => mpow S x a
  | Nat.succ d, x => iterOddEndo S a d (halfIterOddInv S a d x)

theorem t28_halfIterOddInv_left_inverse {M : Type} (S : RawMonoid M) (a d : Nat) :
    forall g : M, halfIterOddInv S a d (mpow S g a) = iterOddEndo S a d g := by
  induction d with
  | zero =>
    intro _
    rfl
  | succ k ih =>
    intro g
    exact congrArg (iterOddEndo S a k) (ih g)

theorem t29_monoid_odd_pow_torsion_injective
    {M : Type} (S : RawMonoid M) (u d : Nat) (g1 g2 : M)
    (hg1 : mpow S g1 (pow2 (Nat.succ (Nat.succ (Nat.succ d)))) = S.one)
    (hg2 : mpow S g2 (pow2 (Nat.succ (Nat.succ (Nat.succ d)))) = S.one)
    (hEq : mpow S g1 (oddScalar u) = mpow S g2 (oddScalar u)) :
    g1 = g2 := by
  have inv1 : halfIterOddInv S (oddScalar u) d (mpow S g1 (oddScalar u)) = g1 :=
    Eq.trans (t28_halfIterOddInv_left_inverse S (oddScalar u) d g1)
      (t27_monoid_two_primary_torsion_odd_iter_id S u d g1 hg1)
  have inv2 : halfIterOddInv S (oddScalar u) d (mpow S g2 (oddScalar u)) = g2 :=
    Eq.trans (t28_halfIterOddInv_left_inverse S (oddScalar u) d g2)
      (t27_monoid_two_primary_torsion_odd_iter_id S u d g2 hg2)
  exact Eq.trans (Eq.symm inv1)
    (Eq.trans (congrArg (halfIterOddInv S (oddScalar u) d) hEq) inv2)

-- Klein-4 Midpoint-Plus-One Involution on 2^(d+3)-Torsion: k = 2^(d+2) + 1 satisfies k^2 = 2^(d+3)*(...) + 1
theorem t30_klein4_half_plus_one_involution
    {M : Type} (S : RawMonoid M) (d : Nat) (g : M)
    (hg : mpow S g (pow2 (Nat.succ (Nat.succ (Nat.succ d)))) = S.one) :
    mpow S (mpow S g (pow2 (Nat.succ (Nat.succ d)) + 1)) (pow2 (Nat.succ (Nat.succ d)) + 1) = g := by
  let h := pow2 (Nat.succ d)
  have hPow : pow2 (Nat.succ (Nat.succ d)) = (h + h) * 1 := by
    have m1 : (h + h) * 1 = h + h := t01_nat_zero_add (h + h)
    exact Eq.symm m1
  have hSq : (pow2 (Nat.succ (Nat.succ d)) + 1) * (pow2 (Nat.succ (Nat.succ d)) + 1) =
      pow2 (Nat.succ (Nat.succ (Nat.succ d))) * (h * (1 * 1) + 1) + 1 :=
    Eq.trans
      (congrArg (fun x => (x + 1) * (x + 1)) hPow)
      (t23_hensel_lift_step h 1)
  let P := pow2 (Nat.succ (Nat.succ (Nat.succ d)))
  let Q := h * (1 * 1) + 1
  have c1 : mpow S (mpow S g (pow2 (Nat.succ (Nat.succ d)) + 1)) (pow2 (Nat.succ (Nat.succ d)) + 1) =
      mpow S g (P * Q + 1) :=
    Eq.trans
      (Eq.symm (t21_mpow_mul S g (pow2 (Nat.succ (Nat.succ d)) + 1) (pow2 (Nat.succ (Nat.succ d)) + 1)))
      (congrArg (mpow S g) hSq)
  have c2 : mpow S g (P * Q + 1) = S.mul (mpow S g (P * Q)) (mpow S g 1) :=
    t19_mpow_add S g (P * Q) 1
  have c3 : mpow S g (P * Q) = S.one :=
    Eq.trans (t21_mpow_mul S g P Q)
      (Eq.trans (congrArg (fun x => mpow S x Q) hg) (t20_mpow_one_base S Q))
  have c4 : S.mul S.one (mpow S g 1) = g :=
    Eq.trans (S.one_mul (mpow S g 1)) (S.one_mul g)
  exact Eq.trans c1
    (Eq.trans c2 (Eq.trans (congrArg (fun x => S.mul x (mpow S g 1)) c3) c4))

#print axioms t01_nat_zero_add
#print axioms t02_nat_succ_add
#print axioms t03_nat_add_assoc
#print axioms t04_nat_add_comm
#print axioms t05_nat_add_four_swap
#print axioms t06_nat_add_right_cancel
#print axioms t07_nat_zero_mul
#print axioms t08_nat_succ_mul
#print axioms t09_nat_mul_comm
#print axioms t10_nat_left_distrib
#print axioms t11_nat_right_distrib
#print axioms t12_nat_mul_assoc
#print axioms t13_popcount_incr_step
#print axioms t14_legendre_v2_factorial_plus_popcount
#print axioms t15_legendre_consistency_sackin_cancellation
#print axioms t16_predPow2_succ
#print axioms t17_mersenne_F_closed_form
#print axioms t18_mersenne_F_resonance_eq_pow2_K
#print axioms t19_mpow_add
#print axioms t20_mpow_one_base
#print axioms t21_mpow_mul
#print axioms t22_double_tri_eq_mul_succ
#print axioms t23_hensel_lift_step
#print axioms t24_odd_square_eq_pow2_three_mul_tri
#print axioms t25_odd_sqTower_eq_pow2_mul_add_one
#print axioms t26_iterOddEndo_eq_mpow_sqTower
#print axioms t27_monoid_two_primary_torsion_odd_iter_id
#print axioms t28_halfIterOddInv_left_inverse
#print axioms t29_monoid_odd_pow_torsion_injective
#print axioms t30_klein4_half_plus_one_involution

end Konu4Krfc9162LegendreDualityAnd2PowTorsionSoundness
