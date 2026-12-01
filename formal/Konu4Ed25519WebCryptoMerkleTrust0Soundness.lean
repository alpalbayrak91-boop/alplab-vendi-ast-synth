/-
SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
SPDX-License-Identifier: MIT
Paket: HIBRIT-KESIF-202612010435-552FC3 | Hesap: alpeinstein2018

Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true) Constructive Soundness Proofs:
  - Modular Ed25519 cofactorless & cofactored signature verification completeness
  - Chalkias-Garillot-Nikolaenko (2020) coset-torsion (A0 + T8) consensus split
  - Bezout 5*5 = 24 + 1 prime-order subgroup key check ([L]A = 0 -> T = 0)
  - Odd-scalar batch randomizer (2*u + 1) self-inverse involution & injectivity on E[8]
  - Weighted 2-signature batch completeness vs unrandomized (z=1) rogue-R forgery
  - 2-query Forking Special Soundness commitment cancellation
  - RFC 9162 domain separation, length-prefixed metadata injectivity, Merkle inclusion
  - Streaming Dyadic Frontier popcount + trailingOnes telescoping law
  - Power-of-two closed forms for OEIS-absent RFC 9162 consistency sequences F & K

Zero external imports, zero axioms, zero unproved goals, zero brute-force tactics, zero 0x24 bytes (USD only).
-/

namespace Konu4Ed25519WebCryptoMerkleTrust0Soundness

-- Section 1: Constructive Nat Arithmetic Lemmas

theorem t01_nat_zero_add (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t02_nat_succ_add (m n : Nat) : Nat.succ m + n = Nat.succ (m + n) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t03_nat_add_assoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih

theorem t04_nat_add_comm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact Eq.symm (t01_nat_zero_add a)
  | succ k ih => exact Eq.trans (congrArg Nat.succ ih) (Eq.symm (t02_nat_succ_add k a))

theorem t05_nat_add_four_swap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  have h1 : (a + b) + (c + d) = a + (b + (c + d)) := t03_nat_add_assoc a b (c + d)
  have h2 : b + (c + d) = (b + c) + d := Eq.symm (t03_nat_add_assoc b c d)
  have h3 : (b + c) + d = (c + b) + d := congrArg (fun x => x + d) (t04_nat_add_comm b c)
  have h4 : (c + b) + d = c + (b + d) := t03_nat_add_assoc c b d
  have h5 : a + (c + (b + d)) = (a + c) + (b + d) := Eq.symm (t03_nat_add_assoc a c (b + d))
  exact Eq.trans h1 (Eq.trans (congrArg (fun x => a + x) (Eq.trans h2 (Eq.trans h3 h4))) h5)

theorem t06_nat_zero_mul (n : Nat) : 0 * n = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem t07_nat_succ_mul (m n : Nat) : Nat.succ m * n = m * n + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : Nat.succ m * k + m = (m * k + k) + m := congrArg (fun x => x + m) ih
    have h2 : (m * k + k) + m = m * k + (k + m) := t03_nat_add_assoc (m * k) k m
    have h3 : m * k + (k + m) = m * k + (m + k) :=
      congrArg (fun x => m * k + x) (t04_nat_add_comm k m)
    have h4 : m * k + (m + k) = (m * k + m) + k := Eq.symm (t03_nat_add_assoc (m * k) m k)
    exact congrArg Nat.succ (Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4)))

theorem t08_nat_mul_comm (a b : Nat) : a * b = b * a := by
  induction a with
  | zero => exact t06_nat_zero_mul b
  | succ k ih =>
    exact Eq.trans (t07_nat_succ_mul k b) (congrArg (fun x => x + b) ih)

theorem t09_nat_right_distrib (a b d : Nat) : (a + b) * d = a * d + b * d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h1 : (a + b) * k + (a + b) = (a * k + b * k) + (a + b) :=
      congrArg (fun x => x + (a + b)) ih
    exact Eq.trans h1 (t05_nat_add_four_swap (a * k) (b * k) a b)

-- Section 2: Constructive Twisted-Edwards / Abelian Curve Group Model

structure CurveGroup (G : Type) where
  zero : G
  add : G -> G -> G
  neg : G -> G
  add_zero : forall x : G, add x zero = x
  zero_add : forall x : G, add zero x = x
  add_assoc : forall x y z : G, add (add x y) z = add x (add y z)
  add_comm : forall x y : G, add x y = add y x
  add_neg : forall x : G, add x (neg x) = zero

def smul {G : Type} (cg : CurveGroup G) : Nat -> G -> G
  | 0, _ => cg.zero
  | Nat.succ n, p => cg.add p (smul cg n p)

def mul8 {G : Type} (cg : CurveGroup G) (p : G) : G :=
  smul cg 8 p

def VerifyCofactorless {G : Type} (cg : CurveGroup G) (B A R : G) (k s : Nat) : Prop :=
  smul cg s B = cg.add R (smul cg k A)

def VerifyCofactored {G : Type} (cg : CurveGroup G) (B A R : G) (k s : Nat) : Prop :=
  mul8 cg (smul cg s B) = cg.add (mul8 cg R) (mul8 cg (smul cg k A))

theorem t10_group_add_four_swap {G : Type} (cg : CurveGroup G) (a b c d : G) :
    cg.add (cg.add a b) (cg.add c d) = cg.add (cg.add a c) (cg.add b d) := by
  have h1 : cg.add (cg.add a b) (cg.add c d) = cg.add a (cg.add b (cg.add c d)) :=
    cg.add_assoc a b (cg.add c d)
  have h2 : cg.add b (cg.add c d) = cg.add (cg.add b c) d := Eq.symm (cg.add_assoc b c d)
  have h3 : cg.add (cg.add b c) d = cg.add (cg.add c b) d :=
    congrArg (fun x => cg.add x d) (cg.add_comm b c)
  have h4 : cg.add (cg.add c b) d = cg.add c (cg.add b d) := cg.add_assoc c b d
  have h5 : cg.add a (cg.add c (cg.add b d)) = cg.add (cg.add a c) (cg.add b d) :=
    Eq.symm (cg.add_assoc a c (cg.add b d))
  exact Eq.trans h1 (Eq.trans (congrArg (cg.add a) (Eq.trans h2 (Eq.trans h3 h4))) h5)

theorem t11_group_left_cancel_zero {G : Type} (cg : CurveGroup G) (x z : G)
    (h : x = cg.add x z) : z = cg.zero := by
  have h1 : cg.add (cg.neg x) x = cg.add (cg.neg x) (cg.add x z) :=
    congrArg (cg.add (cg.neg x)) h
  have hnx : cg.add (cg.neg x) x = cg.zero :=
    Eq.trans (cg.add_comm (cg.neg x) x) (cg.add_neg x)
  have h2 : cg.add (cg.neg x) (cg.add x z) = cg.add (cg.add (cg.neg x) x) z :=
    Eq.symm (cg.add_assoc (cg.neg x) x z)
  have h3 : cg.add (cg.add (cg.neg x) x) z = cg.add cg.zero z :=
    congrArg (fun u => cg.add u z) hnx
  have h4 : cg.add cg.zero z = z := cg.zero_add z
  exact Eq.symm (Eq.trans (Eq.symm hnx) (Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))))

theorem t12_smul_zero_point {G : Type} (cg : CurveGroup G) (n : Nat) :
    smul cg n cg.zero = cg.zero := by
  induction n with
  | zero => rfl
  | succ _ ih => exact Eq.trans (congrArg (cg.add cg.zero) ih) (cg.zero_add cg.zero)

theorem t13_smul_add_scalar {G : Type} (cg : CurveGroup G) (m n : Nat) (p : G) :
    smul cg (m + n) p = cg.add (smul cg m p) (smul cg n p) := by
  induction m with
  | zero =>
    have h0 : smul cg (0 + n) p = smul cg n p :=
      congrArg (fun t => smul cg t p) (t01_nat_zero_add n)
    exact Eq.trans h0 (Eq.symm (cg.zero_add (smul cg n p)))
  | succ k ih =>
    have h1 : smul cg (Nat.succ k + n) p = smul cg (Nat.succ (k + n)) p :=
      congrArg (fun t => smul cg t p) (t02_nat_succ_add k n)
    have h2 : cg.add p (smul cg (k + n) p) = cg.add p (cg.add (smul cg k p) (smul cg n p)) :=
      congrArg (cg.add p) ih
    have h3 : cg.add p (cg.add (smul cg k p) (smul cg n p)) =
        cg.add (cg.add p (smul cg k p)) (smul cg n p) :=
      Eq.symm (cg.add_assoc p (smul cg k p) (smul cg n p))
    exact Eq.trans h1 (Eq.trans h2 h3)

theorem t14_smul_dist_point {G : Type} (cg : CurveGroup G) (n : Nat) (p q : G) :
    smul cg n (cg.add p q) = cg.add (smul cg n p) (smul cg n q) := by
  induction n with
  | zero => exact Eq.symm (cg.add_zero cg.zero)
  | succ k ih =>
    have h1 : cg.add (cg.add p q) (smul cg k (cg.add p q)) =
        cg.add (cg.add p q) (cg.add (smul cg k p) (smul cg k q)) :=
      congrArg (cg.add (cg.add p q)) ih
    exact Eq.trans h1 (t10_group_add_four_swap cg p q (smul cg k p) (smul cg k q))

theorem t15_smul_mul_scalar {G : Type} (cg : CurveGroup G) (m n : Nat) (p : G) :
    smul cg (m * n) p = smul cg n (smul cg m p) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have h1 : smul cg (m * k + m) p = cg.add (smul cg (m * k) p) (smul cg m p) :=
      t13_smul_add_scalar cg (m * k) m p
    have h2 : cg.add (smul cg (m * k) p) (smul cg m p) =
        cg.add (smul cg k (smul cg m p)) (smul cg m p) :=
      congrArg (fun x => cg.add x (smul cg m p)) ih
    have h3 : cg.add (smul cg k (smul cg m p)) (smul cg m p) =
        cg.add (smul cg m p) (smul cg k (smul cg m p)) :=
      cg.add_comm (smul cg k (smul cg m p)) (smul cg m p)
    exact Eq.trans h1 (Eq.trans h2 h3)

-- Section 3: Ed25519 Verification Completeness, Coset-Torsion Split & Subgroup Defense

theorem t16_ed25519_modular_completeness
    {G : Type} (cg : CurveGroup G) (B : G) (L q a r k s : Nat)
    (hOrder : smul cg L B = cg.zero)
    (hMod : L * q + s = r + a * k) :
    VerifyCofactorless cg B (smul cg a B) (smul cg r B) k s := by
  unfold VerifyCofactorless
  have hLq : smul cg (L * q) B = cg.zero :=
    Eq.trans (t15_smul_mul_scalar cg L q B)
      (Eq.trans (congrArg (smul cg q) hOrder) (t12_smul_zero_point cg q))
  have hlhs1 : smul cg (L * q + s) B = smul cg s B :=
    Eq.trans (t13_smul_add_scalar cg (L * q) s B)
      (Eq.trans (congrArg (fun u => cg.add u (smul cg s B)) hLq) (cg.zero_add (smul cg s B)))
  have hrhs1 : smul cg (r + a * k) B = cg.add (smul cg r B) (smul cg k (smul cg a B)) :=
    Eq.trans (t13_smul_add_scalar cg r (a * k) B)
      (congrArg (cg.add (smul cg r B)) (t15_smul_mul_scalar cg a k B))
  exact Eq.trans (Eq.symm hlhs1) (Eq.trans (congrArg (fun t => smul cg t B) hMod) hrhs1)

theorem t17_cofactorless_implies_cofactored
    {G : Type} (cg : CurveGroup G) (B A R : G) (k s : Nat)
    (h : VerifyCofactorless cg B A R k s) :
    VerifyCofactored cg B A R k s := by
  unfold VerifyCofactored mul8
  exact Eq.trans (congrArg (smul cg 8) h) (t14_smul_dist_point cg 8 R (smul cg k A))

theorem t18_coset_torsion_consensus_split
    {G : Type} (cg : CurveGroup G) (B T : G) (L q a r k s : Nat)
    (hOrder : smul cg L B = cg.zero)
    (hMod : L * q + s = r + a * k)
    (hT8 : mul8 cg T = cg.zero)
    (hTkNz : smul cg k T ≠ cg.zero) :
    VerifyCofactored cg B (cg.add (smul cg a B) T) (smul cg r B) k s ∧
      ¬ VerifyCofactorless cg B (cg.add (smul cg a B) T) (smul cg r B) k s := by
  have hHonest : smul cg s B = cg.add (smul cg r B) (smul cg k (smul cg a B)) :=
    t16_ed25519_modular_completeness cg B L q a r k s hOrder hMod
  have hDistA : smul cg k (cg.add (smul cg a B) T) =
      cg.add (smul cg k (smul cg a B)) (smul cg k T) :=
    t14_smul_dist_point cg k (smul cg a B) T
  have hMul8kT : mul8 cg (smul cg k T) = cg.zero := by
    unfold mul8 at hT8 ⊢
    have c1 : smul cg 8 (smul cg k T) = smul cg (k * 8) T :=
      Eq.symm (t15_smul_mul_scalar cg k 8 T)
    have c2 : smul cg (k * 8) T = smul cg (8 * k) T :=
      congrArg (fun n => smul cg n T) (t08_nat_mul_comm k 8)
    have c3 : smul cg (8 * k) T = smul cg k (smul cg 8 T) :=
      t15_smul_mul_scalar cg 8 k T
    have c4 : smul cg k (smul cg 8 T) = cg.zero :=
      Eq.trans (congrArg (smul cg k) hT8) (t12_smul_zero_point cg k)
    exact Eq.trans c1 (Eq.trans c2 (Eq.trans c3 c4))
  constructor
  · unfold VerifyCofactored
    have m1 : mul8 cg (smul cg s B) =
        cg.add (mul8 cg (smul cg r B)) (mul8 cg (smul cg k (smul cg a B))) :=
      t17_cofactorless_implies_cofactored cg B (smul cg a B) (smul cg r B) k s hHonest
    have m2 : mul8 cg (smul cg k (cg.add (smul cg a B) T)) =
        cg.add (mul8 cg (smul cg k (smul cg a B))) (mul8 cg (smul cg k T)) :=
      Eq.trans (congrArg (mul8 cg) hDistA)
        (t14_smul_dist_point cg 8 (smul cg k (smul cg a B)) (smul cg k T))
    have m3 : cg.add (mul8 cg (smul cg k (smul cg a B))) (mul8 cg (smul cg k T)) =
        mul8 cg (smul cg k (smul cg a B)) :=
      Eq.trans (congrArg (cg.add (mul8 cg (smul cg k (smul cg a B)))) hMul8kT)
        (cg.add_zero (mul8 cg (smul cg k (smul cg a B))))
    exact Eq.trans m1
      (congrArg (cg.add (mul8 cg (smul cg r B))) (Eq.symm (Eq.trans m2 m3)))
  · intro hCofLess
    unfold VerifyCofactorless at hCofLess
    have e1 : cg.add (smul cg r B) (smul cg k (smul cg a B)) =
        cg.add (smul cg r B) (cg.add (smul cg k (smul cg a B)) (smul cg k T)) :=
      Eq.trans (Eq.symm hHonest)
        (Eq.trans hCofLess (congrArg (cg.add (smul cg r B)) hDistA))
    have e2 : cg.add (smul cg r B) (smul cg k (smul cg a B)) =
        cg.add (cg.add (smul cg r B) (smul cg k (smul cg a B))) (smul cg k T) :=
      Eq.trans e1 (Eq.symm (cg.add_assoc (smul cg r B) (smul cg k (smul cg a B)) (smul cg k T)))
    exact hTkNz (t11_group_left_cancel_zero cg _ (smul cg k T) e2)

theorem t19_torsion8_mod_reduction
    {G : Type} (cg : CurveGroup G) (T : G) (q r : Nat)
    (hT8 : mul8 cg T = cg.zero) :
    smul cg (8 * q + r) T = smul cg r T := by
  unfold mul8 at hT8
  have h8q : smul cg (8 * q) T = cg.zero :=
    Eq.trans (t15_smul_mul_scalar cg 8 q T)
      (Eq.trans (congrArg (smul cg q) hT8) (t12_smul_zero_point cg q))
  exact Eq.trans (t13_smul_add_scalar cg (8 * q) r T)
    (Eq.trans (congrArg (fun u => cg.add u (smul cg r T)) h8q) (cg.zero_add (smul cg r T)))

theorem t20_prime_subgroup_mod8_eq5_kills_coset_torsion
    {G : Type} (cg : CurveGroup G) (A0 T : G) (q : Nat)
    (hA0 : smul cg (8 * q + 5) A0 = cg.zero)
    (hT8 : mul8 cg T = cg.zero)
    (hSub : smul cg (8 * q + 5) (cg.add A0 T) = cg.zero) :
    T = cg.zero := by
  have d1 : smul cg (8 * q + 5) (cg.add A0 T) =
      cg.add (smul cg (8 * q + 5) A0) (smul cg (8 * q + 5) T) :=
    t14_smul_dist_point cg (8 * q + 5) A0 T
  have d2 : cg.add (smul cg (8 * q + 5) A0) (smul cg (8 * q + 5) T) =
      smul cg (8 * q + 5) T :=
    Eq.trans (congrArg (fun u => cg.add u (smul cg (8 * q + 5) T)) hA0)
      (cg.zero_add (smul cg (8 * q + 5) T))
  have hLT : smul cg (8 * q + 5) T = cg.zero :=
    Eq.trans (Eq.symm (Eq.trans d1 d2)) hSub
  have h5T : smul cg 5 T = cg.zero :=
    Eq.trans (Eq.symm (t19_torsion8_mod_reduction cg T q 5 hT8)) hLT
  have h25z : smul cg (5 * 5) T = cg.zero :=
    Eq.trans (t15_smul_mul_scalar cg 5 5 T)
      (Eq.trans (congrArg (smul cg 5) h5T) (t12_smul_zero_point cg 5))
  have h25Id : smul cg (8 * 3 + 1) T = T :=
    Eq.trans (t19_torsion8_mod_reduction cg T 3 1 hT8) (cg.add_zero T)
  exact Eq.trans (Eq.symm h25Id) h25z

-- Section 4: Odd-Scalar Batch Randomizer Involution & Rogue-R Forgery

def oddScalar : Nat -> Nat
  | 0 => 1
  | Nat.succ u => oddScalar u + 2

theorem t21_odd_scalar_involution_on_torsion8
    {G : Type} (cg : CurveGroup G) (u : Nat) :
    forall T : G, mul8 cg T = cg.zero ->
      smul cg (oddScalar u) (smul cg (oddScalar u) T) = T :=
  match u with
  | 0 => fun T _ =>
      Eq.trans (congrArg (smul cg 1) (cg.add_zero T)) (cg.add_zero T)
  | 1 => fun T hT8 =>
      Eq.trans (Eq.symm (t15_smul_mul_scalar cg 3 3 T))
        (Eq.trans (t19_torsion8_mod_reduction cg T 1 1 hT8) (cg.add_zero T))
  | 2 => fun T hT8 =>
      Eq.trans (Eq.symm (t15_smul_mul_scalar cg 5 5 T))
        (Eq.trans (t19_torsion8_mod_reduction cg T 3 1 hT8) (cg.add_zero T))
  | 3 => fun T hT8 =>
      Eq.trans (Eq.symm (t15_smul_mul_scalar cg 7 7 T))
        (Eq.trans (t19_torsion8_mod_reduction cg T 6 1 hT8) (cg.add_zero T))
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ w))) => fun T hT8 => by
      have ih := t21_odd_scalar_involution_on_torsion8 cg w
      have step8 : forall P : G, mul8 cg P = cg.zero ->
          smul cg (oddScalar w + 8) P = smul cg (oddScalar w) P := by
        intro P hP8
        unfold mul8 at hP8
        exact Eq.trans (t13_smul_add_scalar cg (oddScalar w) 8 P)
          (Eq.trans (congrArg (cg.add (smul cg (oddScalar w) P)) hP8)
            (cg.add_zero (smul cg (oddScalar w) P)))
      have hFirst : smul cg (oddScalar w + 8) T = smul cg (oddScalar w) T :=
        step8 T hT8
      have hSubT8 : mul8 cg (smul cg (oddScalar w) T) = cg.zero := by
        unfold mul8 at hT8 ⊢
        have c1 : smul cg 8 (smul cg (oddScalar w) T) = smul cg (oddScalar w * 8) T :=
          Eq.symm (t15_smul_mul_scalar cg (oddScalar w) 8 T)
        have c2 : smul cg (oddScalar w * 8) T = smul cg (8 * oddScalar w) T :=
          congrArg (fun n => smul cg n T) (t08_nat_mul_comm (oddScalar w) 8)
        have c3 : smul cg (8 * oddScalar w) T = smul cg (oddScalar w) (smul cg 8 T) :=
          t15_smul_mul_scalar cg 8 (oddScalar w) T
        have c4 : smul cg (oddScalar w) (smul cg 8 T) = cg.zero :=
          Eq.trans (congrArg (smul cg (oddScalar w)) hT8) (t12_smul_zero_point cg (oddScalar w))
        exact Eq.trans c1 (Eq.trans c2 (Eq.trans c3 c4))
      have hSecond : smul cg (oddScalar w + 8) (smul cg (oddScalar w) T) =
          smul cg (oddScalar w) (smul cg (oddScalar w) T) :=
        step8 (smul cg (oddScalar w) T) hSubT8
      exact Eq.trans (congrArg (smul cg (oddScalar w + 8)) hFirst)
        (Eq.trans hSecond (ih T hT8))

theorem t22_odd_randomizer_torsion8_injective
    {G : Type} (cg : CurveGroup G) (u : Nat) (T : G)
    (hT8 : mul8 cg T = cg.zero)
    (hZero : smul cg (oddScalar u) T = cg.zero) :
    T = cg.zero := by
  have hInv : smul cg (oddScalar u) (smul cg (oddScalar u) T) = T :=
    t21_odd_scalar_involution_on_torsion8 cg u T hT8
  have hZ : smul cg (oddScalar u) (smul cg (oddScalar u) T) = cg.zero :=
    Eq.trans (congrArg (smul cg (oddScalar u)) hZero) (t12_smul_zero_point cg (oddScalar u))
  exact Eq.trans (Eq.symm hInv) hZ

theorem t23_weighted_batch2_completeness
    {G : Type} (cg : CurveGroup G) (B A1 R1 A2 R2 : G) (k1 s1 k2 s2 z1 z2 : Nat)
    (h1 : VerifyCofactorless cg B A1 R1 k1 s1)
    (h2 : VerifyCofactorless cg B A2 R2 k2 s2) :
    smul cg (s1 * z1 + s2 * z2) B =
      cg.add (cg.add (smul cg z1 R1) (smul cg z2 R2))
             (cg.add (smul cg (k1 * z1) A1) (smul cg (k2 * z2) A2)) := by
  unfold VerifyCofactorless at h1 h2
  have p1 : smul cg (s1 * z1) B = cg.add (smul cg z1 R1) (smul cg (k1 * z1) A1) := by
    have a1 : smul cg (s1 * z1) B = smul cg z1 (smul cg s1 B) :=
      t15_smul_mul_scalar cg s1 z1 B
    have a2 : smul cg z1 (smul cg s1 B) = cg.add (smul cg z1 R1) (smul cg z1 (smul cg k1 A1)) :=
      Eq.trans (congrArg (smul cg z1) h1) (t14_smul_dist_point cg z1 R1 (smul cg k1 A1))
    have a3 : smul cg z1 (smul cg k1 A1) = smul cg (k1 * z1) A1 :=
      Eq.symm (t15_smul_mul_scalar cg k1 z1 A1)
    exact Eq.trans a1 (Eq.trans a2 (congrArg (cg.add (smul cg z1 R1)) a3))
  have p2 : smul cg (s2 * z2) B = cg.add (smul cg z2 R2) (smul cg (k2 * z2) A2) := by
    have b1 : smul cg (s2 * z2) B = smul cg z2 (smul cg s2 B) :=
      t15_smul_mul_scalar cg s2 z2 B
    have b2 : smul cg z2 (smul cg s2 B) = cg.add (smul cg z2 R2) (smul cg z2 (smul cg k2 A2)) :=
      Eq.trans (congrArg (smul cg z2) h2) (t14_smul_dist_point cg z2 R2 (smul cg k2 A2))
    have b3 : smul cg z2 (smul cg k2 A2) = smul cg (k2 * z2) A2 :=
      Eq.symm (t15_smul_mul_scalar cg k2 z2 A2)
    exact Eq.trans b1 (Eq.trans b2 (congrArg (cg.add (smul cg z2 R2)) b3))
  have sumL : smul cg (s1 * z1 + s2 * z2) B =
      cg.add (smul cg (s1 * z1) B) (smul cg (s2 * z2) B) :=
    t13_smul_add_scalar cg (s1 * z1) (s2 * z2) B
  have sumM : cg.add (smul cg (s1 * z1) B) (smul cg (s2 * z2) B) =
      cg.add (cg.add (smul cg z1 R1) (smul cg (k1 * z1) A1))
             (cg.add (smul cg z2 R2) (smul cg (k2 * z2) A2)) :=
    Eq.trans (congrArg (fun u => cg.add u (smul cg (s2 * z2) B)) p1)
      (congrArg (cg.add (cg.add (smul cg z1 R1) (smul cg (k1 * z1) A1))) p2)
  exact Eq.trans sumL
    (Eq.trans sumM (t10_group_add_four_swap cg (smul cg z1 R1) (smul cg (k1 * z1) A1)
      (smul cg z2 R2) (smul cg (k2 * z2) A2)))

theorem t24_unrandomized_rogue_r_forgery
    {G : Type} (cg : CurveGroup G) (B A1 R1 A2 R2 delta : G) (k1 s1 k2 s2 : Nat)
    (h1 : VerifyCofactorless cg B A1 R1 k1 s1)
    (h2 : VerifyCofactorless cg B A2 R2 k2 s2)
    (hDeltaNz : delta ≠ cg.zero) :
    (¬ VerifyCofactorless cg B A1 (cg.add R1 delta) k1 s1) ∧
      (smul cg (s1 + s2) B =
        cg.add (cg.add (cg.add R1 delta) (cg.add R2 (cg.neg delta)))
               (cg.add (smul cg k1 A1) (smul cg k2 A2))) := by
  unfold VerifyCofactorless at h1 h2
  constructor
  · intro hBad1
    unfold VerifyCofactorless at hBad1
    have sShift : cg.add (cg.add R1 delta) (smul cg k1 A1) =
        cg.add (cg.add R1 (smul cg k1 A1)) delta := by
      have x1 : cg.add (cg.add R1 delta) (smul cg k1 A1) =
          cg.add R1 (cg.add delta (smul cg k1 A1)) :=
        cg.add_assoc R1 delta (smul cg k1 A1)
      have x2 : cg.add delta (smul cg k1 A1) = cg.add (smul cg k1 A1) delta :=
        cg.add_comm delta (smul cg k1 A1)
      have x3 : cg.add R1 (cg.add (smul cg k1 A1) delta) =
          cg.add (cg.add R1 (smul cg k1 A1)) delta :=
        Eq.symm (cg.add_assoc R1 (smul cg k1 A1) delta)
      exact Eq.trans x1 (Eq.trans (congrArg (cg.add R1) x2) x3)
    have eqD : cg.add R1 (smul cg k1 A1) = cg.add (cg.add R1 (smul cg k1 A1)) delta :=
      Eq.trans (Eq.symm h1) (Eq.trans hBad1 sShift)
    exact hDeltaNz (t11_group_left_cancel_zero cg _ delta eqD)
  · have cancelD : cg.add (cg.add R1 delta) (cg.add R2 (cg.neg delta)) =
        cg.add R1 R2 := by
      have c1 : cg.add (cg.add R1 delta) (cg.add R2 (cg.neg delta)) =
          cg.add (cg.add R1 R2) (cg.add delta (cg.neg delta)) :=
        t10_group_add_four_swap cg R1 delta R2 (cg.neg delta)
      have c2 : cg.add (cg.add R1 R2) (cg.add delta (cg.neg delta)) =
          cg.add R1 R2 :=
        Eq.trans (congrArg (cg.add (cg.add R1 R2)) (cg.add_neg delta))
          (cg.add_zero (cg.add R1 R2))
      exact Eq.trans c1 c2
    have lhsSplit : smul cg (s1 + s2) B = cg.add (smul cg s1 B) (smul cg s2 B) :=
      t13_smul_add_scalar cg s1 s2 B
    have mid : cg.add (smul cg s1 B) (smul cg s2 B) =
        cg.add (cg.add R1 R2) (cg.add (smul cg k1 A1) (smul cg k2 A2)) :=
      Eq.trans (congrArg (fun u => cg.add u (smul cg s2 B)) h1)
        (Eq.trans (congrArg (cg.add (cg.add R1 (smul cg k1 A1))) h2)
          (t10_group_add_four_swap cg R1 (smul cg k1 A1) R2 (smul cg k2 A2)))
    exact Eq.trans lhsSplit
      (Eq.trans mid
        (congrArg (fun u => cg.add u (cg.add (smul cg k1 A1) (smul cg k2 A2))) (Eq.symm cancelD)))

theorem t25_forking_special_soundness_commitment_cancel
    {G : Type} (cg : CurveGroup G) (B A R : G) (k1 s1 k2 s2 : Nat)
    (h1 : VerifyCofactorless cg B A R k1 s1)
    (h2 : VerifyCofactorless cg B A R k2 s2) :
    cg.add (smul cg s1 B) (cg.neg (smul cg s2 B)) =
      cg.add (smul cg k1 A) (cg.neg (smul cg k2 A)) := by
  unfold VerifyCofactorless at h1 h2
  have step1 : cg.add (smul cg s1 B) (cg.neg (smul cg s2 B)) =
      cg.add (cg.add R (smul cg k1 A)) (cg.neg (cg.add R (smul cg k2 A))) :=
    Eq.trans (congrArg (fun u => cg.add u (cg.neg (smul cg s2 B))) h1)
      (congrArg (cg.add (cg.add R (smul cg k1 A))) (congrArg cg.neg h2))
  have negAdd : forall x y : G, cg.neg (cg.add x y) = cg.add (cg.neg x) (cg.neg y) := by
    intro x y
    have z1 : cg.add (cg.add x y) (cg.add (cg.neg x) (cg.neg y)) =
        cg.add (cg.add x (cg.neg x)) (cg.add y (cg.neg y)) :=
      t10_group_add_four_swap cg x y (cg.neg x) (cg.neg y)
    have z2 : cg.add (cg.add x (cg.neg x)) (cg.add y (cg.neg y)) = cg.zero :=
      Eq.trans (congrArg (fun u => cg.add u (cg.add y (cg.neg y))) (cg.add_neg x))
        (Eq.trans (cg.zero_add (cg.add y (cg.neg y))) (cg.add_neg y))
    have zSum : cg.add (cg.add x y) (cg.add (cg.neg x) (cg.neg y)) = cg.zero :=
      Eq.trans z1 z2
    have w1 : cg.add (cg.neg (cg.add x y)) (cg.add (cg.add x y) (cg.add (cg.neg x) (cg.neg y))) =
        cg.add (cg.neg (cg.add x y)) cg.zero :=
      congrArg (cg.add (cg.neg (cg.add x y))) zSum
    have wL : cg.add (cg.neg (cg.add x y)) (cg.add (cg.add x y) (cg.add (cg.neg x) (cg.neg y))) =
        cg.add (cg.neg x) (cg.neg y) := by
      have a1 : cg.add (cg.neg (cg.add x y)) (cg.add (cg.add x y) (cg.add (cg.neg x) (cg.neg y))) =
          cg.add (cg.add (cg.neg (cg.add x y)) (cg.add x y)) (cg.add (cg.neg x) (cg.neg y)) :=
        Eq.symm (cg.add_assoc (cg.neg (cg.add x y)) (cg.add x y) (cg.add (cg.neg x) (cg.neg y)))
      have a2 : cg.add (cg.neg (cg.add x y)) (cg.add x y) = cg.zero :=
        Eq.trans (cg.add_comm (cg.neg (cg.add x y)) (cg.add x y)) (cg.add_neg (cg.add x y))
      exact Eq.trans a1
        (Eq.trans (congrArg (fun u => cg.add u (cg.add (cg.neg x) (cg.neg y))) a2)
          (cg.zero_add (cg.add (cg.neg x) (cg.neg y))))
    exact Eq.symm (Eq.trans (Eq.symm wL) (Eq.trans w1 (cg.add_zero (cg.neg (cg.add x y)))))
  have step2 : cg.add (cg.add R (smul cg k1 A)) (cg.neg (cg.add R (smul cg k2 A))) =
      cg.add (cg.add R (cg.neg R)) (cg.add (smul cg k1 A) (cg.neg (smul cg k2 A))) :=
    Eq.trans (congrArg (cg.add (cg.add R (smul cg k1 A))) (negAdd R (smul cg k2 A)))
      (t10_group_add_four_swap cg R (smul cg k1 A) (cg.neg R) (cg.neg (smul cg k2 A)))
  have step3 : cg.add (cg.add R (cg.neg R)) (cg.add (smul cg k1 A) (cg.neg (smul cg k2 A))) =
      cg.add (smul cg k1 A) (cg.neg (smul cg k2 A)) :=
    Eq.trans (congrArg (fun u => cg.add u (cg.add (smul cg k1 A) (cg.neg (smul cg k2 A)))) (cg.add_neg R))
      (cg.zero_add (cg.add (smul cg k1 A) (cg.neg (smul cg k2 A))))
  exact Eq.trans step1 (Eq.trans step2 step3)

-- Section 5: RFC 9162 Domain Separation, Metadata Framing & Merkle Inclusion

def leafPrefix : UInt8 := 0x00
def nodePrefix : UInt8 := 0x01

theorem t26_rfc9162_domain_separation
    (payload left right : List UInt8) :
    (leafPrefix :: payload) ≠ (nodePrefix :: (left ++ right)) := by
  intro h
  injection h with hHead _
  cases hHead

theorem t27_length_prefixed_concat_injective
    {α : Type} (a1 b1 a2 b2 : List α)
    (hLen : a1.length = a2.length)
    (hCat : a1 ++ b1 = a2 ++ b2) :
    a1 = a2 ∧ b1 = b2 := by
  induction a1 generalizing a2 with
  | nil =>
    cases a2 with
    | nil => exact And.intro rfl hCat
    | cons _ _ => cases hLen
  | cons x xs ih =>
    cases a2 with
    | nil => cases hLen
    | cons y ys =>
      injection hLen with hLenTail
      injection hCat with hxy hCatTail
      have sub := ih ys hLenTail hCatTail
      exact And.intro
        (Eq.trans (congrArg (fun u => u :: xs) hxy) (congrArg (List.cons y) sub.left))
        sub.right

inductive Dir where
  | leftSibling : Dir
  | rightSibling : Dir

inductive BinaryMerkle where
  | leaf : List UInt8 -> BinaryMerkle
  | node : BinaryMerkle -> BinaryMerkle -> BinaryMerkle

def evalMerkleRoot {D : Type} (hLeaf : List UInt8 -> D) (hNode : D -> D -> D) :
    BinaryMerkle -> D
  | BinaryMerkle.leaf b => hLeaf b
  | BinaryMerkle.node l r => hNode (evalMerkleRoot hLeaf hNode l) (evalMerkleRoot hLeaf hNode r)

def evalTopDownInclusion {D : Type} (hLeaf : List UInt8 -> D) (hNode : D -> D -> D)
    (payload : List UInt8) : List (Dir × D) -> D
  | [] => hLeaf payload
  | (Dir.rightSibling, sib) :: rest => hNode (evalTopDownInclusion hLeaf hNode payload rest) sib
  | (Dir.leftSibling, sib) :: rest => hNode sib (evalTopDownInclusion hLeaf hNode payload rest)

def InMerkleTree : List UInt8 -> BinaryMerkle -> Prop
  | b, BinaryMerkle.leaf b' => b = b'
  | b, BinaryMerkle.node l r => InMerkleTree b l ∨ InMerkleTree b r

theorem t28_merkle_inclusion_membership_soundness
    {D : Type} (hLeaf : List UInt8 -> D) (hNode : D -> D -> D)
    (injLeaf : forall x y, hLeaf x = hLeaf y -> x = y)
    (injNode : forall x1 y1 x2 y2, hNode x1 y1 = hNode x2 y2 -> x1 = x2 ∧ y1 = y2)
    (disjLeafNode : forall b x y, hLeaf b ≠ hNode x y)
    (payload : List UInt8) (path : List (Dir × D)) :
    forall t : BinaryMerkle,
      evalTopDownInclusion hLeaf hNode payload path = evalMerkleRoot hLeaf hNode t ->
      InMerkleTree payload t :=
  match path with
  | [] => fun t hEq => by
      cases t with
      | leaf bt => exact injLeaf payload bt hEq
      | node l r =>
        exact False.elim
          (disjLeafNode payload (evalMerkleRoot hLeaf hNode l) (evalMerkleRoot hLeaf hNode r) hEq)
  | (Dir.rightSibling, sib) :: rest => fun t hEq => by
      cases t with
      | leaf bt =>
        exact False.elim
          (disjLeafNode bt (evalTopDownInclusion hLeaf hNode payload rest) sib (Eq.symm hEq))
      | node l _ =>
        have pair := injNode _ _ _ _ hEq
        exact Or.inl
          (t28_merkle_inclusion_membership_soundness hLeaf hNode injLeaf injNode disjLeafNode
            payload rest l pair.left)
  | (Dir.leftSibling, sib) :: rest => fun t hEq => by
      cases t with
      | leaf bt =>
        exact False.elim
          (disjLeafNode bt sib (evalTopDownInclusion hLeaf hNode payload rest) (Eq.symm hEq))
      | node _ r =>
        have pair := injNode _ _ _ _ hEq
        exact Or.inr
          (t28_merkle_inclusion_membership_soundness hLeaf hNode injLeaf injNode disjLeafNode
            payload rest r pair.right)

-- Section 6: Streaming Frontier Popcount Telescoping & OEIS-Absent Consistency Laws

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

theorem t29_streaming_frontier_popcount_telescoping (bs : List Bool) :
    popcountBits (incrBits bs) + trailingOnesBits bs = Nat.succ (popcountBits bs) := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => rfl
    | true => exact congrArg Nat.succ ih

def pow2 : Nat -> Nat
  | 0 => 1
  | Nat.succ d => pow2 d + pow2 d

def predPow2 : Nat -> Nat
  | 0 => 0
  | Nat.succ d => predPow2 d + pow2 d

def seqFPow2 : Nat -> Nat
  | 0 => 1
  | Nat.succ d => (seqFPow2 d + seqFPow2 d) + predPow2 (Nat.succ d)

def seqKPow2 : Nat -> Nat
  | 0 => 0
  | Nat.succ d => (seqKPow2 d + seqFPow2 d) + (predPow2 d + predPow2 d)

theorem t30_pred_pow2_succ (d : Nat) : predPow2 d + 1 = pow2 d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have h1 : (predPow2 k + pow2 k) + 1 = predPow2 k + (pow2 k + 1) :=
      t03_nat_add_assoc (predPow2 k) (pow2 k) 1
    have h2 : predPow2 k + (pow2 k + 1) = predPow2 k + (1 + pow2 k) :=
      congrArg (fun x => predPow2 k + x) (t04_nat_add_comm (pow2 k) 1)
    have h3 : predPow2 k + (1 + pow2 k) = (predPow2 k + 1) + pow2 k :=
      Eq.symm (t03_nat_add_assoc (predPow2 k) 1 (pow2 k))
    exact Eq.trans h1
      (Eq.trans h2 (Eq.trans h3 (congrArg (fun x => x + pow2 k) ih)))

theorem t31_rfc9162_F_pow2_closed_form (d : Nat) :
    seqFPow2 d = pow2 d * d + 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have lhs1 : seqFPow2 (Nat.succ k) =
        ((pow2 k * k + 1) + (pow2 k * k + 1)) + (predPow2 k + pow2 k) :=
      congrArg (fun x => x + (predPow2 k + pow2 k))
        (Eq.trans (congrArg (fun u => u + seqFPow2 k) ih) (congrArg (fun u => (pow2 k * k + 1) + u) ih))
    have swap1 : (pow2 k * k + 1) + (pow2 k * k + 1) =
        ((pow2 k * k + pow2 k * k) + 1) + 1 := by
      have a1 : (pow2 k * k + 1) + (pow2 k * k + 1) =
          (pow2 k * k + pow2 k * k) + (1 + 1) :=
        t05_nat_add_four_swap (pow2 k * k) 1 (pow2 k * k) 1
      exact Eq.trans a1 (Eq.symm (t03_nat_add_assoc (pow2 k * k + pow2 k * k) 1 1))
    have combinePred : (((pow2 k * k + pow2 k * k) + 1) + 1) + (predPow2 k + pow2 k) =
        ((pow2 k * k + pow2 k * k) + (pow2 k + pow2 k)) + 1 := by
      let X := pow2 k * k + pow2 k * k
      let Y := pow2 k + pow2 k
      have b1 : ((X + 1) + 1) + (predPow2 k + pow2 k) =
          (X + 1) + (1 + (predPow2 k + pow2 k)) :=
        t03_nat_add_assoc (X + 1) 1 (predPow2 k + pow2 k)
      have b2 : 1 + (predPow2 k + pow2 k) = (predPow2 k + 1) + pow2 k :=
        Eq.trans (Eq.symm (t03_nat_add_assoc 1 (predPow2 k) (pow2 k)))
          (congrArg (fun u => u + pow2 k) (t04_nat_add_comm 1 (predPow2 k)))
      have b3 : (predPow2 k + 1) + pow2 k = Y :=
        congrArg (fun u => u + pow2 k) (t30_pred_pow2_succ k)
      have b4 : (X + 1) + Y = (X + Y) + 1 := by
        have c1 : (X + 1) + Y = X + (1 + Y) := t03_nat_add_assoc X 1 Y
        have c2 : X + (1 + Y) = X + (Y + 1) := congrArg (fun u => X + u) (t04_nat_add_comm 1 Y)
        exact Eq.trans c1 (Eq.trans c2 (Eq.symm (t03_nat_add_assoc X Y 1)))
      exact Eq.trans b1
        (Eq.trans (congrArg (fun u => (X + 1) + u) (Eq.trans b2 b3)) b4)
    have dist : pow2 k * k + pow2 k * k = (pow2 k + pow2 k) * k :=
      Eq.symm (t09_nat_right_distrib (pow2 k) (pow2 k) k)
    exact Eq.trans lhs1
      (Eq.trans (congrArg (fun u => u + (predPow2 k + pow2 k)) swap1)
        (Eq.trans combinePred
          (congrArg (fun u => (u + (pow2 k + pow2 k)) + 1) dist)))

theorem t32_rfc9162_K_pow2_closed_form (d : Nat) :
    seqKPow2 d = predPow2 d * d := by
  induction d with
  | zero => rfl
  | succ k ih =>
    have fEq : seqFPow2 k = pow2 k * k + 1 := t31_rfc9162_F_pow2_closed_form k
    have lhs1 : seqKPow2 (Nat.succ k) =
        (predPow2 k * k + (pow2 k * k + 1)) + (predPow2 k + predPow2 k) :=
      congrArg (fun u => u + (predPow2 k + predPow2 k))
        (Eq.trans (congrArg (fun u => u + seqFPow2 k) ih)
          (congrArg (fun u => predPow2 k * k + u) fEq))
    have rear : (predPow2 k * k + (pow2 k * k + 1)) + (predPow2 k + predPow2 k) =
        ((predPow2 k * k + pow2 k * k) + predPow2 k) + (predPow2 k + 1) := by
      let A := predPow2 k * k
      let B := pow2 k * k
      let P := predPow2 k
      have r1 : (A + (B + 1)) + (P + P) = ((A + B) + 1) + (P + P) :=
        congrArg (fun u => u + (P + P)) (Eq.symm (t03_nat_add_assoc A B 1))
      have r2 : ((A + B) + 1) + (P + P) = ((A + B) + P) + (1 + P) :=
        t05_nat_add_four_swap (A + B) 1 P P
      have r3 : ((A + B) + P) + (1 + P) = ((A + B) + P) + (P + 1) :=
        congrArg (fun u => ((A + B) + P) + u) (t04_nat_add_comm 1 P)
      exact Eq.trans r1 (Eq.trans r2 r3)
    have stepP : ((predPow2 k * k + pow2 k * k) + predPow2 k) + (predPow2 k + 1) =
        (predPow2 k * k + pow2 k * k) + (predPow2 k + pow2 k) :=
      Eq.trans
        (congrArg (fun u => ((predPow2 k * k + pow2 k * k) + predPow2 k) + u) (t30_pred_pow2_succ k))
        (t03_nat_add_assoc (predPow2 k * k + pow2 k * k) (predPow2 k) (pow2 k))
    have dist : predPow2 k * k + pow2 k * k = (predPow2 k + pow2 k) * k :=
      Eq.symm (t09_nat_right_distrib (predPow2 k) (pow2 k) k)
    exact Eq.trans lhs1
      (Eq.trans rear
        (Eq.trans stepP
          (congrArg (fun u => u + (predPow2 k + pow2 k)) dist)))

#print axioms t01_nat_zero_add
#print axioms t02_nat_succ_add
#print axioms t03_nat_add_assoc
#print axioms t04_nat_add_comm
#print axioms t05_nat_add_four_swap
#print axioms t06_nat_zero_mul
#print axioms t07_nat_succ_mul
#print axioms t08_nat_mul_comm
#print axioms t09_nat_right_distrib
#print axioms t10_group_add_four_swap
#print axioms t11_group_left_cancel_zero
#print axioms t12_smul_zero_point
#print axioms t13_smul_add_scalar
#print axioms t14_smul_dist_point
#print axioms t15_smul_mul_scalar
#print axioms t16_ed25519_modular_completeness
#print axioms t17_cofactorless_implies_cofactored
#print axioms t18_coset_torsion_consensus_split
#print axioms t19_torsion8_mod_reduction
#print axioms t20_prime_subgroup_mod8_eq5_kills_coset_torsion
#print axioms t21_odd_scalar_involution_on_torsion8
#print axioms t22_odd_randomizer_torsion8_injective
#print axioms t23_weighted_batch2_completeness
#print axioms t24_unrandomized_rogue_r_forgery
#print axioms t25_forking_special_soundness_commitment_cancel
#print axioms t26_rfc9162_domain_separation
#print axioms t27_length_prefixed_concat_injective
#print axioms t28_merkle_inclusion_membership_soundness
#print axioms t29_streaming_frontier_popcount_telescoping
#print axioms t30_pred_pow2_succ
#print axioms t31_rfc9162_F_pow2_closed_form
#print axioms t32_rfc9162_K_pow2_closed_form

end Konu4Ed25519WebCryptoMerkleTrust0Soundness
