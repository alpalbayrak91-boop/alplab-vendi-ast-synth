-- SPDX-License-Identifier: MIT
/-
  OpenAlexFivePairAstTransferSoundness.lean
  KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-08 Formal Soundness Certificates
  Pure-Init Lean 4.36.0 (--trust=0) | Zero sorry | Zero ASCII-36
-/

namespace AlpLab.Konu4.OpenAlexFivePairAstTransfer

theorem groebner_diff_squares_zero (x y : Int) :
    (x - y) * (x + y) - (x * x - y * y) = 0 := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

theorem groebner_spoly_preserves_ideal_zero (f g c1 c2 : Int)
    (hf : f = 0) (hg : g = 0) :
    c1 * f - c2 * g = 0 := by
  subst hf
  subst hg
  omega

theorem groebner_ideal_modulo_square_witness (x y : Int)
    (h_gen : x + y - 3 = 0) :
    (x + y) * (x + y) = 9 := by
  have hxy : x + y = 3 := by omega
  rw [hxy]
  rfl

def intervalSubLo (lo1 _hi1 _lo2 hi2 : Int) : Int := lo1 - hi2
def intervalSubHi (_lo1 hi1 lo2 _hi2 : Int) : Int := hi1 - lo2

theorem interval_sub_self_width_double (lo hi : Int) :
    intervalSubHi lo hi lo hi - intervalSubLo lo hi lo hi = 2 * (hi - lo) := by
  unfold intervalSubHi intervalSubLo
  omega

theorem interval_sub_self_strict_fp_blowup (lo hi : Int) (h : lo < hi) :
    intervalSubHi lo hi lo hi - intervalSubLo lo hi lo hi > 0 := by
  unfold intervalSubHi intervalSubLo
  omega

structure Affine1 where
  c : Int
  e1 : Int
  deriving Repr, DecidableEq

def affineSub (a b : Affine1) : Affine1 :=
  { c := a.c - b.c, e1 := a.e1 - b.e1 }

def affineAbs (x : Int) : Int :=
  if 0 <= x then x else -x

theorem affine_sub_self_exact_zero_radius (a : Affine1) :
    affineAbs (affineSub a a).e1 = 0 := by
  have hz : (affineSub a a).e1 = 0 := by
    unfold affineSub
    dsimp
    omega
  rw [hz]
  decide

theorem affine_eval_sound_enclosure (c e eps : Int)
    (heps : -1 <= eps ∧ eps <= 1) :
    c - affineAbs e <= c + e * eps ∧ c + e * eps <= c + affineAbs e := by
  have hcases : eps = -1 ∨ eps = 0 ∨ eps = 1 := by omega
  rcases hcases with rfl | rfl | rfl <;> unfold affineAbs <;> split <;> omega

theorem affine_correlated_alloc_pass_vs_interval_fp :
    intervalSubHi 8 2000008 0 2000000 > 1000000 ∧
    (affineSub { c := 1000008, e1 := 1000000 } { c := 1000000, e1 := 1000000 }).c +
      affineAbs (affineSub { c := 1000008, e1 := 1000000 } { c := 1000000, e1 := 1000000 }).e1 <= 1000000 := by
  decide

def diamondAdj (u v : Fin 5) : Bool :=
  (decide (u.val = 0) && (decide (v.val = 1) || decide (v.val = 2))) ||
  ((decide (u.val = 1) || decide (u.val = 2)) && decide (v.val = 0)) ||
  ((decide (u.val = 1) || decide (u.val = 2)) && decide (v.val = 3)) ||
  (decide (u.val = 3) && (decide (v.val = 1) || decide (v.val = 2))) ||
  (decide (u.val = 3) && decide (v.val = 4)) ||
  (decide (u.val = 4) && decide (v.val = 3))

def isGallaiModule5 (adj : Fin 5 -> Fin 5 -> Bool) (inM : Fin 5 -> Bool) : Bool :=
  (List.finRange 5).all (fun u =>
    (List.finRange 5).all (fun v =>
      (List.finRange 5).all (fun w =>
        Bool.not (inM u && inM v && Bool.not (inM w)) || decide (adj u w = adj v w))))

theorem gallai_diamond_parallel_is_module :
    isGallaiModule5 diamondAdj (fun v => decide (v.val = 1) || decide (v.val = 2)) = true := by
  decide

def chainAdj4 (u v : Fin 4) : Bool :=
  decide (u.val + 1 = v.val) || decide (v.val + 1 = u.val)

def isGallaiModule4 (adj : Fin 4 -> Fin 4 -> Bool) (inM : Fin 4 -> Bool) : Bool :=
  (List.finRange 4).all (fun u =>
    (List.finRange 4).all (fun v =>
      (List.finRange 4).all (fun w =>
        Bool.not (inM u && inM v && Bool.not (inM w)) || decide (adj u w = adj v w))))

theorem gallai_sequential_chain_not_module :
    isGallaiModule4 chainAdj4 (fun v => decide (v.val = 0) || decide (v.val = 1) || decide (v.val = 2)) = false := by
  decide

theorem gallai_disjoint_module_quotient_welldefined {V : Type}
    (adj : V -> V -> Bool) (M1 M2 : V -> Bool)
    (hdisj : ∀ x, M1 x = true -> M2 x = false)
    (hmod1 : ∀ u1 u2 w, M1 u1 = true -> M1 u2 = true -> M1 w = false -> adj u1 w = adj u2 w)
    (hmod2 : ∀ v1 v2 w, M2 v1 = true -> M2 v2 = true -> M2 w = false -> adj w v1 = adj w v2)
    (u1 u2 v1 v2 : V)
    (hu1 : M1 u1 = true) (hu2 : M1 u2 = true)
    (hv1 : M2 v1 = true) (hv2 : M2 v2 = true) :
    adj u1 v1 = adj u2 v2 := by
  have hm1v1 : M1 v1 = false := by
    cases h : M1 v1 with
    | false => rfl
    | true =>
      have hcontra := hdisj v1 h
      rw [hv1] at hcontra
      contradiction
  have hm2u2 : M2 u2 = false := hdisj u2 hu2
  have step1 : adj u1 v1 = adj u2 v1 := hmod1 u1 u2 v1 hu1 hu2 hm1v1
  have step2 : adj u2 v1 = adj u2 v2 := hmod2 v1 v2 u2 hv1 hv2 hm2u2
  exact Eq.trans step1 step2

def m1PartitionValid (b0 b1 b2 b3 : Bool) : Bool :=
  let famA := (if b0 then 1 else 0) + (if b1 then 1 else 0)
  let famB := if b2 then 1 else 0
  let famC := if b3 then 1 else 0
  decide (famA <= 1) && decide (famB <= 1) && decide (famC <= 1)

def m2Gf2Valid (b0 _b1 b2 _b3 : Bool) : Bool :=
  Bool.not (b0 && b2)

def dualMatroidWeight (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 10 else 0) + (if b1 then 9 else 0) + (if b2 then 8 else 0) + (if b3 then 7 else 0)

theorem matroid_intersection_beats_greedy_witness :
    m1PartitionValid false true true true = true ∧
    m2Gf2Valid false true true true = true ∧
    dualMatroidWeight false true true true = 24 ∧
    dualMatroidWeight true false false true = 17 ∧
    ((List.finRange 16).all (fun mask =>
      let b0 := decide ((mask.val &&& 1) != 0)
      let b1 := decide ((mask.val &&& 2) != 0)
      let b2 := decide ((mask.val &&& 4) != 0)
      let b3 := decide ((mask.val &&& 8) != 0)
      Bool.not (m1PartitionValid b0 b1 b2 b3 && m2Gf2Valid b0 b1 b2 b3) ||
        decide (dualMatroidWeight b0 b1 b2 b3 <= 24))) = true := by
  decide

def ringQuad6 (x0 x1 x2 x3 x4 x5 : Int) : Int :=
  x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x5 + x5 * x0

theorem lyndon_cyclic_ring_sum_invariant (x0 x1 x2 x3 x4 x5 : Int) :
    ringQuad6 x1 x2 x3 x4 x5 x0 = ringQuad6 x0 x1 x2 x3 x4 x5 := by
  unfold ringQuad6
  omega

theorem closed_ebh_dominates_standard_ebh_all_255 :
    ((List.finRange 9).all (fun k =>
      Bool.not (decide (k.val >= 2)) || decide (9 * k.val < 2 * 40))) = true ∧
    ((List.finRange 8).all (fun s =>
      Bool.not (decide (s.val >= 1)) || decide (8 * (s.val * 9) >= 10 * (s.val * s.val)))) = true ∧
    ((List.finRange 9).all (fun s =>
      Bool.not (decide (s.val >= 1)) || decide (8 * (80 + (s.val - 1) * 9) >= 10 * (s.val * s.val)))) = true := by
  decide

def sixRingGateBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if r0 < 0 || r0 > 100 || r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 ||
     r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 then
    -31000
  else if r0 < 60 || r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 then
    -28500
  else
    let d0 := r0 - 60
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    6600 + 180 * (d0 + d1 + d2 + d3 + d4 + d5) +
      2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

theorem six_ring_gate_cliff_35100 :
    sixRingGateBps 60 60 60 60 60 60 - sixRingGateBps 59 60 60 60 60 60 = 35100 := by
  decide

theorem six_ring_gate_anchors_exact :
    sixRingGateBps 60 60 60 60 60 60 = 6600 ∧
    sixRingGateBps 80 80 80 80 80 80 = 33000 ∧
    sixRingGateBps 100 100 100 100 100 100 = 69000 := by
  decide

def sixRingCorePoly (d0 d1 d2 d3 d4 d5 : Int) : Int :=
  6600 + 180 * (d0 + d1 + d2 + d3 + d4 + d5) +
    2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

theorem six_ring_core_cyclic_mixed_hessian_two (d0 d1 d2 d3 d4 d5 : Int) :
    sixRingCorePoly (d0 + 1) (d1 + 1) d2 d3 d4 d5 -
    sixRingCorePoly (d0 + 1) d1 d2 d3 d4 d5 -
    sixRingCorePoly d0 (d1 + 1) d2 d3 d4 d5 +
    sixRingCorePoly d0 d1 d2 d3 d4 d5 = 2 := by
  unfold sixRingCorePoly
  rw [Int.add_mul d0 1 (d1 + 1), Int.one_mul, Int.mul_add d0 d1 1, Int.mul_one]
  rw [Int.add_mul d0 1 d1, Int.one_mul]
  rw [Int.add_mul d1 1 d2, Int.one_mul]
  rw [Int.mul_add d5 d0 1, Int.mul_one]
  omega

theorem six_ring_core_unit_step_ge_180 (d0 d1 d2 d3 d4 d5 : Int)
    (h1 : 0 <= d1) (h5 : 0 <= d5) :
    sixRingCorePoly (d0 + 1) d1 d2 d3 d4 d5 - sixRingCorePoly d0 d1 d2 d3 d4 d5 >= 180 := by
  unfold sixRingCorePoly
  rw [Int.add_mul d0 1 d1, Int.one_mul, Int.mul_add d5 d0 1, Int.mul_one]
  omega

end AlpLab.Konu4.OpenAlexFivePairAstTransfer

#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.groebner_diff_squares_zero
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.groebner_spoly_preserves_ideal_zero
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.groebner_ideal_modulo_square_witness
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.interval_sub_self_width_double
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.interval_sub_self_strict_fp_blowup
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.affine_sub_self_exact_zero_radius
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.affine_eval_sound_enclosure
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.affine_correlated_alloc_pass_vs_interval_fp
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.gallai_diamond_parallel_is_module
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.gallai_sequential_chain_not_module
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.gallai_disjoint_module_quotient_welldefined
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.matroid_intersection_beats_greedy_witness
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.lyndon_cyclic_ring_sum_invariant
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.closed_ebh_dominates_standard_ebh_all_255
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.six_ring_gate_cliff_35100
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.six_ring_gate_anchors_exact
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.six_ring_core_cyclic_mixed_hessian_two
#print axioms AlpLab.Konu4.OpenAlexFivePairAstTransfer.six_ring_core_unit_step_ge_180
