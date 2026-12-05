/-
SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
SPDX-License-Identifier: MIT

Pure-Init Lean 4.36.0 Soundness Proof for Infinite FIFO-k Hitting-Time Reversal Families:
  1. Orbit-automorphism symmetry deduction (without prior symmetry assumptions) for
     clique vertices in G_trap(s) and twin vertices in G_double(r).
  2. Exact Bellman uniqueness (via polynomial Cramer left-annihilators) and explicit
     polynomial witness existence for G_trap(s) at k = 0 (5 states) and k = 1 (10 states),
     proving H_1(s) > H_0(s) for ALL s >= 3 with sharp threshold s = 3 (GCQRVg).
  3. Exact Bellman uniqueness and explicit polynomial witness existence for G_double(r)
     at k = 0 (7 states), k = 1 (15 states), and k = 2 (23 states), proving the strict
     double reversal H_0(r) < H_1(r) < H_2(r) for ALL r >= 2 (r = 2 is H?`bCrs).

Zero external imports, zero sorry, zero decide. KURAL-3 compliant (0 chr(36)).
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOTA-K4-fsporkulub-202612050705 | Work Item: ALT-FIFO2-N9-GCQRVG-20261204
-/

namespace Fifo2TrapAndDoubleReversalSoundness

theorem cancel_pos_factor (a x y : Int) (ha : a > 0) (h : a * x = a * y) : x = y := by
  have hdiff : a * (x - y) = 0 := by grind
  cases Int.mul_eq_zero.mp hdiff with
  | inl ha0 => omega
  | inr hxy => omega

theorem g_trap_clique_orbit_symmetry (s D hHub sumAll : Int) (c : Nat → Int)
    (hs : s ≥ 1)
    (hbell : ∀ i, s * c i = s * D + hHub + sumAll - c i)
    (i j : Nat) : c i = c j := by
  have hi : (s + 1) * c i = s * D + hHub + sumAll := by have := hbell i; grind
  have hj : (s + 1) * c j = s * D + hHub + sumAll := by have := hbell j; grind
  exact cancel_pos_factor (s + 1) (c i) (c j) (by omega) (by rw [hi, hj])

theorem g_double_twin_orbit_symmetry (D hB hD hT : Int) (a : Nat → Int)
    (hbell : ∀ i, 3 * a i = 3 * D + hB + hD + hT)
    (i j : Nat) : a i = a j := by
  have hi := hbell i
  have hj := hbell j
  omega

structure GTrapK0System (s D : Int) where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  eq0 : 2 * h0 = 2 * D + h1
  eq1 : 3 * h1 = 3 * D + h0 + h2
  eq2 : 2 * h2 = 2 * D + h1 + h3
  eq3 : (s + 2) * h3 = (s + 2) * D + h2 + s * h4
  eq4 : s * h4 = s * D + h3 + (s - 1) * h4

def GTrapK0Witness (s : Int) : GTrapK0System s 11 where
  h0 := (((s + 1) * s) + 29)
  h1 := ((((2 * s) + 2) * s) + 36)
  h2 := ((((5 * s) + 5) * s) + 46)
  h3 := ((((8 * s) + 8) * s) + 34)
  h4 := ((((8 * s) + 19) * s) + 34)
  eq0 := by grind
  eq1 := by grind
  eq2 := by grind
  eq3 := by grind
  eq4 := by grind

theorem GTrapK0_unique {s D : Int} (sys : GTrapK0System s D) :
    11 * sys.h0 = ((s + 1) * s + 29) * D := by
  have h_ident : 11 * sys.h0 - ((s + 1) * s + 29) * D =
        7 * (2 * sys.h0 - (2 * D + sys.h1)) +
        3 * (3 * sys.h1 - (3 * D + sys.h0 + sys.h2)) +
        2 * (2 * sys.h2 - (2 * D + sys.h1 + sys.h3)) +
        1 * ((s + 2) * sys.h3 - ((s + 2) * D + sys.h2 + s * sys.h4)) +
        s * (s * sys.h4 - (s * D + sys.h3 + (s - 1) * sys.h4)) := by grind
  have z0 : 2 * sys.h0 - (2 * D + sys.h1) = 0 := by have := sys.eq0; omega
  have z1 : 3 * sys.h1 - (3 * D + sys.h0 + sys.h2) = 0 := by have := sys.eq1; omega
  have z2 : 2 * sys.h2 - (2 * D + sys.h1 + sys.h3) = 0 := by have := sys.eq2; omega
  have z3 : (s + 2) * sys.h3 - ((s + 2) * D + sys.h2 + s * sys.h4) = 0 := by have := sys.eq3; omega
  have z4 : s * sys.h4 - (s * D + sys.h3 + (s - 1) * sys.h4) = 0 := by have := sys.eq4; omega
  rw [z0, z1, z2, z3, z4] at h_ident
  omega

structure GTrapK1System (s D : Int) where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  h5 : Int
  h6 : Int
  h7 : Int
  h8 : Int
  h9 : Int
  eq0 : 2 * h0 = 2 * D + h1
  eq1 : 2 * h1 = 2 * D + h2
  eq2 : h2 = 1 * D + h3
  eq3 : (s + 1) * h3 = (s + 1) * D + s * h4
  eq4 : (s - 1) * h4 = (s - 1) * D + (s - 1) * h5
  eq5 : (s - 1) * h5 = (s - 1) * D + (s - 2) * h5 + h6
  eq6 : (s + 1) * h6 = (s + 1) * D + (s - 1) * h4 + h7
  eq7 : h7 = 1 * D + h8
  eq8 : 2 * h8 = 2 * D + h9
  eq9 : h9 = 1 * D

def GTrapK1Witness (s : Int) : GTrapK1System s (16 * (s + 1)) where
  h0 := ((((((2 * s) + 4) * s) + 39) * s) + 32)
  h1 := ((((((4 * s) + 8) * s) + 46) * s) + 32)
  h2 := ((((((8 * s) + 16) * s) + 60) * s) + 32)
  h3 := ((((((8 * s) + 16) * s) + 44) * s) + 16)
  h4 := ((((((8 * s) + 24) * s) + 44) * s) + 28)
  h5 := ((((((8 * s) + 24) * s) + 28) * s) + 12)
  h6 := ((((((8 * s) + 8) * s) + 28) * s) + 28)
  h7 := ((40 * s) + 40)
  h8 := ((24 * s) + 24)
  h9 := ((16 * s) + 16)
  eq0 := by grind
  eq1 := by grind
  eq2 := by grind
  eq3 := by grind
  eq4 := by grind
  eq5 := by grind
  eq6 := by grind
  eq7 := by grind
  eq8 := by grind
  eq9 := by grind

theorem GTrapK1_unique {s D : Int} (hs : s ≥ 2) (sys : GTrapK1System s D) :
    (16 * (s + 1)) * sys.h0 = ((((2 * s + 4) * s + 39) * s + 32)) * D := by
  have h_ident : (s - 1) * ((16 * (s + 1))) * sys.h0 - (s - 1) * (((((2 * s + 4) * s + 39) * s + 32))) * D =
        (((8 * s) * s) - 8) * (2 * sys.h0 - (2 * D + sys.h1)) +
        (((4 * s) * s) - 4) * (2 * sys.h1 - (2 * D + sys.h2)) +
        (((4 * s) * s) - 4) * (sys.h2 - (1 * D + sys.h3)) +
        ((4 * s) - 4) * ((s + 1) * sys.h3 - ((s + 1) * D + s * sys.h4)) +
        (((2 * s) + 2) * s) * ((s - 1) * sys.h4 - ((s - 1) * D + (s - 1) * sys.h5)) +
        ((((2 * s) * s) - 2) * s) * ((s - 1) * sys.h5 - ((s - 1) * D + (s - 2) * sys.h5 + sys.h6)) +
        (((2 * s) - 2) * s) * ((s + 1) * sys.h6 - ((s + 1) * D + (s - 1) * sys.h4 + sys.h7)) +
        (((2 * s) - 2) * s) * (sys.h7 - (1 * D + sys.h8)) +
        ((s - 1) * s) * (2 * sys.h8 - (2 * D + sys.h9)) +
        ((s - 1) * s) * (sys.h9 - (1 * D)) := by grind
  have z0 : 2 * sys.h0 - (2 * D + sys.h1) = 0 := by have := sys.eq0; omega
  have z1 : 2 * sys.h1 - (2 * D + sys.h2) = 0 := by have := sys.eq1; omega
  have z2 : sys.h2 - (1 * D + sys.h3) = 0 := by have := sys.eq2; omega
  have z3 : (s + 1) * sys.h3 - ((s + 1) * D + s * sys.h4) = 0 := by have := sys.eq3; omega
  have z4 : (s - 1) * sys.h4 - ((s - 1) * D + (s - 1) * sys.h5) = 0 := by have := sys.eq4; omega
  have z5 : (s - 1) * sys.h5 - ((s - 1) * D + (s - 2) * sys.h5 + sys.h6) = 0 := by have := sys.eq5; omega
  have z6 : (s + 1) * sys.h6 - ((s + 1) * D + (s - 1) * sys.h4 + sys.h7) = 0 := by have := sys.eq6; omega
  have z7 : sys.h7 - (1 * D + sys.h8) = 0 := by have := sys.eq7; omega
  have z8 : 2 * sys.h8 - (2 * D + sys.h9) = 0 := by have := sys.eq8; omega
  have z9 : sys.h9 - (1 * D) = 0 := by have := sys.eq9; omega
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9] at h_ident
  have h_prod : (s - 1) * ((16 * (s + 1)) * sys.h0) = (s - 1) * (((((2 * s + 4) * s + 39) * s + 32)) * D) := by
    clear z0 z1 z2 z3 z4 z5 z6 z7 z8 z9; grind
  exact cancel_pos_factor (s - 1) _ _ (by omega) h_prod

structure GDoubleK0System (r D : Int) where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  h5 : Int
  h6 : Int
  eq0 : 2 * h0 = 2 * D + h1
  eq1 : 3 * h1 = 3 * D + h0 + h2
  eq2 : 2 * h2 = 2 * D + h1 + h3
  eq3 : (r + 3) * h3 = (r + 3) * D + h2 + h4 + r * h5
  eq4 : (r + 1) * h4 = (r + 1) * D + h3 + r * h5
  eq5 : 3 * h5 = 3 * D + h3 + h4 + h6
  eq6 : r * h6 = r * D + r * h5

def GDoubleK0Witness (r : Int) : GDoubleK0System r (22 * (r + 2)) where
  h0 := ((((12 * r) + 86) * r) + 124)
  h1 := ((((24 * r) + 128) * r) + 160)
  h2 := ((((60 * r) + 232) * r) + 224)
  h3 := ((((96 * r) + 292) * r) + 200)
  h4 := ((((96 * r) + 424) * r) + 244)
  h5 := ((((96 * r) + 402) * r) + 310)
  h6 := ((((96 * r) + 424) * r) + 354)
  eq0 := by grind
  eq1 := by grind
  eq2 := by grind
  eq3 := by grind
  eq4 := by grind
  eq5 := by grind
  eq6 := by grind

theorem GDoubleK0_unique {r D : Int} (hr : r ≥ 1) (sys : GDoubleK0System r D) :
    11 * sys.h0 = (6 * r + 31) * D := by
  have h_ident : (2 * r * (r + 2)) * (11) * sys.h0 - (2 * r * (r + 2)) * ((6 * r + 31)) * D =
        (((14 * r) + 28) * r) * (2 * sys.h0 - (2 * D + sys.h1)) +
        (((6 * r) + 12) * r) * (3 * sys.h1 - (3 * D + sys.h0 + sys.h2)) +
        (((4 * r) + 8) * r) * (2 * sys.h2 - (2 * D + sys.h1 + sys.h3)) +
        (((2 * r) + 4) * r) * ((r + 3) * sys.h3 - ((r + 3) * D + sys.h2 + sys.h4 + r * sys.h5)) +
        (((2 * r) + 4) * r) * ((r + 1) * sys.h4 - ((r + 1) * D + sys.h3 + r * sys.h5)) +
        ((((2 * r) + 4) * r) * r) * (3 * sys.h5 - (3 * D + sys.h3 + sys.h4 + sys.h6)) +
        (((2 * r) + 4) * r) * (r * sys.h6 - (r * D + r * sys.h5)) := by grind
  have z0 : 2 * sys.h0 - (2 * D + sys.h1) = 0 := by have := sys.eq0; omega
  have z1 : 3 * sys.h1 - (3 * D + sys.h0 + sys.h2) = 0 := by have := sys.eq1; omega
  have z2 : 2 * sys.h2 - (2 * D + sys.h1 + sys.h3) = 0 := by have := sys.eq2; omega
  have z3 : (r + 3) * sys.h3 - ((r + 3) * D + sys.h2 + sys.h4 + r * sys.h5) = 0 := by have := sys.eq3; omega
  have z4 : (r + 1) * sys.h4 - ((r + 1) * D + sys.h3 + r * sys.h5) = 0 := by have := sys.eq4; omega
  have z5 : 3 * sys.h5 - (3 * D + sys.h3 + sys.h4 + sys.h6) = 0 := by have := sys.eq5; omega
  have z6 : r * sys.h6 - (r * D + r * sys.h5) = 0 := by have := sys.eq6; omega
  rw [z0, z1, z2, z3, z4, z5, z6] at h_ident
  have h_prod : (2 * r * (r + 2)) * (11 * sys.h0) = (2 * r * (r + 2)) * ((6 * r + 31) * D) := by
    clear z0 z1 z2 z3 z4 z5 z6; grind
  have h_pos : (2 * r * (r + 2)) > 0 := by
    exact Int.mul_pos (by omega) (by omega)
  exact cancel_pos_factor (2 * r * (r + 2)) _ _ h_pos h_prod

structure GDoubleK1System (r D : Int) where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  h5 : Int
  h6 : Int
  h7 : Int
  h8 : Int
  h9 : Int
  h10 : Int
  h11 : Int
  h12 : Int
  h13 : Int
  h14 : Int
  eq0 : 2 * h0 = 2 * D + h1
  eq1 : 2 * h1 = 2 * D + h2
  eq2 : h2 = 1 * D + h3
  eq3 : (r + 2) * h3 = (r + 2) * D + h4 + r * h5
  eq4 : r * h4 = r * D + r * h6
  eq5 : 2 * h5 = 2 * D + h7 + h8
  eq6 : 2 * h6 = 2 * D + h8 + h9
  eq7 : r * h7 = r * D + (r - 1) * h6 + h10
  eq8 : (r - 1) * h8 = (r - 1) * D + (r - 1) * h11
  eq9 : (r + 2) * h9 = (r + 2) * D + h4 + (r - 1) * h5 + h12
  eq10 : (r + 2) * h10 = (r + 2) * D + r * h5 + h12
  eq11 : 2 * h11 = 2 * D + h7 + h9
  eq12 : h12 = 1 * D + h13
  eq13 : 2 * h13 = 2 * D + h14
  eq14 : h14 = 1 * D

def GDoubleK1Witness (r : Int) : GDoubleK1System r (16 * r * (r + 2) * (3 * r + 7)) where
  h0 := (((((((36 * r) + 279) * r) + 686) * r) + 539) * r)
  h1 := (((((((72 * r) + 462) * r) + 956) * r) + 630) * r)
  h2 := (((((((144 * r) + 828) * r) + 1496) * r) + 812) * r)
  h3 := (((((((144 * r) + 780) * r) + 1288) * r) + 588) * r)
  h4 := (((((((144 * r) + 828) * r) + 1604) * r) + 1048) * r)
  h5 := ((((((((144 * r) + 876) * r) + 1716) * r) + 920) * r) - 320)
  h6 := (((((((144 * r) + 780) * r) + 1396) * r) + 824) * r)
  h7 := ((((((((144 * r) + 828) * r) + 1460) * r) + 520) * r) - 480)
  h8 := ((((((((144 * r) + 828) * r) + 1556) * r) + 872) * r) - 160)
  h9 := ((((((((144 * r) + 636) * r) + 820) * r) + 328) * r) + 160)
  h10 := (((((((144 * r) + 636) * r) + 868) * r) + 344) * r)
  h11 := ((((((((144 * r) + 780) * r) + 1348) * r) + 648) * r) - 160)
  h12 := (((((120 * r) + 520) * r) + 560) * r)
  h13 := (((((72 * r) + 312) * r) + 336) * r)
  h14 := (((((48 * r) + 208) * r) + 224) * r)
  eq0 := by grind
  eq1 := by grind
  eq2 := by grind
  eq3 := by grind
  eq4 := by grind
  eq5 := by grind
  eq6 := by grind
  eq7 := by grind
  eq8 := by grind
  eq9 := by grind
  eq10 := by grind
  eq11 := by grind
  eq12 := by grind
  eq13 := by grind
  eq14 := by grind

theorem GDoubleK1_unique {r D : Int} (hr : r ≥ 2) (sys : GDoubleK1System r D) :
    (16 * (r + 2)) * sys.h0 = (((12 * r + 65) * r + 77)) * D := by
  have h_ident : (r * (r - 1) * (3 * r + 7)) * ((16 * (r + 2))) * sys.h0 - (r * (r - 1) * (3 * r + 7)) * ((((12 * r + 65) * r + 77))) * D =
        (((((((24 * r) + 80) * r) + 8) * r) - 112) * r) * (2 * sys.h0 - (2 * D + sys.h1)) +
        (((((((12 * r) + 40) * r) + 4) * r) - 56) * r) * (2 * sys.h1 - (2 * D + sys.h2)) +
        (((((((12 * r) + 40) * r) + 4) * r) - 56) * r) * (sys.h2 - (1 * D + sys.h3)) +
        (((((12 * r) + 16) * r) - 28) * r) * ((r + 2) * sys.h3 - ((r + 2) * D + sys.h4 + r * sys.h5)) +
        ((((((6 * r) + 20) * r) + 2) * r) - 28) * (r * sys.h4 - (r * D + r * sys.h6)) +
        ((((((((3 * r) + 10) * r) + 1) * r) - 14) * r) * r) * (2 * sys.h5 - (2 * D + sys.h7 + sys.h8)) +
        ((((((((3 * r) + 10) * r) + 1) * r) - 14) * r) * r) * (2 * sys.h6 - (2 * D + sys.h8 + sys.h9)) +
        (((((((6 * r) + 20) * r) + 2) * r) - 28) * r) * (r * sys.h7 - (r * D + (r - 1) * sys.h6 + sys.h10)) +
        ((((((6 * r) + 26) * r) + 28) * r) * r) * ((r - 1) * sys.h8 - ((r - 1) * D + (r - 1) * sys.h11)) +
        ((((((6 * r) + 8) * r) - 14) * r) * r) * ((r + 2) * sys.h9 - ((r + 2) * D + sys.h4 + (r - 1) * sys.h5 + sys.h12)) +
        (((((6 * r) + 8) * r) - 14) * r) * ((r + 2) * sys.h10 - ((r + 2) * D + r * sys.h5 + sys.h12)) +
        ((((((((3 * r) + 10) * r) + 1) * r) - 14) * r) * r) * (2 * sys.h11 - (2 * D + sys.h7 + sys.h9)) +
        (((((((6 * r) + 14) * r) - 6) * r) - 14) * r) * (sys.h12 - (1 * D + sys.h13)) +
        (((((((3 * r) + 7) * r) - 3) * r) - 7) * r) * (2 * sys.h13 - (2 * D + sys.h14)) +
        (((((((3 * r) + 7) * r) - 3) * r) - 7) * r) * (sys.h14 - (1 * D)) := by grind
  have z0 : 2 * sys.h0 - (2 * D + sys.h1) = 0 := by have := sys.eq0; omega
  have z1 : 2 * sys.h1 - (2 * D + sys.h2) = 0 := by have := sys.eq1; omega
  have z2 : sys.h2 - (1 * D + sys.h3) = 0 := by have := sys.eq2; omega
  have z3 : (r + 2) * sys.h3 - ((r + 2) * D + sys.h4 + r * sys.h5) = 0 := by have := sys.eq3; omega
  have z4 : r * sys.h4 - (r * D + r * sys.h6) = 0 := by have := sys.eq4; omega
  have z5 : 2 * sys.h5 - (2 * D + sys.h7 + sys.h8) = 0 := by have := sys.eq5; omega
  have z6 : 2 * sys.h6 - (2 * D + sys.h8 + sys.h9) = 0 := by have := sys.eq6; omega
  have z7 : r * sys.h7 - (r * D + (r - 1) * sys.h6 + sys.h10) = 0 := by have := sys.eq7; omega
  have z8 : (r - 1) * sys.h8 - ((r - 1) * D + (r - 1) * sys.h11) = 0 := by have := sys.eq8; omega
  have z9 : (r + 2) * sys.h9 - ((r + 2) * D + sys.h4 + (r - 1) * sys.h5 + sys.h12) = 0 := by have := sys.eq9; omega
  have z10 : (r + 2) * sys.h10 - ((r + 2) * D + r * sys.h5 + sys.h12) = 0 := by have := sys.eq10; omega
  have z11 : 2 * sys.h11 - (2 * D + sys.h7 + sys.h9) = 0 := by have := sys.eq11; omega
  have z12 : sys.h12 - (1 * D + sys.h13) = 0 := by have := sys.eq12; omega
  have z13 : 2 * sys.h13 - (2 * D + sys.h14) = 0 := by have := sys.eq13; omega
  have z14 : sys.h14 - (1 * D) = 0 := by have := sys.eq14; omega
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at h_ident
  have h_prod : (r * (r - 1) * (3 * r + 7)) * ((16 * (r + 2)) * sys.h0) = (r * (r - 1) * (3 * r + 7)) * ((((12 * r + 65) * r + 77)) * D) := by
    clear z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14; grind
  have h_pos : (r * (r - 1) * (3 * r + 7)) > 0 := by
    exact Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)
  exact cancel_pos_factor (r * (r - 1) * (3 * r + 7)) _ _ h_pos h_prod

structure GDoubleK2System (r D : Int) where
  h0 : Int
  h1 : Int
  h2 : Int
  h3 : Int
  h4 : Int
  h5 : Int
  h6 : Int
  h7 : Int
  h8 : Int
  h9 : Int
  h10 : Int
  h11 : Int
  h12 : Int
  h13 : Int
  h14 : Int
  h15 : Int
  h16 : Int
  h17 : Int
  h18 : Int
  h19 : Int
  h20 : Int
  h21 : Int
  h22 : Int
  eq0 : 2 * h0 = 2 * D + h1
  eq1 : 2 * h1 = 2 * D + h2
  eq2 : h2 = 1 * D + h3
  eq3 : (r + 2) * h3 = (r + 2) * D + h4 + r * h5
  eq4 : r * h4 = r * D + r * h6
  eq5 : 2 * h5 = 2 * D + h7 + h8
  eq6 : h6 = 1 * D + h9
  eq7 : (r - 1) * h7 = (r - 1) * D + (r - 1) * h10
  eq8 : (r - 1) * h8 = (r - 1) * D + (r - 1) * h11
  eq9 : (r - 1) * h9 = (r - 1) * D + (r - 1) * h11
  eq10 : 2 * h10 = 2 * D + h9 + h12
  eq11 : 2 * h11 = 2 * D + h13 + h14
  eq12 : (r + 1) * h12 = (r + 1) * D + h15 + (r - 1) * h16
  eq13 : (r + 2) * h13 = (r + 2) * D + h15 + (r - 1) * h16 + h17
  eq14 : r * h14 = r * D + (r - 1) * h10 + h18
  eq15 : h15 = 1 * D + h19
  eq16 : 2 * h16 = 2 * D + h7 + h8
  eq17 : (r - 1) * h17 = (r - 1) * D + (r - 1) * h6
  eq18 : (r + 1) * h18 = (r + 1) * D + h20 + (r - 1) * h21
  eq19 : 2 * h19 = 2 * D + h22
  eq20 : h20 = 1 * D + h19
  eq21 : h21 = 1 * D + h8
  eq22 : h22 = 1 * D

def GDoubleK2Witness (r : Int) : GDoubleK2System r (16 * (r + 2) * (2 * r + 3) * ((3 * r + 3) * r + 2)) where
  h0 := ((((((((((72 * r) + 570) * r) + 1617) * r) + 2120) * r) + 1379) * r) + 450)
  h1 := ((((((((((144 * r) + 948) * r) + 2370) * r) + 2864) * r) + 1734) * r) + 516)
  h2 := ((((((((((288 * r) + 1704) * r) + 3876) * r) + 4352) * r) + 2444) * r) + 648)
  h3 := ((((((((((288 * r) + 1608) * r) + 3444) * r) + 3664) * r) + 1932) * r) + 456)
  h4 := ((((((((((288 * r) + 1896) * r) + 4636) * r) + 5148) * r) + 2576) * r) + 528)
  h5 := ((((((((((288 * r) + 1800) * r) + 4140) * r) + 4364) * r) + 2224) * r) + 528)
  h6 := ((((((((((288 * r) + 1800) * r) + 4204) * r) + 4460) * r) + 2064) * r) + 336)
  h7 := ((((((((((288 * r) + 1704) * r) + 3644) * r) + 3580) * r) + 1872) * r) + 528)
  h8 := ((((((((((288 * r) + 1704) * r) + 3772) * r) + 3772) * r) + 1552) * r) + 144)
  h9 := ((((((((((288 * r) + 1704) * r) + 3772) * r) + 3772) * r) + 1552) * r) + 144)
  h10 := ((((((((((288 * r) + 1608) * r) + 3212) * r) + 2892) * r) + 1360) * r) + 336)
  h11 := ((((((((((288 * r) + 1608) * r) + 3340) * r) + 3084) * r) + 1040) * r) - 48)
  h12 := ((((((((((288 * r) + 1320) * r) + 1788) * r) + 636) * r) + 144) * r) + 144)
  h13 := ((((((((((288 * r) + 1320) * r) + 2460) * r) + 2572) * r) + 1472) * r) + 432)
  h14 := ((((((((((288 * r) + 1704) * r) + 3356) * r) + 2220) * r) - 416) * r) - 912)
  h15 := ((((((((240 * r) + 1080) * r) + 1720) * r) + 1280) * r) + 480)
  h16 := ((((((((((288 * r) + 1800) * r) + 4140) * r) + 4364) * r) + 2224) * r) + 528)
  h17 := ((((((((((288 * r) + 1896) * r) + 4636) * r) + 5148) * r) + 2576) * r) + 528)
  h18 := ((((((((((288 * r) + 1320) * r) + 1852) * r) + 604) * r) - 80) * r) + 336)
  h19 := ((((((((144 * r) + 648) * r) + 1032) * r) + 768) * r) + 288)
  h20 := ((((((((240 * r) + 1080) * r) + 1720) * r) + 1280) * r) + 480)
  h21 := ((((((((((288 * r) + 1800) * r) + 4204) * r) + 4460) * r) + 2064) * r) + 336)
  h22 := ((((((((96 * r) + 432) * r) + 688) * r) + 512) * r) + 192)
  eq0 := by grind
  eq1 := by grind
  eq2 := by grind
  eq3 := by grind
  eq4 := by grind
  eq5 := by grind
  eq6 := by grind
  eq7 := by grind
  eq8 := by grind
  eq9 := by grind
  eq10 := by grind
  eq11 := by grind
  eq12 := by grind
  eq13 := by grind
  eq14 := by grind
  eq15 := by grind
  eq16 := by grind
  eq17 := by grind
  eq18 := by grind
  eq19 := by grind
  eq20 := by grind
  eq21 := by grind
  eq22 := by grind

theorem GDoubleK2_unique {r D : Int} (hr : r ≥ 2) (sys : GDoubleK2System r D) :
    (16 * (r + 2) * (2 * r + 3) * ((3 * r + 3) * r + 2)) * sys.h0 = ((((((72 * r + 570) * r + 1617) * r + 2120) * r + 1379) * r + 450)) * D := by
  have h_ident : (r * (r - 1)) * ((16 * (r + 2) * (2 * r + 3) * ((3 * r + 3) * r + 2))) * sys.h0 - (r * (r - 1)) * (((((((72 * r + 570) * r + 1617) * r + 2120) * r + 1379) * r + 450))) * D =
        (((((((((((48 * r) + 168) * r) + 128) * r) - 88) * r) - 160) * r) - 96) * r) * (2 * sys.h0 - (2 * D + sys.h1)) +
        (((((((((((24 * r) + 84) * r) + 64) * r) - 44) * r) - 80) * r) - 48) * r) * (2 * sys.h1 - (2 * D + sys.h2)) +
        (((((((((((24 * r) + 84) * r) + 64) * r) - 44) * r) - 80) * r) - 48) * r) * (sys.h2 - (1 * D + sys.h3)) +
        (((((((((24 * r) + 36) * r) - 8) * r) - 28) * r) - 24) * r) * ((r + 2) * sys.h3 - ((r + 2) * D + sys.h4 + r * sys.h5)) +
        ((((((((24 * r) + 36) * r) - 8) * r) - 28) * r) - 24) * (r * sys.h4 - (r * D + r * sys.h6)) +
        ((((((((((12 * r) + 18) * r) - 4) * r) - 14) * r) - 12) * r) * r) * (2 * sys.h5 - (2 * D + sys.h7 + sys.h8)) +
        (((((((((((6 * r) + 36) * r) + 40) * r) - 20) * r) - 38) * r) - 24) * r) * (sys.h6 - (1 * D + sys.h9)) +
        (((((((((((6 * r) + 24) * r) + 28) * r) + 12) * r) + 6) * r) + 4) * r) * ((r - 1) * sys.h7 - ((r - 1) * D + (r - 1) * sys.h10)) +
        (((((((((((6 * r) + 30) * r) + 46) * r) + 22) * r) - 8) * r) - 16) * r) * ((r - 1) * sys.h8 - ((r - 1) * D + (r - 1) * sys.h11)) +
        (((((((((((6 * r) + 30) * r) + 70) * r) + 86) * r) + 48) * r) + 16) * r) * ((r - 1) * sys.h9 - ((r - 1) * D + (r - 1) * sys.h11)) +
        (((((((((((((6 * r) + 18) * r) + 4) * r) - 24) * r) - 18) * r) + 6) * r) + 8) * r) * (2 * sys.h10 - (2 * D + sys.h9 + sys.h12)) +
        ((((((((((((6 * r) + 24) * r) + 28) * r) - 4) * r) - 34) * r) - 20) * r) * r) * (2 * sys.h11 - (2 * D + sys.h13 + sys.h14)) +
        (((((((((((6 * r) + 12) * r) - 8) * r) - 16) * r) - 2) * r) + 8) * r) * ((r + 1) * sys.h12 - ((r + 1) * D + sys.h15 + (r - 1) * sys.h16)) +
        ((((((((((6 * r) + 12) * r) + 4) * r) - 12) * r) - 10) * r) * r) * ((r + 2) * sys.h13 - ((r + 2) * D + sys.h15 + (r - 1) * sys.h16 + sys.h17)) +
        (((((((((((6 * r) + 24) * r) + 28) * r) - 4) * r) - 34) * r) - 20) * r) * (r * sys.h14 - (r * D + (r - 1) * sys.h10 + sys.h18)) +
        (((((((((((12 * r) + 24) * r) - 4) * r) - 28) * r) - 12) * r) + 8) * r) * (sys.h15 - (1 * D + sys.h19)) +
        (((((((((((((6 * r) + 6) * r) - 14) * r) - 12) * r) + 8) * r) + 10) * r) - 4) * r) * (2 * sys.h16 - (2 * D + sys.h7 + sys.h8)) +
        ((((((((6 * r) + 18) * r) + 22) * r) + 10) * r) * r) * ((r - 1) * sys.h17 - ((r - 1) * D + (r - 1) * sys.h6)) +
        (((((((((6 * r) + 18) * r) + 10) * r) - 14) * r) - 20) * r) * ((r + 1) * sys.h18 - ((r + 1) * D + sys.h20 + (r - 1) * sys.h21)) +
        (((((((((((6 * r) + 15) * r) + 7) * r) - 9) * r) - 13) * r) - 6) * r) * (2 * sys.h19 - (2 * D + sys.h22)) +
        (((((((((6 * r) + 18) * r) + 10) * r) - 14) * r) - 20) * r) * (sys.h20 - (1 * D + sys.h19)) +
        (((((((((((6 * r) + 12) * r) - 8) * r) - 24) * r) - 6) * r) + 20) * r) * (sys.h21 - (1 * D + sys.h8)) +
        (((((((((((6 * r) + 15) * r) + 7) * r) - 9) * r) - 13) * r) - 6) * r) * (sys.h22 - (1 * D)) := by grind
  have z0 : 2 * sys.h0 - (2 * D + sys.h1) = 0 := by have := sys.eq0; omega
  have z1 : 2 * sys.h1 - (2 * D + sys.h2) = 0 := by have := sys.eq1; omega
  have z2 : sys.h2 - (1 * D + sys.h3) = 0 := by have := sys.eq2; omega
  have z3 : (r + 2) * sys.h3 - ((r + 2) * D + sys.h4 + r * sys.h5) = 0 := by have := sys.eq3; omega
  have z4 : r * sys.h4 - (r * D + r * sys.h6) = 0 := by have := sys.eq4; omega
  have z5 : 2 * sys.h5 - (2 * D + sys.h7 + sys.h8) = 0 := by have := sys.eq5; omega
  have z6 : sys.h6 - (1 * D + sys.h9) = 0 := by have := sys.eq6; omega
  have z7 : (r - 1) * sys.h7 - ((r - 1) * D + (r - 1) * sys.h10) = 0 := by have := sys.eq7; omega
  have z8 : (r - 1) * sys.h8 - ((r - 1) * D + (r - 1) * sys.h11) = 0 := by have := sys.eq8; omega
  have z9 : (r - 1) * sys.h9 - ((r - 1) * D + (r - 1) * sys.h11) = 0 := by have := sys.eq9; omega
  have z10 : 2 * sys.h10 - (2 * D + sys.h9 + sys.h12) = 0 := by have := sys.eq10; omega
  have z11 : 2 * sys.h11 - (2 * D + sys.h13 + sys.h14) = 0 := by have := sys.eq11; omega
  have z12 : (r + 1) * sys.h12 - ((r + 1) * D + sys.h15 + (r - 1) * sys.h16) = 0 := by have := sys.eq12; omega
  have z13 : (r + 2) * sys.h13 - ((r + 2) * D + sys.h15 + (r - 1) * sys.h16 + sys.h17) = 0 := by have := sys.eq13; omega
  have z14 : r * sys.h14 - (r * D + (r - 1) * sys.h10 + sys.h18) = 0 := by have := sys.eq14; omega
  have z15 : sys.h15 - (1 * D + sys.h19) = 0 := by have := sys.eq15; omega
  have z16 : 2 * sys.h16 - (2 * D + sys.h7 + sys.h8) = 0 := by have := sys.eq16; omega
  have z17 : (r - 1) * sys.h17 - ((r - 1) * D + (r - 1) * sys.h6) = 0 := by have := sys.eq17; omega
  have z18 : (r + 1) * sys.h18 - ((r + 1) * D + sys.h20 + (r - 1) * sys.h21) = 0 := by have := sys.eq18; omega
  have z19 : 2 * sys.h19 - (2 * D + sys.h22) = 0 := by have := sys.eq19; omega
  have z20 : sys.h20 - (1 * D + sys.h19) = 0 := by have := sys.eq20; omega
  have z21 : sys.h21 - (1 * D + sys.h8) = 0 := by have := sys.eq21; omega
  have z22 : sys.h22 - (1 * D) = 0 := by have := sys.eq22; omega
  rw [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22] at h_ident
  have h_prod : (r * (r - 1)) * ((16 * (r + 2) * (2 * r + 3) * ((3 * r + 3) * r + 2)) * sys.h0) = (r * (r - 1)) * (((((((72 * r + 570) * r + 1617) * r + 2120) * r + 1379) * r + 450)) * D) := by
    clear z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22; grind
  have h_pos : (r * (r - 1)) > 0 := by
    exact Int.mul_pos (by omega) (by omega)
  exact cancel_pos_factor (r * (r - 1)) _ _ h_pos h_prod

theorem g_trap_fifo1_strict_reversal (s : Int) (hs : s ≥ 3) :
    11 * (((2 * s + 4) * s + 39) * s + 32) -
      16 * (s + 1) * ((s + 1) * s + 29) ≥ 5 := by
  let d : Int := s - 3
  have hd : d ≥ 0 := by omega
  have hd2 : d * d ≥ 0 := Int.mul_nonneg hd hd
  have hd3 : d * (d * d) ≥ 0 := Int.mul_nonneg hd hd2
  have hexp :
      11 * (((2 * s + 4) * s + 39) * s + 32) -
        16 * (s + 1) * ((s + 1) * s + 29) =
      6 * (d * (d * d)) + 66 * (d * d) + 183 * d + 5 := by
    dsimp [d]; grind
  omega

theorem g_trap_s2_no_reversal :
    11 * (((2 * (2 : Int) + 4) * 2 + 39) * 2 + 32) -
      16 * ((2 : Int) + 1) * (((2 : Int) + 1) * 2 + 29) = -70 := by
  grind

theorem gcqrvg_s3_exact_values :
    (GTrapK0Witness 3).h0 = 41 ∧
    (GTrapK1Witness 3).h0 = 239 ∧
    16 * ((3 : Int) + 1) = 64 := by
  dsimp [GTrapK0Witness, GTrapK1Witness]; grind

theorem g_double_strict_double_reversal (r : Int) (hr : r ≥ 2) :
    11 * ((12 * r + 65) * r + 77) - 16 * (r + 2) * (6 * r + 31) ≥ 53 ∧
    (((((72 * r + 570) * r + 1617) * r + 2120) * r + 1379) * r + 450) -
      ((12 * r + 65) * r + 77) * (2 * r + 3) * ((3 * r + 3) * r + 2) ≥ 348 := by
  let d : Int := r - 2
  have hd : d ≥ 0 := by omega
  have hd2 : d * d ≥ 0 := Int.mul_nonneg hd hd
  have hd3 : d * (d * d) ≥ 0 := Int.mul_nonneg hd hd2
  have hexp1 :
      11 * ((12 * r + 65) * r + 77) - 16 * (r + 2) * (6 * r + 31) =
        36 * (d * d) + 171 * d + 53 := by
    dsimp [d]; grind
  have hexp2 :
      (((((72 * r + 570) * r + 1617) * r + 2120) * r + 1379) * r + 450) -
        ((12 * r + 65) * r + 77) * (2 * r + 3) * ((3 * r + 3) * r + 2) =
        24 * (d * (d * d)) + 192 * (d * d) + 468 * d + 348 := by
    dsimp [d]; grind
  exact ⟨by omega, by omega⟩

theorem h_bcrs_r2_exact_values :
    (6 * (2 : Int) + 31) = 43 ∧
    ((12 * (2 : Int) + 65) * 2 + 77) = 255 ∧
    16 * ((2 : Int) + 2) = 64 ∧
    (GDoubleK2Witness 2).h0 = 18024 ∧
    18024 * 560 = 2253 * 4480 := by
  dsimp [GDoubleK2Witness]; grind

#print axioms g_trap_clique_orbit_symmetry
#print axioms GTrapK0_unique
#print axioms GTrapK1_unique
#print axioms g_trap_fifo1_strict_reversal
#print axioms GDoubleK0_unique
#print axioms GDoubleK1_unique
#print axioms GDoubleK2_unique
#print axioms g_double_strict_double_reversal
#print axioms h_bcrs_r2_exact_values

end Fifo2TrapAndDoubleReversalSoundness
