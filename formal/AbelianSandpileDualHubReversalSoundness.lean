/-
SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
SPDX-License-Identifier: MIT

Pure-Init Lean 4.36.0 Soundness Proof for Abelian Sandpile Dual-Hub Sign Reversal
and Algebraic Refutation of BLG-D2A82BA8 OEIS Novelty Claim:
  1. Proves `lucas (k + 3) - 2 * fib (k + 3) = fib k` for ALL `k : Nat`, establishing
     that the sandpile recurrent surplus on single-hub wheels vs fans satisfies
       Delta(n) = (L_{2n} - 2) - 2 * F_{2n} = F_{2n - 3} - 2 = A001519(n - 1) - 2
     for all `n >= 2` (a constant shift -2 of OEIS A001519, ineligible for OEIS).
  2. Proves the Active-Relay Dual-Hub Sandpile Sign-Reversal Theorem: adding one active
     relay hub connected to all `n` rim depots (`BW_n` vs `BF_n`) reverses the inequality
     `tau(W_n) >= 2 * tau(F_n)` into `tau(BW_n) < 2 * tau(BF_n)` for ALL `n >= 1`, with
     exact deficit `2 * tau(BF_n) - tau(BW_n) = n * (S_{n - 1} + 1) > 0`
     (`n = 3..11` values: `[15, 64, 285, 1260, 5467, 23296, 97785, 405460, 1664487]`).

Zero external imports, zero sorry, zero decide. KURAL-3 compliant (0 chr(36)).
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
Package: KOTA-K4-fsporkulub-202612050705 | Work Item: IS-BLG-D2A82BA8
-/

namespace AbelianSandpileDualHubReversalSoundness

/-! ## 1. Refutation of BLG-D2A82BA8 OEIS Claim: Delta(n) = F_{2n-3} - 2 = A001519(n-1) - 2 -/

def fib : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

def lucas : Nat → Int
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

theorem lucas_minus_two_fib_pair (k : Nat) :
    lucas (k + 3) - 2 * fib (k + 3) = fib k ∧
    lucas (k + 4) - 2 * fib (k + 4) = fib (k + 1) := by
  induction k with
  | zero =>
    dsimp [lucas, fib]
    omega
  | succ k ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hidx4 : k + 1 + 3 = k + 4 := by omega
    refine ⟨by rw [hidx4]; exact ih1, ?_⟩
    have hl : lucas ((k + 1 + 2) + 2) = lucas (k + 1 + 3) + lucas (k + 1 + 2) := rfl
    have hf : fib ((k + 1 + 2) + 2) = fib (k + 1 + 3) + fib (k + 1 + 2) := rfl
    have hf2 : fib (k + 2) = fib (k + 1) + fib k := rfl
    have hidx3 : k + 1 + 2 = k + 3 := by omega
    have hidx2 : k + 1 + 1 = k + 2 := by omega
    rw [hidx4, hidx3] at hl hf
    change lucas ((k + 1 + 2) + 2) - 2 * fib ((k + 1 + 2) + 2) = fib (k + 1 + 1)
    rw [hl, hf, hidx2, hf2]
    omega

theorem lucas_minus_two_fib (k : Nat) :
    lucas (k + 3) - 2 * fib (k + 3) = fib k :=
  (lucas_minus_two_fib_pair k).1

def tauWheelSingleHub (n : Nat) : Int := lucas (2 * n) - 2
def tauFanSingleHub (n : Nat) : Int := fib (2 * n)
def oeisA001519 (m : Nat) : Int := fib (2 * m - 1)

/-- Exact resolution of BLG-D2A82BA8.denetim_notu: for all `n >= 2`,
    `tau(W_n) - 2 * tau(F_n) = F_{2n-3} - 2 = A001519(n - 1) - 2`. -/
theorem blg_d2a82ba8_delta_is_shifted_a001519 (n : Nat) (hn : n ≥ 2) :
    tauWheelSingleHub n - 2 * tauFanSingleHub n = fib (2 * n - 3) - 2 ∧
    fib (2 * n - 3) = oeisA001519 (n - 1) := by
  have hk : (2 * n - 3) + 3 = 2 * n := by omega
  have hident := lucas_minus_two_fib (2 * n - 3)
  rw [hk] at hident
  have hidx : 2 * (n - 1) - 1 = 2 * n - 3 := by omega
  refine ⟨?_, ?_⟩
  · dsimp [tauWheelSingleHub, tauFanSingleHub]
    omega
  · dsimp [oeisA001519]
    rw [hidx]

/-! ## 2. Active-Relay Dual-Hub Sandpile Sign-Reversal Theorem (BW_n vs BF_n) -/

def chebT : Nat → Int
  | 0 => 2
  | 1 => 4
  | n + 2 => 4 * chebT (n + 1) - chebT n

def chebS : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => 4 * chebS (n + 1) - chebS n

theorem chebS_monotone_nonneg (n : Nat) :
    chebS n ≥ 0 ∧ chebS (n + 1) > chebS n := by
  induction n with
  | zero =>
    dsimp [chebS]
    omega
  | succ n ih =>
    rcases ih with ⟨hge, hgt⟩
    refine ⟨by omega, ?_⟩
    have hs2 : chebS ((n + 1) + 1) = 4 * chebS (n + 1) - chebS n := rfl
    rw [hs2]
    omega

theorem cheb_four_S_minus_T_pair (n : Nat) :
    4 * chebS (n + 1) - chebT (n + 1) = 2 * chebS n ∧
    4 * chebS (n + 2) - chebT (n + 2) = 2 * chebS (n + 1) := by
  induction n with
  | zero =>
    dsimp [chebS, chebT]
    omega
  | succ n ih =>
    rcases ih with ⟨ih0, ih1⟩
    have hidx2 : n + 1 + 1 = n + 2 := by omega
    refine ⟨by rw [hidx2]; exact ih1, ?_⟩
    have hs3 : chebS ((n + 1) + 2) = 4 * chebS (n + 2) - chebS (n + 1) := rfl
    have ht3 : chebT ((n + 1) + 2) = 4 * chebT (n + 2) - chebT (n + 1) := rfl
    have hs2 : chebS (n + 2) = 4 * chebS (n + 1) - chebS n := rfl
    change 4 * chebS ((n + 1) + 2) - chebT ((n + 1) + 2) = 2 * chebS (n + 1 + 1)
    rw [hs3, ht3, hidx2, hs2]
    omega

/-- Exact parity & Chebyshev-Kirchhoff bridge: `T_{n+1} - 2 = 2 * (2 * S_{n+1} - S_n - 1)`. -/
theorem chebT_minus_two_even_bridge (n : Nat) :
    chebT (n + 1) - 2 = 2 * (2 * chebS (n + 1) - chebS n - 1) := by
  have h := (cheb_four_S_minus_T_pair n).1
  omega

/-- Spanning-tree / recurrent sandpile counts of Dual-Hub Wheel `BW_n` (`A006235`)
    and Dual-Hub Fan `BF_n` (`A317405`) for `n = m + 1 >= 1`. -/
def tauDualHubWheel (n : Nat) : Int :=
  match n with
  | 0 => 0
  | m + 1 => ((m + 1 : Nat) : Int) * (2 * chebS (m + 1) - chebS m - 1)

def tauDualHubFan (n : Nat) : Int :=
  (n : Int) * chebS n

/-- Universal Active-Relay Dual-Hub Sign-Reversal Theorem:
    For ALL `n >= 1`, `2 * tau(BF_n) - tau(BW_n) = n * (S_{n-1} + 1) >= n > 0`,
    strictly reversing the single-hub wheel-vs-fan inequality `tau(W_n) >= 2 * tau(F_n)`. -/
theorem dual_hub_sandpile_sign_reversal (m : Nat) :
    2 * tauDualHubFan (m + 1) - tauDualHubWheel (m + 1) =
      ((m + 1 : Nat) : Int) * (chebS m + 1) ∧
    2 * tauDualHubFan (m + 1) - tauDualHubWheel (m + 1) ≥ ((m + 1 : Nat) : Int) := by
  let N : Int := ((m + 1 : Nat) : Int)
  have hs_nonneg : chebS m ≥ 0 := (chebS_monotone_nonneg m).1
  have hN_pos : N ≥ 1 := by dsimp [N]; omega
  have hident :
      2 * tauDualHubFan (m + 1) - tauDualHubWheel (m + 1) = N * (chebS m + 1) := by
    dsimp [tauDualHubFan, tauDualHubWheel, N]
    grind
  have hmul : N * chebS m ≥ 0 := Int.mul_nonneg (by omega) hs_nonneg
  have hge : N * (chebS m + 1) ≥ N := by
    have hexp : N * (chebS m + 1) = N * chebS m + N := by grind
    omega
  exact ⟨hident, by rw [hident]; exact hge⟩

/-- Exact initial terms verification (`n = 3, 4, 5`: deficits `15, 64, 285`). -/
theorem dual_hub_deficit_small_terms :
    2 * tauDualHubFan 3 - tauDualHubWheel 3 = 15 ∧
    2 * tauDualHubFan 4 - tauDualHubWheel 4 = 64 ∧
    2 * tauDualHubFan 5 - tauDualHubWheel 5 = 285 := by
  dsimp [tauDualHubFan, tauDualHubWheel, chebS]
  omega

#print axioms blg_d2a82ba8_delta_is_shifted_a001519
#print axioms chebT_minus_two_even_bridge
#print axioms dual_hub_sandpile_sign_reversal
#print axioms dual_hub_deficit_small_terms

end AbelianSandpileDualHubReversalSoundness
