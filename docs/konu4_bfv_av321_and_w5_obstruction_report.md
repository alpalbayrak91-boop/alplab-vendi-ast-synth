# KONU-4 Technical Report (Turn 5): Exact Realizable Increasing-Root Profiles `r_{Av(321)}(1..100)`, Two-Chain Minkowski Transfer, and `w = 5` / `K_{p,q}` Maximal-Chain Obstructions

## 1. Executive Summary & Literature Anchor
This report extends the AlpLab `KONU-4` investigation of **Mathilde Bouvel, Guillaume Fertin, and Stephane Vialette**, *"Equitable Increasing Decompositions of Permutations"* (`arXiv:2612.05879v1`, posted December 3, 2026; `https://arxiv.org/abs/2612.05879`, Sections 5.2 and 6):

1. **Exact `Av_n(321)` Increasing-Root Profile Sequence `r_{Av(321)}(1..100)` (`[KESIN]`)**:
   Motivated by Section 5.2 (which studies equitable increasing decompositions inside `Av_n(321)` via bipartite/two-chain matching), we resolve the complete realizable profile problem
   `R_{Av(321)}(n) = { E*(pi) : pi in Av_n(321) }` and `r_{Av(321)}(n) = |R_{Av(321)}(n)|`
   for **every** `n = 1..100` (`0` gaps):
   - Out of the `712` additive-semigroup-closed profiles realized in `S_n` across `n = 1..100`, exactly **`700`** are realized in `Av_n(321)` (100% by `G <= 4` block-inflated 321-avoiding permutations, accompanied by `2,010` independently verified `O(n)` explicit `k`-root partition certificates and an exact Catalan brute-force check across all `23,713` permutations in `Av_n(321)` for `n = 1..10`).
   - Exactly **`12`** `S_n`-realizable profiles across `n = 1..100` are **impossible** inside `Av_n(321)` (`10` blocked by **Matching-Defect Rigidity** and `2` blocked by **2-Chain Variable-`m` Minkowski Disjunctive Transfer**).
2. **Three-Way Infinite Separation & First Two-Prime-Factor Separation at `n = 108` (`[KESIN]`)**:
   - For every pair of odd coprime integers `p, q >= 3`, `n = 2*p*q` satisfies the strict three-way hierarchy
     `r_{Av(321)}(2*p*q) < r(2*p*q) < u(2*p*q)`, beginning at `n = 30` (`16 < 17 < 18`).
   - Even more strikingly, whereas `S_n` realizes **every** upward-closed divisor profile whenever `omega(n) <= 2` (`r(n) = u(n)`), we prove that `Av_{108}(321)` at `n = 108 = 2^2 * 3^3` (`omega(108) = 2`) **cannot** realize `(4, 12, 18, 36, 54)`, establishing `r_{Av(321)}(108) <= 32 < 33 = r(108) = u(108)`!
3. **Three Novel OEIS Integer Sequences (`0` Matches in Local `OEIS 2026-01` & Live `oeis.org`)**:
   - `r_{Av(321)}(1..100)` (proper-divisor increasing-root profiles in `Av_n(321)`): `0` matches on `[28..60]` and `[28..50]` (`+/-1` shifted audit also `0`).
   - `r_{Av(321)}^{full}(1..100) = r_{Av(321)}(n) + 2` (full-divisor convention including `{1, n}`, parallel to `A096827` where `A096827(n) = u(n) + 2`): `0` matches.
   - Separation dimensions `{ n : r_{Av(321)}(n) < r(n) } = 30, 42, 60, 66, 70, 78, 84, 90, 102, 108, 110, ...`: `0` matches (note `105 = 3*5*7` is absent because `r_{Av(321)}(105) = r(105) = u(105) = 18`, while `108 = 2^2 * 3^3` is present!).
4. **Unconditional `w = 5` Multi-Commodity Maximal-Chain Obstruction at `n = 180` & `K_{p,q}` Submatrix Floor-Capacity Theorem (`[KESIN]`)**:
   - Across all `70 * 715 * 1001 = 50,100,050` maximal-chain allocations in `Comp(4,5) x Comp(9,5) x Comp(10,5)` at `n = 180`, `50,095,740` (`99.9914%`) pass `w = 5` simplex domination directly, leaving `61` canonical `S_5`-orbits (`4,310` ordered triples).
   - Enforcing the exact maximal-chain non-extension axiom (`maximalChain_nonmember_disjoint_signature`) eliminates **`61 / 61` orbits (`100% UNSAT` in 1 iteration)** across **all finite posets** of size `180` with `w = 5` maximal chains, upgrading `w >= 5` to **`w >= 6`** unconditionally (with sharpness witnesses on orbits `[04]` and `[44]` showing that omitting chain maximality allows fake 6-maximal-chain posets).
   - For complete bipartite posets `K_{p,q} = I_p^{rev} oplus I_q^{rev}` (`w = p*q` maximal chains), we derive the exact **Submatrix Floor-Capacity Theorem**, exhibit the Lean-proved `K_{4,4}` counterexample `x = (4, 2, 1, 11), y = (9, 23, 8, 2)` at `n = 60, k = 5` (`0 / 15,504` valid matrices despite both antichain ceiling sums `<= 5`), and exhaustively verify all `3,608,699` `4,9,10`-feasible sorted weight pairs on `K_{3,3}` (`w = 9`) at `n = 180` (`0` counterexamples).

## 2. Exact `r_{Av(321)}(1..100)` Table and Blocked Profiles

### 2.1 Exact Values `r_{Av(321)}(1..100)`
`[1, 1, 1, 2, 1, 4, 1, 3, 2, 4, 1, 8, 1, 4, 4, 4, 1, 8, 1, 8, 4, 4, 1, 13, 2, 4, 3, 8, 1, 16, 1, 5, 4, 4, 4, 18, 1, 4, 4, 13, 1, 16, 1, 8, 8, 4, 1, 19, 2, 8, 4, 8, 1, 13, 4, 13, 4, 4, 1, 42, 1, 4, 8, 6, 4, 16, 1, 8, 4, 16, 1, 33, 1, 4, 8, 8, 4, 16, 1, 19, 4, 4, 1, 41, 4, 4, 4, 13, 1, 40, 4, 8, 4, 4, 4, 26, 1, 8, 8, 18]`

### 2.2 Complete Classification of the `12` Impossible `S_n`-Profiles in `Av_n(321)` (`n <= 100`)

| Dimension `n` | `r_{Av(321)}(n)` | `r(n)` | `u(n)` | Blocked `S_n`-Profile `F` | Exact Obstruction Mechanism |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `30` | `16` | `17` | `18` | `(6, 10)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `42` | `16` | `17` | `18` | `(6, 14)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `60` | `42` | `44` | `48` | `(12, 20)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `60` | `42` | `44` | `48` | `(4, 10, 12, 20, 30)` | 2-Chain Minkowski Transfer (`4, 10 => 6 or 15`) |
| `66` | `16` | `17` | `18` | `(6, 22)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `70` | `16` | `17` | `18` | `(10, 14)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `78` | `16` | `17` | `18` | `(6, 26)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `84` | `41` | `43` | `48` | `(12, 28)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `84` | `41` | `43` | `48` | `(4, 12, 14, 28, 42)` | 2-Chain Minkowski Transfer (`4, 14 => 6 or 21`) |
| `90` | `40` | `43` | `48` | `(6, 10, 18, 30)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `90` | `40` | `43` | `48` | `(10, 18, 30)` | Matching-Defect Rigidity (`2 in E*` or principal) |
| `90` | `40` | `43` | `48` | `(18, 30)` | Matching-Defect Rigidity (`2 in E*` or principal) |

## 3. Formal Lean 4 Proofs (`formal/Konu4BfvAv321AndW5ObstructionSoundness.lean`)
Compiled in Pure-Init Lean 4 (`0` external/Mathlib imports, `0` `sorryAx`, `0` `set_option`, `0` warnings/errors, `--trust=0`):
- `skewTwo_principal_filter_iff` & `chainLength_dvd_iff_divisor_dvd`: Every principal divisor filter `up{k}` is realized in `Av_n(321)` by the 2-component skew-sum `iota_{n/k} ominus iota_{(k-1)*n/k}`.
- `even_cross_edge_yields_half_root_count`, `av321_matching_defect_rigidity`, & `av321_strict_three_way_gap_2pq`: Any `pi in Av_{2m}(321)` avoiding `m in E*(pi)` (`2`-chains of size `m`) has zero cross-comparabilities (`pi = iota_a ominus iota_{2m-a}` with `a` odd), forcing `E*(pi)` to be principal and proving `r_{Av(321)}(2*p*q) < r(2*p*q) < u(2*p*q)`.
- `av321_60_b4_narrows_to_13_14_15`, `av321_60_d10_closes_13_14_15`, & `av321_60_four_and_ten_force_six_or_fifteen`: Universal proof across all `1 <= a <= 29`, all `b0..b3 <= 15` summing to `a`, and all `d0..d9 <= 6` summing to `a` that `4 in E*(pi)` and `10 in E*(pi)` force `6 in E*(pi)` or `15 in E*(pi)` for every `pi in Av_{60}(321)`.
- `maximalChain_comparable_iff_share_chain`, `maximalChain_nonmember_disjoint_signature`, & `no_maximalChainPoset_three_star_bridges`: Arbitrary-`w` maximal-chain signature theory proving soundness of the exact `w = 5` non-extension axiom and the universal 3-star-bridge contradiction.
- `kpq_ceiling_insufficiency_counterexample_60`: Formal proof of the `K_{4,4}` counterexample `x = (4, 2, 1, 11), y = (9, 23, 8, 2)` at `n = 60, k = 5, L = 12`.

## 4. Clean-Room Verification Commands & Determinism Digest
- **Standalone Verifier**:
  `python3 tools/konu4_bfv_av321_and_w5_obstruction.py --live-oeis`
  - Verified Output:
    `AV321_REALIZED=700/712 CERTS=2010 BLOCKED_RIG=10 BLOCKED_MINK=2 CATALAN_PERMS_N1_10=23713`
    `W5_ORBITS=61 W5_EXCEPTION_TRIPLES=4310/50100050 K44_VALID=0/15504 SHA256=955e075d6f659695196b3dcb461f9a844d227501d173254da890c89f7c8fdefe`
    `LIVE_OEIS={'r_Av321_28_50': 0, 'r_Av321_full_28_50': 0, 'gap_dims_30_to_110': 0}`
- **Unit Test Suite**:
  `python3 -m unittest -v tests/test_konu4_bfv_av321_and_w5_obstruction.py` (`6 / 6` tests PASS).
