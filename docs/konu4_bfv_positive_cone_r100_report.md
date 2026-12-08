# KONU-4 (ultra-5): Universal Positive-Cone Semigroup Closure Law and Exact Realizable Increasing-Root Profiles r(1..100)

- **Source Paper**: Mathilde Bouvel, Guillaume Fertin, and Stephane Vialette, *Equitable Increasing Decompositions of Permutations*, arXiv:2612.05879v1 (3 December 2026), Sections 5.2 and 6 (`https://arxiv.org/abs/2612.05879`).
- **Prior Baseline**: Commit `2feb2bc58f09f22543ffcc32cfb804cb65f72ed8` resolved `r(1..59)` (`296` realizable profiles) and odd-pair Minkowski transfer `(2, p => q)`, leaving open `n = 60` and the higher-divisor structure beyond `(2, p)`.

## 1. Main Theorem (Universal Positive-Cone Semigroup Closure Law)

For every integer `n >= 1`, every permutation `pi` in `S_n`, and any proper divisors `a, b` in `E*(pi)`, every non-trivial nonnegative integer combination `c = alpha * a + beta * b` in `P(n)` (`alpha, beta` in `Nat`, not both `0`) satisfies `c` in `E*(pi)`.

- **Proof Mechanism**: Given an `a`-equitable increasing decomposition `P_a` (chain length `L_a = n / a`) and a `b`-equitable increasing decomposition `P_b` (chain length `L_b = n / b`), their intersection counts `M_{i,j} = |A_i cap B_j|` form an `a x b` contingency matrix with uniform row sums `L_a` and column sums `L_b` satisfying `a * L_a = b * L_b = (alpha * a + beta * b) * L_c` (`L_c = n / c`). By the Universal Positive-Cone Cut Bound (`uniform_cone_cut_bound`), every subset pair `(I, J)` satisfies `|I| * (alpha * L_c) <= sum_{i in I, j in J} M_{i,j} + (b - |J|) * (L_b - beta * L_c)`. Constructive submodular tight-cut induction (`exists_bipartite_cone_split`) extracts an integral submatrix `0 <= X <= M` with row sums `alpha * L_c` and complementary column sums `sum_i (M_{i,j} - X_{i,j}) = beta * L_c`, partitioning each row subchain into `alpha` chains of length `L_c` and each column remainder into `beta` chains of length `L_c` (`alpha * a + beta * b = c` pairwise disjoint increasing `L_c`-chains).
- **Pure-Init Lean 4 Verification**: `formal/Konu4BfvPositiveConeClosureSoundness.lean` compiles cleanly on both Lean 4.33.1 (`lean --trust=0 -DwarningAsError=true`, `#print axioms` = `[propext, Quot.sound]`, `0` `Classical.choice`) and `alp-bulut` Lean 4.36.0 (`exit_code = 0`, `0` Mathlib imports, `0` `sorryAx`).

## 2. Exact Sequence r(1..100) and Complete Divergences

Across `1 <= n <= 100`, all `712` pair-cone-closed subsets (`296` for `1 <= n <= 59` and `416` for `60 <= n <= 100`, `2,043` `O(n)`-verified `k`-root certificates) are constructively realized (`r(n) = s_2(n)` for every `1 <= n <= 100`):

`r(1..100) = 1, 1, 1, 2, 1, 4, 1, 3, 2, 4, 1, 8, 1, 4, 4, 4, 1, 8, 1, 8, 4, 4, 1, 13, 2, 4, 3, 8, 1, 17, 1, 5, 4, 4, 4, 18, 1, 4, 4, 13, 1, 17, 1, 8, 8, 4, 1, 19, 2, 8, 4, 8, 1, 13, 4, 13, 4, 4, 1, 44, 1, 4, 8, 6, 4, 17, 1, 8, 4, 17, 1, 33, 1, 4, 8, 8, 4, 17, 1, 19, 4, 4, 1, 43, 4, 4, 4, 13, 1, 43, 4, 8, 4, 4, 4, 26, 1, 8, 8, 18`

| n | r(n) | u(n) | Defect | Blocked Upward-Closed Filters and Cone Rules |
| :--- | :--- | :--- | :--- | :--- |
| 30 | 17 | 18 | 1 | `[2, 3, 6, 10, 15]` (`5 = 2 + 3`) |
| 42 | 17 | 18 | 1 | `[2, 3, 6, 14, 21]` (`7 = 2*2 + 3`) |
| 60 | 44 | 48 | 4 | `[2, 3, 4, 6, 10, 12, 15, 20, 30]` (`5 = 2 + 3`), `[3, 4, 6, 12, 15, 20, 30]` (`10 = 2*3 + 4`), `[4, 6, 12, 15, 20, 30]`, `[4, 6, 12, 20, 30]` (`10 = 4 + 6`) |
| 66 | 17 | 18 | 1 | `[2, 3, 6, 22, 33]` (`11 = 4*2 + 3`) |
| 70 | 17 | 18 | 1 | `[2, 5, 10, 14, 35]` (`7 = 2 + 5`) |
| 78 | 17 | 18 | 1 | `[2, 3, 6, 26, 39]` (`13 = 5*2 + 3`) |
| 84 | 43 | 48 | 5 | `[2, 3, 4, 6, 12, 14, 21, 28, 42]`, `[3, 4, 6, 12, 14, 21, 28, 42]`, `[3, 4, 6, 12, 21, 28, 42]` (`7 = 3 + 4`), `[4, 6, 12, 21, 28, 42]`, `[4, 6, 12, 28, 42]` (`14 = 2*4 + 6`) |
| 90 | 43 | 48 | 5 | `[2, 3, 6, 9, 10, 15, 18, 30, 45]` (`5 = 2 + 3`), `[2, 5, 6, 10, 15, 18, 30, 45]` (`9 = 2*2 + 5`), `[2, 6, 9, 10, 18, 30, 45]`, `[6, 9, 10, 18, 30, 45]`, `[6, 9, 18, 30, 45]` (`15 = 6 + 9`) |

## 3. Frobenius Sharpness and Higher-Generator Phenomena

- **Frobenius Sharpness (`n = 105 = 3 * 5 * 7`)**: Because `7 = g(3, 5) = 3*5 - 3 - 5` is the Frobenius number of `{3, 5}`, `7` lies outside `<3, 5>_+`; the explicit `3 x 5` contingency matrix `[[18, 16, 0, 0, 1], [2, 2, 9, 5, 17], [1, 3, 12, 16, 3]]` violates all `136` pure row/column 7-root flow templates.
- **Smallest Odd Defect (`n = 165 = 3 * 5 * 11`)**: `11 = 2 * 3 + 1 * 5` forces `(3, 5 => 11)`, making `n = 165` the smallest odd integer with `r(n) < u(n)`.
- **3-Generator Jump (`n = 462 = 2 * 3 * 7 * 11`)**: `77 = 5 * 6 + 1 * 14 + 1 * 33` lies in `<6, 14, 33>_+` even though `<6, 14>_+`, `<6, 33>_+`, and `<14, 33>_+` contain no proper divisor of `462` outside the upward filter of `{6, 14, 33}`.

## 4. Independent Reproduction Commands

```bash
python3 tools/konu4_bfv_positive_cone_r100.py
python3 tools/konu4_bfv_positive_cone_r100.py --live-oeis
python3 -m unittest discover -s tests -p "test_konu4_bfv_positive_cone_r100.py" -v
lean --trust=0 -DwarningAsError=true formal/Konu4BfvPositiveConeClosureSoundness.lean
```
