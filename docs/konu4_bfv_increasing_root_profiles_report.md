# KONU-4 Oncu AR-GE Vitrin: Realizable Increasing-Root Profiles of Permutations (Bouvel-Fertin-Vialette, arXiv:2612.05879v1, Sections 5.2 & 6)

- **Author / Session**: Mehmet Alp Albayrak (AlpLab `ultra-5`, KONU-4-ONCU-ARGE-VITRIN)
- **Primary Source**: Mathilde Bouvel, Guillaume Fertin, and Stephane Vialette, *"Equitable Increasing Decompositions of Permutations"*, `arXiv:2612.05879v1` (3 Dec 2026), Sections 5.1-5.2 & Section 6 (`https://arxiv.org/abs/2612.05879`)
- **OEIS Baseline Cross-Reference**: Upward-closed subsets of proper divisors `u(n) = A096827(n) - 2` for `n >= 2` (`https://oeis.org/A096827`)
- **Scope Separation**: All claims here concern **increasing-root profile sets** `E*(pi) subseteq P(n) = {k : 1 < k < n, k | n}` and the realizable profile count `r(n) = |{E*(pi) : pi in S_n}|` (Sections 5.2 & 6 of `arXiv:2612.05879v1`). We explicitly exclude `Av(321)` 2-equitable counting `E_2(2m)` / `w_2(2m)` studied in earlier AlpLab episodes.

## 1. Open Structural Questions Addressed

Given `pi in S_n` and `k | n`, `pi` has an *increasing `k`-root* (Definition 1.1 of `arXiv:2612.05879v1`) if `pi` partitions into `k` pairwise disjoint increasing subsequences of equal size `n / k`. Writing `P(n) = {k : 1 < k < n, k | n}` for the proper nontrivial divisors of `n` ordered by divisibility, Lemma 5.1 proves that every realizable profile

```text
E*(pi) = {k in P(n) : pi has an increasing k-root}
```

is an **upward-closed subset** (order filter) of `(P(n), |)`. In Section 5.2 and Section 6 (`arXiv:2612.05879v1`), Bouvel, Fertin, and Vialette observe:
1. At `n = 6`, `pi = 456123 = iota_3 ominus iota_3` realizes `E*(pi) = {2}`, demonstrating that `2 in E*(pi)` does not imply `3 in E*(pi)`, and ask how `E*(pi)` characterizes realizable subsets of `P(n)`.
2. In Section 6, they highlight characterizing `E*(pi)` across `P(n)` — determining whether every upward-closed subset of `(P(n), |)` is realizable (`r(n) = u(n)`) or whether hidden cross-divisor implications force strict inequality `r(n) < u(n)` — as a central open structural problem.

## 2. Three New Structural Theorems & Exact Sequence Discovery

### Theorem A — Universal Skew-Sum Uniqueness (`unique_principalSkewTwo_of_two_chains`)
For **every** odd integer `m = 2*r + 1 >= 3`, the principal skew-sum

```text
principalSkewTwo(m) = iota_m ominus iota_m = (m+1)(m+2)...(2m) 1 2 ... m in S_{2m}
```

is the **unique** permutation in `S_{2m}` satisfying `2 in E*(pi)` and `m notin E*(pi)`.
- **Mechanism**: Partition `pi` into two increasing `m`-chains `u_0 < ... < u_{2r}` and `v_0 < ... < v_{2r}` with `u_0 < v_0`. Any comparable even-indexed cross-pair `(u_{2a}, v_{2b})` leaves even-length prefix/suffix segments `2a`, `2r - 2a`, `2b`, `2r - 2b` that decompose immediately into `2r` disjoint 2-chains, yielding an `m`-root. Absence of all even-indexed cross-pairs forces `u_{2r} < v_0` in index and `pi(v_{2r}) < pi(u_0)` in value, squeezing `u` and `v` onto `{0..m-1}` and `{m..2m-1}` (`strictMono_split_two_halves`).
- **Single-Edge Bridge Corollary**: Swapping a single boundary value (`bridge_m = [m, m+2, ..., 2m, 1, ..., m-1, m+1]`) creates one cross-pair while preserving `2 in E*`, realizing `{2, m}` for all odd `m >= 3`.

### Theorem B — Grand Universal Odd-Pair Chain-Transfer Law (`odd_pair_minkowski_selection` & `not_realizable_upwardFilter2pq`)
For **all** odd integers `3 <= p < q` and **all** `u >= 1`, every permutation `pi in S_{2*p*q*u}` satisfying `2 in E*(pi)` and `p in E*(pi)` **necessarily** satisfies `q in E*(pi)`.
- **Proof via Pointwise Dual Linear Inequalities**: Let `A_1, A_2` be a `2`-root (chains of size `p*q*u`) and `B_1, ..., B_p` be a `p`-root (chains of size `2*q*u`). Setting `a_i = |B_i cap A_1| in [0, 2*q*u]` gives `sum_{i=1}^p a_i = p*q*u`. A `q`-root (chains of size `2*p*u`) is formed by taking `p` mixed chains of size `2*p*u` inside `B_1, ..., B_p` (`x_i` elements from `B_i cap A_1` and `2*p*u - x_i` from `B_i cap A_2`) and partitioning the remaining elements inside `A_1` and `A_2` into `2*d = q - p` pure chains of size `2*p*u`. Feasibility requires `x_i in [max(0, a_i - 2*(q-p)*u), min(2*p*u, a_i)]` summing to `X = p^2 * u` (leaving `p*q*u - p^2*u = d*(2*p*u)` in both `A_1` and `A_2`). Summing the two pointwise inequalities
  - `q * max(0, a_i - 2*(q-p)*u) <= p * a_i`
  - `p * a_i <= q * min(2*p*u, a_i)`
  over `i = 1..p` and using `p * (p*q*u) = q * (p^2 * u)` proves unconditionally that `X = p^2 * u` lies in the Minkowski interval `[sum lo_i, sum hi_i]`.
- **Infinite Non-Surjectivity Corollary**: Whenever `3 <= p < q` are odd with `p` not dividing `q` (`q mod p != 0`), the upward-closed filter `up_{P(2pq)}{2, p} = {k in P(2pq) : 2 | k or p | k}` contains `2` and `p` while omitting `q`, hence is **unrealizable** (`r(2pq) < u(2pq)` for `n = 30, 42, 66, 70, 78, 90, 102, 110, ...`, including composite odd `q = 9` at `n = 90 = 2*5*9` via `(2, 5 => 9)`). Conversely, when `p | q` (e.g. `(p, q) = (3, 9)` at `n = 54`), `q` already belongs to `up{2, p}`, matching `r(54) = 13 = u(54)`.

### Theorem C — Exact Realizable Profile Sequence `r(n)` for `n = 1..59` and `n = 61..72`
Using a pure-stdlib Dual-Engine Verifier combining Skew-Sum Poset Lifting, Edmonds' General-Graph Blossom Matching (`k = n / 2`), a Monotone-Twin Quotient Poset Compression, and an independent `O(n)` partition certificate checker (`konu4_bfv_increasing_root_profiles.py`), we certify:
- **Exact `r(1..59)` (`296` realizable profiles, `615` explicit `k`-root certificates, `RESULT_SHA256 = 07f8935511e0f0e50f65e6f4d0c9a4f3a237c8b7f19d788496369c646844052d`)**:
  ```text
  1, 1, 1, 2, 1, 4, 1, 3, 2, 4, 1, 8, 1, 4, 4, 4, 1, 8, 1, 8,
  4, 4, 1, 13, 2, 4, 3, 8, 1, 17, 1, 5, 4, 4, 4, 18, 1, 4, 4, 13,
  1, 17, 1, 8, 8, 4, 1, 19, 2, 8, 4, 8, 1, 13, 4, 13, 4, 4, 1
  ```
- **Sharp Threshold `n = 30`**: `r(n) = u(n)` holds for **every** `1 <= n <= 29`; the first divergence occurs at `n = 30` (`r(30) = 17 < 18 = u(30)`, omitting `{2, 3, 6, 10, 15}`), followed in `1..59` solely by `n = 42` (`r(42) = 17 < 18 = u(42)`, omitting `{2, 3, 6, 14, 21}`).
- **Extension `n = 61..72`**: `r(61..72) = [1, 4, 8, 6, 4, 17, 1, 8, 4, 17, 1, 33]` versus `u(61..72) = [1, 4, 8, 6, 4, 18, 1, 8, 4, 18, 1, 33]`, certifying `r(66) = 17 < 18` via `(2, 3 => 11)`, `r(70) = 17 < 18` via `(2, 5 => 7)`, and full surjectivity `r(72) = 33 = u(72)`.

| Range / Milestone | `r(n)` vs `u(n)` | Blocked Filter(s) | Governing Obstruction |
| :--- | :--- | :--- | :--- |
| `1 <= n <= 29` | `r(n) = u(n)` (`100%`) | None | Full upward-filter surjectivity |
| `n = 30` | `r(30) = 17 < 18` | `{2, 3, 6, 10, 15}` | Odd-pair transfer `(2, 3 => 5)` |
| `n = 31..41` | `r(n) = u(n)` (`100%`) | None | Full upward-filter surjectivity |
| `n = 42` | `r(42) = 17 < 18` | `{2, 3, 6, 14, 21}` | Odd-pair transfer `(2, 3 => 7)` |
| `n = 43..59` | `r(n) = u(n)` (`100%`, incl. `n=54`) | None | `3 | 9` keeps `9 in up{2, 3}` |
| `n = 66` | `r(66) = 17 < 18` | `{2, 3, 6, 22, 33}` | Odd-pair transfer `(2, 3 => 11)` |
| `n = 70` | `r(70) = 17 < 18` | `{2, 5, 10, 14, 35}` | Odd-pair transfer `(2, 5 => 7)` |

## 3. Novelty & OEIS Shifted-Clone Audit

1. **Local OEIS (`OEIS 2026-01`, `392,167` sequences)**: Subsequence query on `r(1..30)` returned **`0` matches**.
2. **Live OEIS (`https://oeis.org/search?fmt=json`, 6 Dec 2026)**:
   - Exact prefix `r(1..36)` and `r(24..48)` (spanning `r(30) = 17` and `r(42) = 17`): **`0` matches**.
   - Shifted clones `r(n) + 2` (testing collision with `A096827(n) = u(n) + 2`), `r(n) + 1`, and `r(n) - 1`: **`0` matches** (whereas `u(2..36) + 2` hits `A096827` with `count = 1`, diverging at `n = 30`: `19` vs `20`).
3. **arXiv / OpenAlex / AlpLab Shared Memory**: `arXiv:2612.05879v1` was posted 3 Dec 2026 (`0` external citations); prior AlpLab episodes exclusively analyzed `Av(321)` 2-equitable enumeration `E_2(2m)`.

## 4. Independent Reproduction Commands

```bash
python3 tools/konu4_bfv_increasing_root_profiles.py
python3 -m unittest tests/test_konu4_bfv_increasing_root_profiles.py -v
lake env lean formal/Konu4BfvIncreasingRootProfilesSoundness.lean
```
