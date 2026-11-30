# Ready-to-Post Review Comment & Drop-In Patch for `egraphs-good/extraction-gym#48`

> **Target PR**: https://github.com/egraphs-good/extraction-gym/pull/48 (`ea71e33c12f1edf157a644587d8a763131268f1e`)
> **Author**: `@recmo`
> **Companion Drop-In Patch**: `vitrin/extraction_gym_pr_kit/pr48_upstream_direct_fix_d1_d7.patch` (`git apply --check` clean on `ea71e33c`)
> **Note**: Do NOT auto-post; prepared for Alp to review and post manually on GitHub.

Thanks for putting together `FastEgraph` + `BeamExtractor`, `@recmo`! The SoA/CSR layout in `FastEgraph<U>` is genuinely fast: we benchmarked `ea71e33c` alongside our repaired CSR `coupled-postpass` + `qvs-beam-4` extractors across 16 datasets (11 benchmark families, including `data/set_covering/chess.json` with **121,449 nodes, 3,272 classes, 1 root**) on `rustc 1.100.1 --release` (12-vCPU x86_64 Xeon @ 2.30GHz):

| Dataset | Nodes | `faster-greedy-dag` | `pr48-beam-4` (`ea71e33c`) | `coupled-postpass` (v3.0 CSR) | `qvs-beam-4` (v6.8.0 CSR) |
|---|---:|---:|---:|---:|---:|
| `set_covering/chess.json` | 121,449 | 38 (464.5 ms) | 36 (521.0 ms) | **7** (1,861.5 ms) | **7** (1,672.4 ms) |
| `tensat/resnet50.json` | 4,350 | 4.396867 (52.8 ms) | **4.385795** (113.9 ms) | **4.385795** (88.7 ms) | **4.385795** (701.4 ms) |
| `diospyros/rkt_root_26.json` | 3,172 | 3.018 (24.6 ms) | 3.018 (58.0 ms) | 3.018 (22.4 ms) | 3.018 (**24.0 ms**) |
| `maxsat/maxcut-140-630-0.7-1.json` | 1,541 | -630 (5.4 ms) | -1062 (14.4 ms) | **-1074** (259.4 ms) | **-1074** (277.9 ms) |
| `maxsat/hamming6-2.clq.json` | 3,777 | -1824 (22.1 ms) | **-2816** (38.1 ms) | **-2816** (1,027.4 ms) | **-2816** (1,510.3 ms) |
| `impress/mul512.json` | 10,275 | 136,680 (148.1 ms) | 136,680 (109.5 ms) | 136,680 (164.7 ms) | 136,680 (287.2 ms) |
| `herbie/1501.json` | 34,163 | 1,477 (247.4 ms) | 1,477 (1,045.0 ms) | 1,477 (375.0 ms) | 1,477 (1,105.0 ms) |

While auditing `src/extract/beam/*`, we tracked down the exact root cause of your open **TODO #2** plus five additional soundness/build issues worth fixing before un-drafting:

### 1. Root Cause of Open TODO #2 (Partial-vs-Complete Cutoff Mismatch) — `src/extract/beam/mod.rs:333, 407-418` (`PR48-D2`)
When `remaining_roots` is non-empty, `new_candidates` holds **partial** solutions covering only `roots[0..=i]`, whereas `candidate.cost() + lower_bound` includes `lower_bound` over `remaining_roots`. Comparing a full-root lower bound against a partial-root beam cutoff falsely prunes globally optimal shared candidates. Tightening from `new_candidates.cutoff()` **only when `remaining_roots.is_empty()`** makes restoring `cutoff - cost` on line 333 completely sound (when costs are non-negative).

### 2. Unreachable Orphan Subgraph Cost Inflation in `Candidate::merge` — `src/extract/beam/candidate.rs:81-91` (`PR48-D1`)
When `self.choices[i].1 != other.choices[j].1` on a shared class, subtracting only `costs(other.choices[j].1)` leaves the entire cone exclusively reachable from `other.choices[j].1` inside `choices` and `cost`. Running a linear reachability sweep from `roots[0..=i]` on conflict merges (evaluating left-biased and right-biased resolutions) eliminates orphan inflation and root-order sensitivity without RNG.

### 3. Negative Node Costs in `data/maxsat/*.json` — `src/extract/beam/mod.rs:321, 355-363, 412-417` (`PR48-D3`)
`data/maxsat/*.json` contains negative node costs (`-50.0`, etc.), where `sum(min_cost)` is not a valid lower bound because a negative-cost descendant outside `remaining_roots` can lower total DAG cost. Guarding cutoff and `lower_bound` pruning behind a precomputed `egraph.all_costs_nonnegative()` flag keeps `maxsat` exact.

### 4. Non-Transitive `Ord` 3-Cycle & `Eq != Ordering::Equal` in `Candidate::cmp` — `src/extract/beam/candidate.rs:5, 19-28` (`PR48-D7`)
`Candidate::cmp` uses `(self.cost - other.cost).abs() < EPSILON_ALLOWANCE` (`1e-5`), which violates `std::cmp::Ord` transitivity (`TopK::consider` calls `slice::binary_search`):
- Let `A = (1.000000, [(2, 2)])`, `B = (1.000006, [(1, 1)])`, `C = (1.000012, [(0, 0)])`.
- `|C - B| = 6e-6 < 1e-5` so `C < B`; `|B - A| = 6e-6 < 1e-5` so `B < A`; yet `|C - A| = 1.2e-5 >= 1e-5` so `A < C` (`C < B < A < C` strict 3-cycle!).
- Moreover, `#[derive(PartialEq, Eq)]` compares raw `Cost` bits, so two candidates with equal `choices` and `1e-15` float drift satisfy `a.cmp(&b) == Ordering::Equal` while `a == b` is `false`.
Summing `cost` canonically in sorted `ClassId` order makes identical `choices` bit-identical in `Cost`, so `self.cost.cmp(&other.cost).then_with(|| self.choices.cmp(&other.choices))` is strictly transitive and `Eq`-consistent.

### 5. Empty E-Class `binary_search` Collision in `FastEgraph::node_class` — `src/extract/beam/egraph.rs:101-108` (`PR48-D6`)
If an e-graph contains an empty e-class (`nodes_start = [0, 1, 1, 2]`, where class `1` is empty and class `2` owns `NodeId(1)`), `nodes_start.binary_search(&NodeId(1))` probes midpoint `1` and returns `Ok(1)` (the empty class `1`) instead of `2`. Storing `node_eclass: Vec<ClassId<U>>` makes `node_class()` `O(1)` and collision-free (and fixing `parents_start` capacity from `num_nodes + 1` to `num_classes + 1`).

### 6. Build / CI Blocker Without System CBC/SCIP — `Cargo.toml` & `src/extract/mod.rs` (`PR48-D5`)
`good_lp = "1.14.0"` enables `good_lp`'s default `coin_cbc` feature (`-lCbcSolver`) even under `--no-default-features`, and `src/extract/mod.rs` compiles `faster_ilp_cbc` / `ilp` unconditionally. Setting `good_lp = { version = "1.14.0", default-features = false, optional = true }`, `default = []`, and `#[cfg(...)]` on `faster_ilp_cbc` / `ilp` restores clean CI builds without system solver libraries.
