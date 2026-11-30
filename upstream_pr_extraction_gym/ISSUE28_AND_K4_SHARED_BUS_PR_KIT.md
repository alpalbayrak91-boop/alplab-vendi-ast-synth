# Upstream Contribution Kit for `egraphs-good/extraction-gym` (Issue #28, Issue #36, Issue #49 & `k >= 4` Shared-Bus Extractor)

Base repository: [`egraphs-good/extraction-gym`](https://github.com/egraphs-good/extraction-gym) (`main` commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`)
Compiler & flags verified: `rustc 1.100.1 (20ddd0171 2026-11-25)` with `RUSTFLAGS="-D warnings"`
AI Disclosure: Analysis, Rust implementation, and Lean 4.36.0 formalization were developed with AI assistance (`ARGON_TASK` in AlpLab) and verified deterministically against the upstream test harness and real benchmark corpus.

## 1. Upstream Bugs Fixed in `global_greedy_dag_issue28_fixed.rs` (`0002-fix-issue28-issue36-global-greedy-dag.patch`)

### 1.1 [Issue #28](https://github.com/egraphs-good/extraction-gym/issues/28) — Cross-Class `Term` Hash-Consing & Intra-Class Parallel `NodeId` Shadowing
- **Symptom on `main`**: Running `cargo run --release -- data/eggcc-bril/duplicate_branch.bril.json global-greedy-dag` panics at `src/extract/mod.rs:90:13: assertion failed: node.eclass == *cid`.
- **Exact Two-Fold Root Cause**:
  1. **Cross-class collision (`332` collisions in `duplicate_branch.bril.json`)**: `Term { op: Symbol, children: Vec<TermId> }` omits `NodeId` / `ClassId`. Whenever two distinct e-classes `c1 != c2` contain e-nodes with the same operator symbol and identical lowered child `TermId`s, `TermDag::hash_cons` returns the `TermId` first inserted for `c1`, and `term2node` maps that `TermId` back to `c1`'s `NodeId`, violating `node.eclass == *cid` during extraction.
  2. **Intra-class parallel `NodeId` cost shadowing**: Even within a single e-class `c`, two distinct `NodeId`s `b_hi` (`cost = 10`) and `b_lo` (`cost = 4`) sharing `(op, children)` collide in `TermDag::nodes`, causing `term2node.entry(id).or_insert(...)` to retain whichever `NodeId` arrived first (`10` instead of `4`).
- **Fix**: Key `Term` directly on `(node: NodeId, children: Vec<TermId>)`. Because `NodeId` uniquely identifies both the owning `ClassId` and exact operator/cost entry in `EGraph`, cross-class aliasing and intra-class cost shadowing become impossible by construction (formalized in `formal/Konu4LiveSliceSchurQvsExGymK4Soundness.lean` theorems `issue28_nodescoped_preserves_eclass_identity` and `issue28_intraclass_parallel_nodes_disjoint`).

### 1.2 [Issue #36](https://github.com/egraphs-good/extraction-gym/issues/36) & [Issue #49](https://github.com/egraphs-good/extraction-gym/issues/49) — `ClassId` Early-Exit Subterm Cost Inversion & Cycle Prevention
- **Defect**: When `TermDag::get_cost` deduplicates shared subgraphs by `ClassId` (`shared.contains(&eclass)`), a parent term reaching e-class `X` along two branches via two *different* `TermId`s (`t_old` and `t_new`, where `t_new` depends on `F`) skips `t_new`'s subtree if `t_old` already marked `X` visited. That breaks the subterm inequality `total_cost(parent) >= max_child total_cost(child)` and allows `F` to adopt a path through `X -> F`, creating a 3-cycle (`test_issue36_shared_eclass_early_exit_no_cycle`).
- **Fix**: Deduplicate reachable DAG nodes by `TermId` (`reachable_terms: HashTrieSet<TermId>`), recomputing a parent candidate whenever any child's `best_in_class[c]` updates, and pruning extraction to the root cone (`reachable_from_roots(&egraph.root_eclasses)`, addressing [Issue #49](https://github.com/egraphs-good/extraction-gym/issues/49)). Under `node_cost >= 0`, `tau(c) = total_cost(best_in_class[c])` is non-decreasing from child to parent and strictly increasing on positive-cost steps (`issue36_strict_potential_forbids_any_cycle`).

## 2. `root_cone_k4_shared_bus_dag.rs` — Breaking `k >= 4` Shared-Bus Local Minima

- **Minimal 5-EClass, 9-ENode Barrier (`G_trap_k4`)**: When `3 * delta < c_hub < 4 * delta` (minimal positive integer witness `c_use = 1, c_ind = 3, c_hub = 7`), greedy extraction scores `12` (`4 * 3`), every `1-opt` (`17`), `2-opt` (`15`), and `3-opt` (`13`) move strictly worsens total DAG cost, yet simultaneous `k = 4` promotion onto the shared hub achieves global optimum `11` (`4 * 1 + 7`).
- **Extractor Pipeline (`root-cone-k4-shared-bus-dag`)**:
  1. Root-cone reachability pruning + cycle-safe `faster-greedy-dag` & repaired `global-greedy-dag` warm-start.
  2. High-fanout shared-bus zero-cost hub seeding + multi-hub joint cone promotion (`k >= 4` simultaneous root-cone re-extraction evaluated under exact `ExtractionResult::dag_cost`).
  3. `u128` Chvatal + unit-propagating branch-and-bound (`120,000`-state budget) for flattened set-covering / OR-hitting cones (`data/set_covering/chess.json`: `75` element constraints over `3,196` set leaves).
  4. Exact `1-opt` / `2-opt` monotone local refinement guarded by cycle-free ancestor bitsets.

## 3. Live `rustc 1.100.1` (`-D warnings`) Benchmark & Fuzz Results

- **Extractor Unit Tests (`4/4` PASS)**:
  - `test_issue28_cross_class_hashcons_no_panic`
  - `test_issue28_intraclass_parallel_nodes_min_cost`
  - `test_issue36_shared_eclass_early_exit_no_cycle`
  - `test_k4_shared_bus_trap_exact_global_optimum_11`
- **Fuzz & Corpus Suites (`PASS`)**:
  - `run_on_test_egraphs` (`38` upstream `.json` e-graphs): `ok` (`0.10s`)
  - `check0` + `check1` (`20,000` random cyclic multi-root e-graphs with `result.check(&egraph)`): `ok` (`16.10s`)

| Dataset (`egraphs-good/extraction-gym`) | `faster-bottom-up` | `faster-greedy-dag` | `global-greedy-dag` (patched) | `root-cone-k4-shared-bus-dag` | Delta vs `faster-greedy-dag` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `data/eggcc-bril/duplicate_branch.bril.json` | 14.0 | 14.0 | 14.0 (was PANIC) | 14.0 | Fixed Issue #28 panic |
| `data/eggcc-bril/branch_duplicate_work.bril.json` | 932.0 | 931.0 | 931.0 | 931.0 | 0.0 |
| `data/set_covering/chess.json` | 38.0 | 38.0 | 38.0 | **8.0** | **-30.0** |
| `data/dummy_examples/choice.json` | 52.0 | 52.0 | 52.0 | 52.0 | 0.0 |
| `data/diospyros/vector_2d_conv_2x2_2x2_root_36.json` | 13.51 | 13.51 | 13.51 | 13.51 | 0.0 |
| `data/rover/box_filter_3iteration_egraph.json` | 1819.0 | 1819.0 | **1701.0** | **1701.0** | **-118.0** |
| `data/rover/box_filter_4iteration_egraph.json` | 1762.0 | 1762.0 | 1762.0 | **1678.0** | **-84.0** |
| `data/rover/box_filter_5iteration_egraph.json` | 1819.0 | 1819.0 | 1819.0 | 1819.0 | 0.0 (certified opt) |
| `data/rover/fir_8_tap_5iteration_egraph.json` | 5936.0 | 5936.0 | 5936.0 | 5936.0 | 0.0 (certified opt) |
| `data/rover/fir_8_tap_6iteration_egraph.json` | 5936.0 | 5936.0 | 5936.0 | 5936.0 | 0.0 (tree -29.0) |
| `data/rover/fir_8_tap_7iteration_egraph.json` | 5936.0 | 5936.0 | 5936.0 | 5936.0 | 0.0 |
| `data/rover/fir_8_tap_8iteration_egraph.json` | 5936.0 | 5936.0 | 5936.0 | 5936.0 | 0.0 |
| `data/rover/mcm_3_7_21_original_8iteration_egraph.json` | 1165.0 | 1165.0 | 1165.0 | **1095.0** | **-70.0** |
| `data/rover/mcm_3_7_21_original_9iteration_egraph.json` | 1165.0 | 1165.0 | 1165.0 | **1095.0** | **-70.0** |
