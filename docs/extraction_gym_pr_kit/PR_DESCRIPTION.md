# Upstream PR Kit: `faster-greedy-dag-postpass` for `egraphs-good/extraction-gym`

## Summary

Adds a zero-reallocation, acyclic-verified post-pass extractor (`FasterGreedyDagCoupledPostPassExtractor`) on top of `FasterGreedyDagExtractor` ([`src/extract/faster_greedy_dag.rs`](https://github.com/egraphs-good/extraction-gym/blob/main/src/extract/faster_greedy_dag.rs), upstream SHA `7769ef90e87029138b06e5dc393e647ee56023bb`, repo HEAD `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`).

### Problem
1. **Stale `CostSet` phantom sharing**: `FasterGreedyDagExtractor` propagates `CostSet` updates only to direct parents, which can leave ancestors with stale union cost sets.
2. **Submodular shared-cone 1-opt traps**: When two or more e-classes can share an intermediate cone `s` of cost `c(s)` that is more expensive than a single e-class's solo option (`c(s) > c_solo`) yet cheaper than paying `k` solo options (`c(s) < k * c_solo`), both `FasterGreedyDag` and single-eclass 1-opt local search are strictly trapped.
   - Real benchmark `data/tensat/resnet50.json`: e-classes `10` and `7` share cone `203`. Upstream `FasterGreedyDag` yields `4,425,745` micro-cost; flipping `10` alone increases cost to `4,440,857` (`+15,112`); flipping `7` alone increases cost to `4,436,825` (`+11,080`); flipping `{10, 7}` simultaneously drops cost to the certified optimum `4,415,993` (`-9,752`, submodular barrier `35,944`, runtime `16,431 us` on `rustc 1.87.0 --release`).
   - Real benchmark `data/dummy_examples/choice.json` (`dummy_choice.json`): 17-way shared hub `{52, 53}` drops DAG cost from `52,000,000` to `37,000,000` (`-15,000,000`, runtime `1,485 us`) in one coupled full-group flip.

## Exact Wiring Patch (`src/extract/mod.rs` & `src/main.rs`)

### `src/extract/mod.rs` (baseline SHA `b263201059b5b750033c8f48228c3abdbd68983b`)
```diff
 pub mod bottom_up;
 pub mod faster_bottom_up;
 pub mod faster_greedy_dag;
+pub mod faster_greedy_dag_coupled_postpass;
```

### `src/main.rs` (baseline SHA `64843576594cf3492ca5bd12c5570ce9421a30d5`)
```diff
         (
             "faster-greedy-dag",
             ExtractorDetail {
                 extractor: extract::faster_greedy_dag::FasterGreedyDagExtractor.boxed(),
                 optimal: Optimal::Neither,
                 use_for_bench: true,
             },
         ),
+        (
+            "faster-greedy-dag-postpass",
+            ExtractorDetail {
+                extractor: extract::faster_greedy_dag_coupled_postpass::FasterGreedyDagCoupledPostPassExtractor.boxed(),
+                optimal: Optimal::Neither,
+                use_for_bench: true,
+            },
+        ),
```

## Live Verification Status (`SAAT-fsporkulubu9-202611282250` / `IS-AFSPORK-BF0914`)
- **Rust `cargo test --release` (`rustc 1.87.0 (17067e9ac 2025-05-09)` pinned by `rust-toolchain.toml`, `RUSTFLAGS="-D warnings"`)**: **16/16 tests PASSED** with `0` warnings across **80,500 random cyclic multi-root e-graphs** (`test::check0..check7` + `passes_500_random_cyclic_egraphs_and_tree_bound`), `test::run_on_test_egraphs` (`test_data/*.json`), and unit tests.
- **Canonical Real-13 Rust vs Python Exact Micro-Cost Parity**: **13/13 benchmarks (`0` micro-unit discrepancy)** across `bottom-up`, `faster-greedy-dag`, `faster-greedy-dag-postpass`, and `qvs-beam-4` (with pre-[PR #53](https://github.com/egraphs-good/extraction-gym/pull/53) dangling-root `lean_act3.json` / `lean_explosion2.json` audited and canonicalized to [`Activations_1.json`](https://github.com/marcusrossel/extraction-gym/blob/d1e56955a0bb60e2eeec067e459a53cd2dd41f15/data/lean-egg/Activations_1.json) & [`Explosion_1.json`](https://github.com/marcusrossel/extraction-gym/blob/d1e56955a0bb60e2eeec067e459a53cd2dd41f15/data/lean-egg/Explosion_1.json)).
- **Formal Lean 4.36.0 soundness**: `formal/ExtractionGymSharedHubQuotientQvsSoundness.lean` (`10/10` theorems `#print axioms`, `0 sorry`, `0 sorryAx`, `0.0000 USD` runtime cost).

## References
- `egraphs-good/extraction-gym`: https://github.com/egraphs-good/extraction-gym/blob/main/src/extract/faster_greedy_dag.rs
- Upstream PR #48 (`BeamExtractor`): https://github.com/egraphs-good/extraction-gym/pull/48
- Upstream PR #53 (`Fix lean-egg data`): https://github.com/egraphs-good/extraction-gym/pull/53
- Sun, Zhang & Ni (2024), *E-Graphs as Circuits, and Optimal Extraction via Treewidth*: https://arxiv.org/abs/2408.17042
- Flatt et al. (2026, OOPSLA 2026), *Efficient Extraction for Effectful E-Graphs*: https://arxiv.org/abs/2609.31887v2
- Friedman & Dieng (2023), *The Vendi Score*: https://arxiv.org/abs/2210.02410
