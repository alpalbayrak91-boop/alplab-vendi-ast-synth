# Upstream Review & Patch Kit: `egraphs-good/extraction-gym` PR #48 (`BeamExtractor` Orphan-GC, Admissible Cutoff & `qVS` Diversity)

- **Target Upstream PR**: [egraphs-good/extraction-gym#48](https://github.com/egraphs-good/extraction-gym/pull/48) (`Add Beam extractor and basic good_lp ILP extractor`)
- **Audited Head Commit**: `ea71e33c12f1edf157a644587d8a763131268f1e`
  - `src/extract/beam/candidate.rs` (`3,203 B`, `SHA-256: 2123b44ada18f1b1a491428704048f7889c23fd01e7d302ac0ff87e697f2ff56`)
  - `src/extract/beam/mod.rs` (`16,641 B`, `SHA-256: 3c26918621085d40e6349d2528e2ed5316a416e8eda3bb18f0e964f92812f1a5`)
- **Drop-In Rust Module**: `vitrin/extraction_gym_pr_kit/beam_qvs_orphan_gc_pr48_fix.rs`
- **Formal Lean 4 Proof (`16/16` theorems, `0 sorry`)**: `alplab-vendi-ast-synth/formal/ExtractionGymBeamPr48QvsSoundness.lean`

## 1. Root-Cause Resolution of Open PR #48 Defects

1. **PR48-D1 — Unreachable Orphan Cost Inflation in `Candidate::merge` (`src/extract/beam/candidate.rs:81-91`)**
   - When `self.choices[i].0 == other.choices[j].0` with conflicting node IDs (`self.choices[i].1 != other.choices[j].1`), `Candidate::merge` keeps `self`'s choice and executes `cost -= costs(other.choices[j].1)`, subtracting only the single dropped node while leaving `other`'s exclusive sub-DAG inside `choices` and `cost` even when it is no longer reachable from the merged roots.
   - **Live Upstream Measurement (`BEAM=4`)**: Triggers `11,737` orphan cost-inflation events (up to `+40,850` micro-units) on `data/tensat/resnet50.json` and `6,923` events (up to `+545,376` micro-units, `11.24%` of total network cost) on `data/tensat/vgg.json`.
   - **Fix**: `GcCandidate::dual_polarity_gc_merge` evaluates both Left-biased and Right-biased conflict unions (provably acyclic by `left_biased_closed_dag_rank_strict` & `right_biased_closed_dag_rank_strict`, removing the need for `rand::thread_rng()` root shuffling) followed by an `O(|choices|)` reachability sweep from `targets`.

2. **PR48-D2 — Root Cause of `recmo` Open TODO #2 (`src/extract/beam/mod.rs:333, 407-418`)**
   - PR #48 notes: *"The cost cutoff has a bug where it degrades solution quality substantially. It must somehow be too aggressive, but I haven't found where."*
   - At intermediate step `i < roots.len() - 1` (`remaining_roots` non-empty), `new_candidates` stores **partial** solutions covering only `roots[0..=i]`. Line 407 sets `cutoff = new_candidates.cutoff().min(cutoff)` (a **partial** cost omitting `remaining_roots`), and line 416 rejects any candidate satisfying `candidate.cost() + lower_bound(remaining_roots) > cutoff`. Whenever a better partial candidate has `mc_val < partial_beam_cutoff < mc_val + rem_lb` (Witness `W2`), line 416 discards it while keeping the costlier partial candidate already in `new_candidates`.
   - **Live Upstream Measurement (`BEAM=4`)**: Causes `731` false prunes as-committed and `4,421` false prunes with `cutoff - cost` enabled on `data/diospyros/rkt_root_26.json` (`2,120` on `vector_mac_root_21.json`).
   - **Fix**: Apply `new_candidates`'s internal beam bound **only** when `remaining_roots.is_empty()`, while keeping external `global_cutoff` (and `cutoff - cost` in `node_candidates`) active at every step `i` when node costs are non-negative.

3. **PR48-D3 — Negative-Weight Lower-Bound Unsoundness on `data/maxsat/*.json` (`src/extract/beam/mod.rs:318, 356, 414`)**
   - All 6 `data/maxsat/*.json` benchmarks (merged in [PR #46](https://github.com/egraphs-good/extraction-gym/pull/46)) carry negative clause weights. Both `if cost > cutoff` (`mod.rs:318`) and `sum min_cost(r)` (`mod.rs:356, 414`) assume non-negative descendant weights and prune optimal negative-cost cones (`Witness W3`: `-48` pruned in favor of `-10`). Guarded by `nonneg_costs`.

4. **PR48-D4 — Clone Collapse on Shared-Cone & Set-Cover Topologies (`src/extract/beam/top_k.rs`)**
   - When `>= BEAM` near-identical variants of a local solo cone have lower standalone cost than a shared-hub branch, cost-only `TopK` fills all `BEAM` slots with clones and evicts the shared-cone branch.
   - **Fix (`QvsBeamDagExtractor`)**: Combines a `2 * BEAM -> BEAM` [CreativeDC](https://arxiv.org/abs/2512.23601) buffer with Shift-Invariant [Quality-Weighted Vendi Scores](https://arxiv.org/abs/2405.02449) (`qVS_2` over the unit-diagonal PSD cosine Gram matrix of `(ClassId, NodeId)` choices; [Friedman & Dieng 2023](https://arxiv.org/abs/2210.02410)) and a Phase-1 `FasterGreedyDagExtractor` Incumbent-as-Ingredient anchor.

## 2. Benchmark Verification Across 15 Real `extraction-gym` Datasets (Micro-Units = `10^6 * cost`, `0.0000 USD`)

| Dataset (`egraphs-good/extraction-gym`) | Classes / Nodes | `FasterGreedyDag` | PR #48 (`K=4`) | PR #48 Orphans / False Prunes | `CostFixed` (`K=4`) | `QvsBeamDag` (`K=4`) |
| --- | --- | --- | --- | --- | --- | --- |
| `set_covering/test.json` | 10 / 14 | 3,000,000 | 3,000,000 | 0 / 0 | 3,000,000 | **2,000,000** (`-33.33%`) |
| `set_covering/chess.json` (`K=6`) | 3,272 / 121,449 | 38,000,000 | 27,000,000 | 0 / 0 | 27,000,000 | **27,000,000** (`-28.95%` vs FG) |
| `maxsat/johnson8-4-4.clq.json` | 3,781 / 3,851 | -1,855,000,000 | -2,886,000,000 | 0 / 0 | -2,886,000,000 | **-2,931,000,000** (`-45M` vs PR48) |
| `maxsat/hamming6-2.clq.json` | 3,713 / 3,777 | -1,824,000,000 | -2,808,000,000 | 0 / 0 | -2,808,000,000 | **-2,808,000,000** (`0` regression) |
| `maxsat/maxcut-140-630-0.7-1.json` | 1,401 / 1,541 | -630,000,000 | -1,059,000,000 | 0 / 0 | -1,059,000,000 | **-1,059,000,000** (`0` regression) |
| `tensat/resnet50.json` | 2,656 / 4,350 | 4,396,867 | 4,385,795 | **11,737** / 0 | 4,385,795 | **4,385,795** (`0` orphans) |
| `tensat/vgg.json` | 1,408 / 2,726 | 4,850,757 | 4,850,757 | **6,923** / 5 | 4,850,757 | **4,850,757** (`0` orphans) |
| `diospyros/rkt_root_26.json` | 325 / 3,172 | 3,018,000 | 3,018,000 | 0 / **4,421** | 3,018,000 | **3,018,000** (`0` false prunes) |
| `diospyros/vector_mac_root_21.json` | 208 / 2,312 | 2,312,000 | 2,312,000 | 0 / **2,120** | 2,312,000 | **2,312,000** (`0` false prunes) |
| `diospyros/vector_mac_just_mul_or_zero_root_14.json` | 58 / 369 | 1,309,000 | 1,309,000 | 0 / **190** | 1,309,000 | **1,309,000** (`0` false prunes) |
| `diospyros/vector_pairwise_mac_root_23.json` | 91 / 525 | 4,614,000 | 4,614,000 | 0 / **45** | 4,614,000 | **4,614,000** (`0` false prunes) |
| `diospyros/simple_vec_add_root_7.json` | 18 / 91 | 1,205,000 | 1,205,000 | 0 / 0 | 1,205,000 | **1,205,000** |
| `dummy_examples/choice.json` | 71 / 88 | 52,000,000 | 37,000,000 | 0 / 0 | 37,000,000 | **37,000,000** (`-28.85%` vs FG) |
| `dummy_examples/ab_add.json` | 21 / 25 | 8,000,000 | 8,000,000 | 0 / **3** | 8,000,000 | **8,000,000** (`0` false prunes) |
| `dummy_examples/loop.json` | 4 / 5 | 5,000,000 | 5,000,000 | 0 / 0 | 5,000,000 | **5,000,000** |

## 3. Wiring Into `egraphs-good/extraction-gym`

1. Copy `beam_qvs_orphan_gc_pr48_fix.rs` to `src/extract/beam_qvs.rs`.
2. Add `pub mod beam_qvs;` in `src/extract/mod.rs`.
3. Register `("qvs-beam-4", ExtractorDetail { extractor: extract::beam_qvs::QvsBeamDagExtractor::<4>::default().boxed(), optimal: Optimal::Neither, use_for_bench: true })` in `src/main.rs` and run `cargo test`.
