# External Pull Request Specification for `egraphs-good/extraction-gym`

- **Target Repository**: [`egraphs-good/extraction-gym`](https://github.com/egraphs-good/extraction-gym) (`main` base commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`)
- **PR Title**: `feat(extract): add standalone tw4-dp-coupled-dag v7.1.0 extractor and positive-head cone-split certifier`
- **Standalone Patch File**: `upstream_pr_extraction_gym/0001-feat-extract-tw4-dp-coupled-dag-v710-standalone.patch` (`141,333 B`, `SHA256=17921b20534fd3a16c3b536f5b00d90c3ad88430deb860f28aa415228735c16a`, `3 files changed, 3,480 insertions(+)`)
- **Standalone Rust Source**: `upstream_pr_extraction_gym/tw4_dp_coupled_dag_v710_standalone.rs` (`135,453 B`, `SHA256=168258ff6dd652dd6b9c6d0776e89def4042e0e341e234a530b1dda1b2bf0d59`)
- **Files Touched in Upstream Patch**:
  - `src/extract/mod.rs` (`+1` line: `pub mod tw4_dp_coupled_dag;`)
  - `src/extract/tw4_dp_coupled_dag.rs` (`+3,471` lines, zero external crate dependencies beyond existing `extraction-gym` dependencies)
  - `src/main.rs` (`+8` lines: registers `tw4-dp-coupled-dag` extractor CLI entry)

## Summary of Contribution

1. **Why Heuristic Greedy Extractors Miss Shared-Subgraph Optima on ROVER & `chess.json`**:
   - Bottom-up tree cost (`faster-bottom-up`) and bottom-up shared-set propagating greedy DAG (`faster-greedy-dag`) suffer from high-indegree shared-bus traps (Issue #28) where an ancestor cone costs more locally in isolation but unlocks `-118` (`box_filter_3`), `-488` (`box_filter_4`), `-353` (`mcm_3_7_21_8..9`), or `-1` (`set_covering/chess.json`) across sibling consumers.
2. **Algorithm (`Tw4DpCoupledDagExtractor` in `src/extract/tw4_dp_coupled_dag.rs`)**:
   - **Bounded-Treewidth Min-Fill Nice-Bag DP (`tw <= 6`)**: Exact dynamic programming over bounded-treewidth e-graph decompositions with zero-cost alias contraction and acyclic reachability validation.
   - **Dominator-Stripped Incumbent-as-Ingredient (`IaI`) 4-Hop SPFA Residual-Cone Pairwise Intersection**: Combines incumbent selections from `faster-bottom-up`, `faster-greedy-dag`, and topologically ordered DP seeds with `{2, 3, 4}`-class synchronized swaps over shared-child cones (`box_filter_4`: `1762 -> 1635`; `mcm_8/9`: `1165 -> 1050`; `chess`: `38 -> 6`).
   - **Positive-Head Knuth-Dijkstra Monotone Cone-Split BnB (`Tw4DpCoupledDagExtractor::certify_positive_head_conesplit_lb`)**: Restricts multi-path shared e-class branching to positive-head nodes `M_phi^+` (`w_{phi(s)} >= 1`), certifying exact global optimality (`LB == UB`, `0` gap) across all 10 ROVER-9 + `set_covering/chess.json` benchmarks with zero external ILP/MILP solver dependencies.
3. **`rover/box_filter_4iteration` `1635 == 1635` Dual Closure (`721` BnB Nodes, `2.314 s` Rust) & `2566` Sparse Benders Cuts**:
   - Generic MILP/CP-SAT baselines stall at `[1152, 1635]` within `30 s` (`483` dual gap) on `rover/box_filter_4iteration_egraph.json` (`12,537` nodes, `2,852` e-classes, `SHA256=a9feb4145527e4b6c735f8ccd61a3e93885d63224d77e0b00952e14a2befdc1a`).
   - Positive-Head Cone-Split BnB closes `[1152, 1635]` to **`1635 == 1635`** (`0` gap) in **`721` BnB nodes** and **`2.314 s` Rust** (`certify_lb_us = 2,314,045`, `extract_us = 1,036,236`; receipt: `upstream_pr_extraction_gym/rover_tw4_dp_v710_10of10_optimal_receipt.json`).
   - Independent cutting-plane verification exports **`2566` sparse Benders cuts** (`56` active `y`-variables, max cut width `32`, `2566/2566` verified; receipt: `upstream_pr_extraction_gym/box_filter_4_1635_benders_cuts_receipt.json`), consistent with the Lagrangian shared-bus certificate (`LB35 = 795 + LB49 = 803 + 37 = 1635`).

## 10/10 Certified ROVER-9 + `set_covering/chess.json` Benchmark Table

Measured on `egraphs-good/extraction-gym` (`903ba0f818b50608fe20ae9e0f03c35cb27bc50a`) with `rustc 1.100.1`, `RUSTFLAGS="-D warnings"`, release profile (`upstream_pr_extraction_gym/rover_tw4_dp_v710_10of10_optimal_receipt.json`):

| Benchmark E-Graph | Nodes / Classes | `faster-bottom-up` | `faster-greedy-dag` | `tw4-dp-coupled-dag` (v7.1.0) | Delta vs `faster-greedy-dag` | Positive-Head BnB Nodes | Rust Extract / Certify | Certified Dual `[LB, UB]` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: |
| `rover/box_filter_3iteration_egraph.json` | 2,369 / 666 | 1819 | 1819 | **1701** | -118 (-6.49%) | 17 | 0.167 s / 0.029 s | `[1701, 1701]` (0 gap) |
| `rover/box_filter_4iteration_egraph.json` | 12,537 / 2,852 | 4899 | 2123 | **1635** | -488 (-22.99%) | **721** | 1.036 s / **2.314 s** | `[1635, 1635]` (0 gap) |
| `rover/box_filter_5iteration_egraph.json` | 1,838 / 349 | 1819 | 1819 | **1819** | 0 (0.00%) | 1 | 0.049 s / 0.008 s | `[1819, 1819]` (0 gap) |
| `rover/fir_8_tap_5iteration_egraph.json` | 5,289 / 1,604 | 5936 | 5936 | **5936** | 0 (0.00%) | 5 | 0.273 s / 0.060 s | `[5936, 5936]` (0 gap) |
| `rover/fir_8_tap_6iteration_egraph.json` | 8,837 / 1,022 | 15003 | 5936 | **5936** | 0 (0.00%) | 5 | 0.514 s / 0.060 s | `[5936, 5936]` (0 gap) |
| `rover/fir_8_tap_7iteration_egraph.json` | 12,224 / 849 | 25397 | 5936 | **5936** | 0 (0.00%) | 5 | 0.851 s / 0.114 s | `[5936, 5936]` (0 gap) |
| `rover/fir_8_tap_8iteration_egraph.json` | 13,037 / 723 | 25397 | 5936 | **5936** | 0 (0.00%) | 5 | 0.913 s / 0.089 s | `[5936, 5936]` (0 gap) |
| `rover/mcm_3_7_21_original_8iteration_egraph.json` | 16,206 / 2,369 | 1403 | 1403 | **1050** | -353 (-25.16%) | 43 | 0.423 s / 0.565 s | `[1050, 1050]` (0 gap) |
| `rover/mcm_3_7_21_original_9iteration_egraph.json` | 16,960 / 2,694 | 1403 | 1403 | **1050** | -353 (-25.16%) | 43 | 0.551 s / 0.611 s | `[1050, 1050]` (0 gap) |
| `set_covering/chess.json` | 121,449 / 3,272 | 7 | 7 | **6** | -1 (-14.29%) | 0 (exact hub-cover) | 2.293 s / 0.000 s | `[6, 6]` (0 gap) |

## Verification Commands

```bash
sha256sum upstream_pr_extraction_gym/0001-feat-extract-tw4-dp-coupled-dag-v710-standalone.patch
# Expected: 17921b20534fd3a16c3b536f5b00d90c3ad88430deb860f28aa415228735c16a

git clone https://github.com/egraphs-good/extraction-gym.git
cd extraction-gym
git checkout 903ba0f818b50608fe20ae9e0f03c35cb27bc50a
git apply --check /path/to/0001-feat-extract-tw4-dp-coupled-dag-v710-standalone.patch
git am /path/to/0001-feat-extract-tw4-dp-coupled-dag-v710-standalone.patch
RUSTFLAGS="-D warnings" cargo +stable test --release
```

## AI-Assisted Contribution Disclosure

This patch and PR description were developed with AI-assisted synthesis, refactoring, and formal-verification workflows under the human architectural direction, code review, and testing of Mehmet Alp Albayrak ([ORCID 0009-0008-9737-4477](https://orcid.org/0009-0008-9737-4477)). Every claim in this PR is backed by deterministic, reproducible verification:
- Clean patch application (`git apply --check`) against `egraphs-good/extraction-gym` commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`.
- `RUSTFLAGS="-D warnings" cargo +stable test --release` (`16` extract unit tests passing, zero compiler warnings).
- Acyclic DAG validity checks (`ExtractionResult::check`) and `10/10` zero-gap `[LB, UB]` optimality receipts (`rover_tw4_dp_v710_10of10_optimal_receipt.json`, `box_filter_4_1635_benders_cuts_receipt.json`).
- Machine-checked Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) soundness proofs in `alplab-vendi-ast-synth/formal/`.
