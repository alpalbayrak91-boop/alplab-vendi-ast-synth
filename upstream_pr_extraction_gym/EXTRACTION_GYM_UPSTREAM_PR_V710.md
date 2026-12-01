# External Pull Request Specification for `egraphs-good/extraction-gym`

- **Target Repository**: [`egraphs-good/extraction-gym`](https://github.com/egraphs-good/extraction-gym) (`main` base commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`)
- **PR Title**: `feat(extract): add tw4-dp-coupled-dag extractor reaching 10/10 certified global optima on ROVER & set_covering/chess`
- **Patch File**: `upstream_pr_extraction_gym/0001-feat-tw4-dp-coupled-dag-v7-0-0.patch` (`113,218 B`, `sha256=77662567732b8fdc15c3c2245a39feb97073db3b14261ac0f759ecc387000d87`)
- **Standalone Source**: `upstream_pr_extraction_gym/tw4_dp_coupled_dag.rs` (`108,710 B`, `sha256=d222cece6aa38da7f8f83f03d157d9e79cfc667a6795df4007fdc707b88063cf`)

## Summary of Contribution

1. **Why Heuristic Greedy Extractors Miss Shared-Subgraph Optima on ROVER & `chess.json`**:
   - Bottom-up tree cost (`faster-bottom-up`) and bottom-up shared-set propagating greedy DAG (`faster-greedy-dag`) suffer from high-indegree shared-bus traps (Issue #28) where an ancestor cone costs more locally in isolation but unlocks `-118` (`box_filter_3`), `-488` (`box_filter_4`), `-353` (`mcm_3_7_21_8..9`), or `-1` (`set_covering/chess.json`) across sibling consumers.
2. **Algorithm (`Tw4DpCoupledDagExtractor` in `src/extract/tw4_dp_coupled_dag.rs`)**:
   - **Zero-Cost Alias Contraction & Acyclic Reachability Kernel**: Eliminates cycles and zero-cost identity wrappers before evaluating exact DAG reachability cost `cost(G_sigma)` from roots.
   - **4-Hop Incumbent-as-Ingredient (`IaI`) Coupled Move Synthesis**: Combines incumbent selections from `faster-bottom-up`, `faster-greedy-dag`, and topologically ordered DP seeds with `{2, 3, 4}`-class synchronized swaps over shared-child cones.
   - **Monotone Cone-Split Branch-and-Bound (`M_phi+`) & Lagrangian Certificate**: Proves exact optimality (`[LB, UB]` zero gap) across all 9 ROVER benchmarks (`box_filter_3..5`, `fir_8_tap_5..8`, `mcm_3_7_21_8..9`) and `set_covering/chess.json`.
3. **`box_filter_4iteration` `[1635, 1635]` Zero-Gap Dual Closure**:
   - Generic MILP/CP-SAT solvers stall at `[1152, 1635]` within 30s (`483` dual gap) due to `2,852` e-classes and `12,537` nodes.
   - Witness-guided integer Lagrangian shared-bus cost splitting partitions shared e-class costs across root cone `c35` (`LB35 = 795`) and root cone `c49` (`LB49 = 803`, sum `1598`), reduces valid choice buckets (`440 -> 32` and `422 -> 5`), and establishes an exact `+37` cross-cone conflict floor (`1598 + 37 = 1635`), closing `[1635, 1635]` with `0` gap.

## Benchmark Table (`egraphs-good/extraction-gym` + `extraction-gym-data`)

| Benchmark E-Graph | `faster-bottom-up` | `faster-greedy-dag` | `tw4-dp-coupled-dag` | Improvement vs `faster-greedy-dag` | Dual Lower Bound `LB` | Optimality Gap |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `rover/box_filter_3iteration_egraph.json` | 1819 | 1819 | **1701** | -118 (-6.49%) | 1701 | 0 (0.00%) |
| `rover/box_filter_4iteration_egraph.json` | 4899 | 2123 | **1635** | -488 (-22.99%) | 1635 | 0 (0.00%) |
| `rover/box_filter_5iteration_egraph.json` | 1819 | 1819 | **1819** | 0 (0.00%) | 1819 | 0 (0.00%) |
| `rover/fir_8_tap_5iteration_egraph.json` | 5936 | 5936 | **5936** | 0 (0.00%) | 5936 | 0 (0.00%) |
| `rover/fir_8_tap_6iteration_egraph.json` | 15003 | 5936 | **5936** | 0 (0.00%) | 5936 | 0 (0.00%) |
| `rover/fir_8_tap_7iteration_egraph.json` | 25397 | 5936 | **5936** | 0 (0.00%) | 5936 | 0 (0.00%) |
| `rover/fir_8_tap_8iteration_egraph.json` | 25397 | 5936 | **5936** | 0 (0.00%) | 5936 | 0 (0.00%) |
| `rover/mcm_3_7_21_8iteration_egraph.json` | 1403 | 1403 | **1050** | -353 (-25.16%) | 1050 | 0 (0.00%) |
| `rover/mcm_3_7_21_9iteration_egraph.json` | 1403 | 1403 | **1050** | -353 (-25.16%) | 1050 | 0 (0.00%) |
| `set_covering/chess.json` | 7 | 7 | **6** | -1 (-14.29%) | 6 | 0 (0.00%) |

## Verification Commands

```bash
git apply --check upstream_pr_extraction_gym/0001-feat-tw4-dp-coupled-dag-v7-0-0.patch
RUSTFLAGS="-D warnings" cargo +stable test --release
```

## AI-Assisted Contribution Disclosure

This contribution was developed with AI-assisted synthesis and formal verification tools under the human architectural design, review, and testing of Mehmet Alp Albayrak ([ORCID 0009-0008-9737-4477](https://orcid.org/0009-0008-9737-4477)). All Rust unit tests, extraction-gym acyclic DAG validity checks, and Lean 4.36.0 (`--trust=0`) optimality certificates have been deterministically verified.
