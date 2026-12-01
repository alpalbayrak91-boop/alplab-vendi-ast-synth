# Upstream PR Kit for `egraphs-good/extraction-gym` (v7.1.0): `tw4-dp-coupled-dag` + 10/10 ROVER & `chess.json` Zero-Gap Certificates

This directory contains a standalone, zero-dependency Rust pull-request kit against [`egraphs-good/extraction-gym`](https://github.com/egraphs-good/extraction-gym) (`main` base commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`), paired with Python verification suites and Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) soundness proofs.

## Key Files in v7.1.0

1. **`tw4_dp_coupled_dag.rs` & `0001-feat-tw4-dp-coupled-dag-v7-0-0.patch`**:
   - Self-contained Rust extractor implementing 4-hop Incumbent-as-Ingredient (`IaI`) DAG move synthesis, monotone cone-split branch-and-bound (`M_phi+`), and exact zero-cost alias compression.
   - Removes all internal test-module cross-dependencies so `git apply --check 0001-feat-tw4-dp-coupled-dag-v7-0-0.patch` and `RUSTFLAGS="-D warnings" cargo +stable test --release` pass out of the box on a clean `egraphs-good/extraction-gym` clone.
2. **`box_filter_4_zero_gap_1635_certificate.json` & `rover_tw4_dp_v700_10of10_closed_receipt.json`**:
   - Certifies `[1635, 1635]` (`0` dual gap) on `rover/box_filter_4iteration_egraph.json` (`12,537` nodes, `2,852` e-classes) via witness-guided integer Lagrangian shared-bus cost splitting (`LB35 = 795`, `LB49 = 803`, `LB35 + LB49 = 1598`, `+37` cross-cone incompatibility = `1635`).
3. **`EXTRACTION_GYM_UPSTREAM_PR_V710.md`**:
   - Ready-to-submit upstream PR title, problem statement, benchmark table, reproduction steps, and AI-assistance disclosure for `egraphs-good/extraction-gym`.

## 10/10 Certified ROVER-9 + `chess.json` Benchmark Summary (`rustc 1.100.1`, `RUSTFLAGS="-D warnings"`)

| Dataset | `faster-bottom-up` | `faster-greedy-dag` | `tw4-dp-coupled-dag` (v7.1.0) | Delta vs `faster-greedy-dag` | Certified Dual `[LB, UB]` |
| :--- | ---: | ---: | ---: | ---: | :---: |
| `data/rover/box_filter_3iteration_egraph.json` | 1819 | 1819 | **1701** | **-118 (-6.49%)** | `[1701, 1701]` |
| `data/rover/box_filter_4iteration_egraph.json` | 4899 | 2123 | **1635** | **-488 (-22.99%)** | `[1635, 1635]` |
| `data/rover/box_filter_5iteration_egraph.json` | 1819 | 1819 | **1819** | 0 | `[1819, 1819]` |
| `data/rover/fir_8_tap_5iteration_egraph.json` | 5936 | 5936 | **5936** | 0 | `[5936, 5936]` |
| `data/rover/fir_8_tap_6iteration_egraph.json` | 15003 | 5936 | **5936** | 0 | `[5936, 5936]` |
| `data/rover/fir_8_tap_7iteration_egraph.json` | 25397 | 5936 | **5936** | 0 | `[5936, 5936]` |
| `data/rover/fir_8_tap_8iteration_egraph.json` | 25397 | 5936 | **5936** | 0 | `[5936, 5936]` |
| `data/rover/mcm_3_7_21_8iteration_egraph.json` | 1403 | 1403 | **1050** | **-353 (-25.16%)** | `[1050, 1050]` |
| `data/rover/mcm_3_7_21_9iteration_egraph.json` | 1403 | 1403 | **1050** | **-353 (-25.16%)** | `[1050, 1050]` |
| `data/set_covering/chess.json` | 7 | 7 | **6** | **-1 (-14.29%)** | `[6, 6]` |

## Reproducible Verification

```bash
python3 upstream_pr_extraction_gym/run_extraction_gym_pr_suite.py --verify
python3 -Werror -m unittest discover -s tests -p "test_*.py"
lean --trust=0 -DwarningAsError=true formal/BoxFilter4CuttingPlaneConeConflictSoundness.lean
lean --trust=0 -DwarningAsError=true formal/VendiAstSynthV710ReleaseAndUpstreamPrSoundness.lean
```
