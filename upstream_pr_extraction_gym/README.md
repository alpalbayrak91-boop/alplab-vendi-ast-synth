# Upstream PR Kit for `egraphs-good/extraction-gym`: Coupled Post-Pass + Orphan-GC QVS Beam

This directory contains a drop-in upstream Rust pull-request kit against [`egraphs-good/extraction-gym`](https://github.com/egraphs-good/extraction-gym) (`main` base commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`), paired with a zero-dependency Python verification harness and a 16-theorem Pure-Init Lean 4.36.0 (`--trust=0` + `leanchecker`) soundness certificate.

## Included Extractors

1. **`faster-greedy-dag-postpass`** (`src/extract/faster_greedy_dag_coupled_postpass.rs`):
   - Exact dynamic-reachability DAG cost evaluation (`dag_cost_from_roots`).
   - Elitist dual-incumbent warm start (`min(FasterBottomUp, FasterGreedyDag)`).
   - `1-opt` coordinate descent followed by coupled `{2,3}`-class sibling replacement over shared-child neighborhoods.
2. **`qvs-orphan-gc-beam`** (`src/extract/qvs_orphan_gc_beam.rs`):
   - Closes all three structural defects identified in [`extraction-gym` PR #48](https://github.com/egraphs-good/extraction-gym/pulls):
     - **PR48-D1 (Orphan Reachability Inflation)**: Live `HashSet<ClassId>` garbage collection eliminates unreachable stale choices (`70 -> 20` exact witness).
     - **PR48-D2 (Negative Cost Soundness)**: Sign-safe baseline `d_min(c) = min(0, min_{n in c} op_cost(n))` prevents negative-weight pruning bugs.
     - **PR48-D3 (Clone Beam Collapse)**: Order-2 Vendi collision diversity (`qVS_2`) across topologically sorted `(ClassId, NodeId)` decision edges escapes shared-child local minima (`31 -> 25` on 3-consumer barrier; `VS_2: 1.714286 -> 2.112520`).

## Live Benchmark Summary (`rustc 1.100.1`, `RUSTFLAGS="-D warnings"`)

| Dataset | `faster-bottom-up` | `faster-greedy-dag` | `faster-greedy-dag-postpass` | `qvs-orphan-gc-beam` | Delta vs `faster-greedy-dag` |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `data/dummy_examples/choice.json` | 52.0 | 52.0 | 37.0 | 37.0 | **-15.0 (-28.85%)** |
| `data/rover/box_filter_3iteration_egraph.json` | 1819.0 | 1819.0 | 1701.0 | 1701.0 | **-118.0 (-6.49%)** |
| `data/tensat/resnet50.json` | 4.396867 | 4.396867 | 4.385795 | 4.385795 | **-0.011072** |
| `data/tensat/resnet50_acyclic.json` | 4.425745 | 4.425745 | 4.415993 | 4.415993 | **-0.009752** |
| `data/tensat/vgg.json` | 4.852382 | 4.850757 | 4.850757 | 4.850757 | 0.0 |
| `data/tensat/vgg_acyclic.json` | 4.866775 | 4.866775 | 4.866775 | 4.866775 | 0.0 |
| `data/dummy_examples/ab_add.json` | 7.0 | 7.0 | 7.0 | 7.0 | 0.0 |
| `data/dummy_examples/loop.json` | 5.0 | 5.0 | 5.0 | 5.0 | 0.0 |
| `data/rover/box_filter_5iteration_egraph.json` | 1819.0 | 1819.0 | 1819.0 | 1819.0 | 0.0 |
| `data/rover/fir_8_tap_5iteration_egraph.json` | 5936.0 | 5936.0 | 5936.0 | 5936.0 | 0.0 |

## Reproducible Verification

```bash
python3 upstream_pr_extraction_gym/run_extraction_gym_pr_suite.py --verify
python3 -W error -m unittest tests.test_extraction_gym_rust_qvs_pr_kit
lean --trust=0 -DwarningAsError=true formal/ExtractionGymRustPostpassQvsBeamPrSoundness.lean
```
