# ast-vendi-forge (`vendi-ast-forge` v1.1.0): 50-Step Evolutionary AST Synthesis Showcase

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](https://opensource.org/licenses/MIT)
[![Python 3.10+](https://img.shields.io/badge/Python-3.10%2B-3776AB.svg)](https://docs.python.org/3/library/ast.html)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0_Pure_Init-purple.svg)](https://github.com/leanprover/lean4)
[![SARIF v2.1.0](https://img.shields.io/badge/OASIS-SARIF_v2.1.0-teal.svg)](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)

Zero-dependency Python AST evolutionary program synthesis engine comparing **Standard Tournament Selection (`k=4`)**, **Epsilon-Lexicase Selection**, and **Two-Stage Vendi+Quality Cascade Selection (`O(M)` trace-normalized `qVS_2` -> `O(M^3)` Jacobi `qVS_1`)** across **50 evolutionary generations**, grounded on:
- Live PG17 `public.alplab_cikti_arsiv` (`15,583` records, `348,919,507` characters across `7` `kip` modalities; `8` SHA-256 verified seed archetypes), and
- Live PG17 `public.alpess_shipments` (`N = 108` shipments totaling `5464.80 USD` across `8` strata, plus `BLG-BF595DAC` `50.25 km / k=3` consolidation exact `ROUND_HALF_UP` parity at `42.76 USD`).

---

## 1. Defects Closed in v1.1.0 (`VAF-D0` .. `VAF-D3`)

| Defect ID | Failure Mode Reproduced in `vendi-ast-forge` v1.0.0 | Root Cause | v1.1.0 Closure & Lean 4.36.0 Theorem |
| :--- | :--- | :--- | :--- |
| **`VAF-D0`** | `tools/vendi_ast_forge.py` raised `ModuleNotFoundError: No module named 'vendi_ast_forge'` inside isolated `hub_sandbox_python` (`cwd=/`) | Host-relative `sys.path` dependency without standalone fallback | Self-contained zero-dependency core + `python3 -I` isolated subprocess verification (`test_01_vaf_d0_isolated_sandbox_self_containment`) |
| **`VAF-D1`** | Commutative & flipped-relational AST clones (`max(0, d-50)*120 + 5000` vs `5000 + 120*max(d-50, 0)`, `50 < d` vs `d > 50`) scored `0.565..0.632` Ruzicka similarity instead of `1.000` | Ordered field traversal on `Add`/`Mult`/`And`/`Or`/`min`/`max` and unnormalized `Gt`/`GtE` | Associative-commutative flattening + lexicographic child sorting + `Gt -> Lt` / `GtE -> LtE` canonicalization (`vaf_d1_comm_swap_invariant`, `vaf_d1_flipped_rel_lt_gt_equiv`) |
| **`VAF-D2`** | Tariff slopes `120` cents/km (`10.00 USD` split-leg arbitrage gap) and `100` cents/km (`0.00 USD` arbitrage-closed) collided at `1.000` structural similarity | Coarse `val // 250` bucket mapped both `100` and `120` to `Int:Scale:0` | Exact integer resolution in `[-64..256]` and `20`-unit bands above (`vaf_d2_legacy_bucket250_collision_100_120`, `vaf_d2_fine_bucket_separates_100_120`) |
| **`VAF-D3`** | `vendi_score_q2(2.5 * I_4)` returned `0.64` (and `1.0` on `2 * I_4`) instead of `4.0`, violating positive scale invariance | Hardcoded `n^2 / ||K||_F^2` instead of `(tr K)^2 / ||K||_F^2` | Trace-normalized `(tr K)^2 / ||K||_F^2` and trace-normalized LOO `VAS_2` (`vaf_d3_trace_normalized_vs2_scale_invariant`, `vaf_d3_trace_normalized_vs2_ident_n`) |

---

## 2. 50-Step Evolutionary Pricing Synthesis Curve (5 Seeds x 50 Steps, Archive `M = 8`)

Initial population at Step `0` consists of the `8` partial domain archetypes anchored to verified PG17 `public.alplab_cikti_arsiv` SHA-256 records (`mean_VS1 = 3.0652`, `mean_qVS1 = 1.2943`, `best_RMSE = 692.48 cents = 6.92 USD`). Offspring are generated purely by recombining population members via `Op_IntCeilConvexSplice`, `Op_CreativeDcEnvelopeClamp`, `Op_TropicalMedianConsensus`, `Op_OctagonGuardBranchCrossover`, and **`Op_SymbolicMarginalDeltaSplice`** (`spliced(x, v) = base(x, v) + max(0, donor(x, v) - donor(x, v_0))`).

| Selector (`5` Seeds Mean) | Step `0` `VS_1` / `qVS_1` | Step `10` `VS_1` / `qVS_1` | Step `20` `VS_1` / `qVS_1` | Step `30` `VS_1` / `qVS_1` | Step `50` `VS_1` | Step `50` `qVS_1` | Step `50` Best RMSE (cents / USD) | Distinct AST Families | Arbitrage-Free Elites |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **`standard_tournament` (`k=4`)** | `3.0652` / `1.2943` | `1.0000` / `0.6762` | `1.0000` / `0.6762` | `1.0000` / `0.6762` | `1.0000` | `0.6762` | `574.78` (`5.75 USD`) | `1.00` | `8.00 / 8` |
| **`epsilon_lexicase`** | `3.0652` / `1.2943` | `1.5550` / `0.8334` | `1.4888` / `0.8899` | `1.5314` / `0.8774` | `1.5395` | `0.8764` | `571.69` (`5.72 USD`) | `2.00` | `4.40 / 8` |
| **`vendi_qvs_cascade` (`VS_2 -> qVS_1`)** | `3.0652` / `1.2943` | `3.7984` / `2.3950` | `3.8158` / `2.4201` | `3.8305` / `2.4351` | **`3.8660`** (`3.87x`) | **`2.4617`** (`3.64x`) | **`542.25` (`5.42 USD`)** (Seed 0: `439.17` / `4.39 USD`) | **`6.60`** | **`8.00 / 8`** |

### Task B — 50-Step Online 1D Bin-Packing Priority AST Synthesis (`12` Streams, `Cap = 1000`)

| Selector | Final `VS_1` | Final `VS_2` | Final `qVS_1` | Best Quality | Mean Bin Excess | Unique AST Sources / Families |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **`standard_tournament` (`k=4`)** | `2.1930` | `1.7012` | `1.0121` | `0.4615` | `1.7500` | `4` / `3` |
| **`vendi_qvs_cascade` (`VS_2 -> qVS_1`)** | **`5.1596`** (`2.35x`) | **`3.4819`** (`2.05x`) | **`2.2896`** (`2.26x`) | **`0.4615`** | **`1.7500`** | **`8` / `5`** |

---

## 3. Formal Verification (`formal/VendiAstForgeEvo50Soundness.lean`)

Verified on **Lean 4.36.0** (`lean --trust=0 -DwarningAsError=true`, zero `Mathlib`, `set_option autoImplicit false`, `set_option warningAsError true`, **22/22 public theorems**, **`0 sorryAx`**).

---

## 4. Primary Scientific References

1. Friedman, D., & Dieng, A. B. (2023). *The Vendi Score: A Diversity Evaluation Metric for Machine Learning*. TMLR. [arXiv:2210.02410](https://arxiv.org/abs/2210.02410v2) | [GitHub: vertaix/Vendi-Score](https://github.com/vertaix/Vendi-Score)
2. Pasarkar, A. P., & Dieng, A. B. (2024). *Cousins Of The Vendi Score*. AISTATS 2024. [arXiv:2310.12952](https://arxiv.org/abs/2310.12952v3)
3. Nguyen, Q., & Dieng, A. B. (2024). *Quality-Weighted Vendi Scores And Their Application To Diverse Experimental Design*. ICML 2024. [arXiv:2405.02449](https://arxiv.org/abs/2405.02449v1) | [GitHub: vertaix/Quality-Weighted-Vendi-Score](https://github.com/vertaix/Quality-Weighted-Vendi-Score)
4. Pasarkar, A. P., & Dieng, A. B. (2026). *Vendi Anomaly Scores for Efficient and Accurate Anomaly Detection*. NeurIPS 2026. [arXiv:2611.12871](https://arxiv.org/abs/2611.12871v1)
5. Nguyen, M., Tschiatschek, S., & Singla, A. (2026). *Enhancing Diversity of LLM-Generated Educational Tasks (CreativeDC)*. EDM 2026. [arXiv:2512.23601](https://arxiv.org/abs/2512.23601v2)
6. Romera-Paredes, B., et al. (2024). *Mathematical discoveries from program search with large language models (FunSearch)*. Nature, 625, 468-475. [DOI:10.1038/s41586-023-06924-6](https://doi.org/10.1038/s41586-023-06924-6)
7. Helmuth, T., McPhee, N. F., & Spector, L. (2016). *Effects of Lexicase and Tournament Selection on Diversity Recovery and Maintenance*. GECCO 2016. [DOI:10.1145/2908961.2931657](https://doi.org/10.1145/2908961.2931657)
8. Pantridge, E., Helmuth, T., McPhee, N. F., & Spector, L. (2018). *Specialization and elitism in lexicase and tournament selection*. GECCO 2018. [DOI:10.1145/3205651.3208220](https://doi.org/10.1145/3205651.3208220)
9. de Melo, V. V., Vargas, D. V., & Banzhaf, W. (2019). *Batch tournament selection for genetic programming*. GECCO 2019. [DOI:10.1145/3321707.3321793](https://doi.org/10.1145/3321707.3321793)
10. Sobania, D., Schweim, D., & Rothlauf, F. (2022). *A Comprehensive Survey on Program Synthesis With Evolutionary Algorithms*. IEEE TEVC. [DOI:10.1109/tevc.2022.3162324](https://doi.org/10.1109/tevc.2022.3162324)
11. Bagnara, R., Hill, P. M., & Zaffanella, E. (2007). *An Improved Tight Closure Algorithm for Integer Octagonal Constraints*. [arXiv:0705.4618](https://arxiv.org/abs/0705.4618v2)
12. OASIS Standard (2020). *SARIF Version 2.1.0*. [OASIS SARIF v2.1.0](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)
