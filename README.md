# alplab-vendi-ast-synth (v3.2.0)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](https://opensource.org/licenses/MIT)
[![Python 3.10--3.13](https://img.shields.io/badge/Python-3.10%20%7C%203.11%20%7C%203.12%20%7C%203.13-3776AB.svg)](https://www.python.org/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean_4.36.0-28%2F28_0--sorryAx-007EC6.svg)](https://lean-lang.org/)
[![SARIF v2.1.0](https://img.shields.io/badge/OASIS_SARIF-v2.1.0-informational.svg)](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)

Zero-dependency MIT-licensed Python 3.10+ and Pure-Init Lean 4.36.0 (`--trust=0`, `0 sorryAx`) toolkit for **EvoMem-GabaReplay Cross-Episode AST Co-Evolution**, **Exact-Rational (`Fraction`) Hash-Consed DAG Equality Saturation**, **O(n^2) Frobenius Leave-One-Out Vendi Anomaly Score (`VAS_2`) Sybil Subpopulation Detection**, **Dual-Tier Def-Use ExactRat AST Fingerprinting**, and **Stateless OASIS SARIF v2.1.0 HTTP/CLI Verification (`/v1/synth/evomem-vas-dag`)**.

## Highlights in v3.2.0

- **Hash-Consed DAG Exact-Rational (`Q`-Module) EqSat (`HashConsedExactRatEGraphV32`)**: Compresses exponential `k=14` SSA `math.hypot` DAGs from `>245,000` tree-inlined AST nodes down to `<=40` hash-consed e-nodes (`>6,100x` reduction), eliminates IEEE-754 float drift (`(x / 3.0) * 30.0 == 10 * x`, `((x / 7.0) * 7.0) - x == 0`), and canonicalizes symmetric `math.hypot(x, y) == math.hypot(y, x)` alongside dead-store-pruned positional De Bruijn AST fingerprints (`compute_dual_tier_ast_defuse_sha256_v32`).
- **O(n^2) Leave-One-Out Vendi Anomaly Score (`VAS_2`) Sybil Gate**: Detects `33.3%` (`3/9`) Sybil clone subpopulations (`min_VAS_2 = -0.417809 < 0`) following [Friedman & Dieng (TMLR 2023, arXiv:2210.02410)](https://arxiv.org/abs/2210.02410) and [Pasarkar & Dieng (ICLR 2024, arXiv:2310.12952)](https://arxiv.org/abs/2310.12952), returning HTTP `422` with deterministic OASIS SARIF v2.1.0 diagnostics and RFC 8785 JCS / RFC 6962 Merkle transparency receipts.
- **EvoMem-GabaReplay Cross-Episode Co-Evolution (`EvoMemGabaReplayBankV32`)**: Ridge-shrunk (`gamma = 0.82`) cross-episode LinUCB + inhibitory dead-eclass pruning achieves `ID = 0.9571` (`+430 bps` over `v3.0`) and `OOD = 0.9327` (`+781 bps` over `v3.0`) within a strict `<= 112` evaluation budget (`VS_0.5 = 7.4075`, `VS_1 = 6.7948`, `VS_2 = 5.6683`, `min_VAS_2 = +0.1762`, live gate `4716 bps`).
- **Machine-Checked Pure-Init Lean 4.36.0 Proofs (`0 sorryAx`)**: Ships `18/18` theorems in `formal/EvoMemVasExactRatV32Soundness.lean` and `10/10` theorems in `formal/AwsOssNov30Lock80V32BridgeSoundness.lean` (`28/28` total, verified via `lean --trust=0 -DwarningAsError=true`).

## Quickstart

```bash
pip install --no-deps -e .
python3 -Werror -m unittest discover -s tests -p "test_*.py" -v
proofgate-v32-evomem-vas-eqsat --pbt-trials 2500 --num-seeds 8 --json-out receipt-v32.json --sarif-out report-v32.sarif
proofgate-v32-aws-oss-nov30-bridge --repo-root . --json-out aws-oss-receipt.json --sarif-out aws-oss-report.sarif
lean --trust=0 -DwarningAsError=true formal/EvoMemVasExactRatV32Soundness.lean
lean --trust=0 -DwarningAsError=true formal/AwsOssNov30Lock80V32BridgeSoundness.lean
```

## Cloud & AWS Graviton ARM64 Verification Workload (`AWS-OSS-NOV30-2026`)

This independent, non-VC-funded MIT open-source project runs zero-dependency Python 3.10+ matrix tests, stateless `/v1/synth/evomem-vas-dag` OASIS SARIF v2.1.0 container benchmarks, and `lean --trust=0 -DwarningAsError=true` formal proofs natively on Amazon EC2 Graviton ARM64 (`c7g`/`t4g` Spot), Amazon ECS on AWS Fargate, AWS CodeBuild SARIF gates, and Amazon S3 reproducible `.olean` / RFC 6962 Merkle artifact caches under [AWS Cloud Credits for Open Source Projects](https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/) (`1000.00 USD` promotional credit plan under strict Lock-80 `800.00 USD` ceiling: `798.00 USD` active schedule at `66.50 USD/month` + `202.00 USD` safety reserve, `0.00 USD` card overage via two free [AWS Budgets IAM Deny actions](https://docs.aws.amazon.com/cost-management/latest/userguide/budgets-controls.html)).

## Transparent AI-Assisted Engineering Disclosure

Developed with AI-assisted synthesis and verification workflows under human architectural direction and review by Mehmet Alp Albayrak ([ORCID 0009-0008-9737-4477](https://orcid.org/0009-0008-9737-4477)), aligned with [NLnet Foundation Generative AI Policy v2.0](https://nlnet.nl/foundation/policies/generativeAI/). Every theorem and gate is deterministically verified by Python unit/property tests and the Lean 4.36.0 (`--trust=0`, `0 sorryAx`) kernel.

## ShiftScreen-OHSF-BN-Vendi v2.0.0 (Delayed-Label OHSF & Exact-Rational B/n Phase Gate)

- **Module**: `src/alplab_vendi_ast_synth/shiftscreen_ohsf_bn_ebh_vendi_v20.py` (`proofgate-shiftscreen-ohsf-bn-v20 --self-test`)
- **Formal Kernel**: `formal/ShiftScreenOhsfBnConformalEbhV20Soundness.lean` (22/22 pure-Init Lean 4.36.0 theorems, `--trust=0 -DwarningAsError=true`, `0 sorryAx`)

## ShiftScreen-RNHT-OHSF-Vendi v3.0.0 (`IS-AFSPORK-D0BB41`)
- Closes `OHSF-V20-D1..D5` via Symmetric Radon-Nikodym Horvitz-Thompson (`RN-HT`) censored delayed conformal selection (`E_H0 = 71/121 <= 1`), tie-safe atom-prefix within-group e-values, `O(K^2)` Beta-integral between-group e-values, budget-safe `ep-BH` + exact `Fraction` Closed `e-BH`, 420,768-row 12-station UCI PRSA Beijing PM2.5 field benchmark (`DOI: 10.24432/C5RK5G`), ProofGate `/v2/audit/ohsf-ebh` router, 10-operator `qVS_2 = 9.619082 >= 3.0`, and 24/24 `--trust=0` Lean 4.36.0 theorems.
