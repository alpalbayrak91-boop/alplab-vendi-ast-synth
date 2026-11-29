# alplab-vendi-ast-synth (v6.3.1)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](https://opensource.org/licenses/MIT)
[![Python 3.10--3.13](https://img.shields.io/badge/Python-3.10%20%7C%203.11%20%7C%203.12%20%7C%203.13-3776AB.svg)](https://www.python.org/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean_4.36.0-84%2F84_0--sorryAx-007EC6.svg)](https://lean-lang.org/)
[![SARIF v2.1.0](https://img.shields.io/badge/OASIS_SARIF-v2.1.0-informational.svg)](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)

Zero-dependency MIT-licensed Python 3.10+ and Pure-Init Lean 4.36.0 (`--trust=0`, `0 sorryAx`) toolkit for **EvoMem-GabaReplay Cross-Episode AST Co-Evolution**, **Exact-Rational (`Fraction`) Hash-Consed DAG Equality Saturation**, **ProofGate G69 PDG-Vendi+PROVE SARIF CLI**, **ProofGate G70 v7.1 Scoped CharLex Entailment-Graph / Leverage / Dissent SARIF CLI & Cloud Run Router (`/v1/audit/g70`, `/v1/audit/g70/v71`)**, **HapBO-LexGate-AST v1.1 PoolDPP-Schur Operator**, and **PEP 654/567 TryStar CreativeDC+IaI Isolation Synthesis**.

## Highlights in v6.3.1

- **ProofGate G70 v7.1 Scoped CharLex + Strict-Bitmask EG Router (`proofgate-g70-eg-lev-dissent-sarif`, `proofgate-g70-v71-scoped-sarif`)**: Closes `D1..D6` live across `/v1/audit/g70` and `/v1/audit/g70/v71` (char-literal `'"'` and French-guillemet lexer isolation, per-declaration scoped Mathlib4 junk-value guards, multi-variable binder & `Nat >= 0` interval feasibility, strict `[0, 2^u - 1]` bitmask Entailment Graph brackets, and 12-pass percent-decoded SARIF URI sanitization), backed by `19/19` zero-sorry declarations in `formal/ProofGateG70V71ScopedSoundness.lean` (`VS_2 = 5.636658 >= 3.0`).
- **HapBO-LexGate-AST v1.1 PoolDPP-Schur Operator (`alplab-hapbo-lexgate-ast`)**: Synthesizes [HapBO (Giroux et al., Nov 2026, arXiv:2611.25100v1)](https://arxiv.org/abs/2611.25100v1), [PoolDPP (Nov 2026, arXiv:2611.25003v1)](https://arxiv.org/abs/2611.25003v1), [DivAlgo (Jangra & Muresan, Oct 2026, arXiv:2610.19157v1)](https://arxiv.org/abs/2610.19157v1), [CreativeDC (Nguyen et al., Jun 2026, arXiv:2512.23601v2)](https://arxiv.org/abs/2512.23601v2), and [Quality-Weighted Vendi Scores (Nguyen & Dieng, ICML 2024, arXiv:2405.02449v1)](https://arxiv.org/abs/2405.02449v1). Closes `H1..H5` via pure-AST `match/case` fail-closed gate (`-30000` on `NaN`/`float`/`str`/`bool`/`None`), bounded rational order-preserving `LexicographicGate`, sandboxed AST expression splicing, Schur active-support `cQVS`, per-function WL-AST scope isolation, and `18/18` theorems in `formal/HapboLexGateAstSoundness.lean`.
- **ProofGate G69 PDG-Vendi+PROVE Router & PEP 654/567 TryStar v3.3 Synth**: Ships `proofgate-g69-pdg-prove-sarif` (`100+` Python PR AST ablation) and 6 orthogonal `except*` `ContextVar` isolation operators (`qVS_1 = 4.367951`, `13/13` theorems in `formal/TryStarIaIVendiSynthV33Soundness.lean`).
- **Hash-Consed DAG Exact-Rational EqSat & Leave-One-Out `VAS_2` Sybil Gate (v3.2.0 Core)**: Compresses `k=14` SSA `math.hypot` DAGs `>6,100x` and detects `33.3%` Sybil clone subpopulations (`min_VAS_2 = -0.417809 < 0`) per [Friedman & Dieng (TMLR 2023, arXiv:2210.02410)](https://arxiv.org/abs/2210.02410) and [Pasarkar & Dieng (AISTATS 2024, arXiv:2310.12952v3)](https://arxiv.org/abs/2310.12952v3).

## Quickstart

```bash
pip install --no-deps -e .
PYTHONPATH=src pytest -W error
proofgate-g70-eg-lev-dissent-sarif --health
proofgate-g70-v71-scoped-sarif --self-test
alplab-hapbo-lexgate-ast
proofgate-g69-pdg-prove-sarif --health
proofgate-v32-aws-oss-nov30-bridge --repo-root . --json-out aws-oss-receipt.json --sarif-out aws-oss-report.sarif
lean --trust=0 -DwarningAsError=true formal/ProofGateG70V71ScopedSoundness.lean
lean --trust=0 -DwarningAsError=true formal/HapboLexGateAstSoundness.lean
lean --trust=0 -DwarningAsError=true formal/TryStarIaIVendiSynthV33Soundness.lean
```

## Cloud & AWS Graviton ARM64 Verification Workload (`AWS-OSS-NOV30-2026`)

This independent, non-VC-funded MIT open-source project runs zero-dependency Python 3.10+ matrix tests, stateless OASIS SARIF v2.1.0 container benchmarks, and `lean --trust=0 -DwarningAsError=true` formal proofs natively on Amazon EC2 Graviton ARM64 (`c7g`/`t4g` Spot), Amazon ECS on AWS Fargate, AWS CodeBuild SARIF gates, and Amazon S3 reproducible `.olean` / RFC 6962 Merkle artifact caches under [AWS Cloud Credits for Open Source Projects](https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/) (`1000.00 USD` promotional credit plan under strict Lock-80 `800.00 USD` ceiling: `798.00 USD` active schedule at `66.50 USD/month` + `202.00 USD` safety reserve, `0.00 USD` card overage via two free [AWS Budgets IAM Deny actions](https://docs.aws.amazon.com/cost-management/latest/userguide/budgets-controls.html)).

## Transparent AI-Assisted Engineering Disclosure

Developed with AI-assisted synthesis and verification workflows under human architectural direction and review by Mehmet Alp Albayrak ([ORCID 0009-0008-9737-4477](https://orcid.org/0009-0008-9737-4477)), aligned with [NLnet Foundation Generative AI Policy v2.0](https://nlnet.nl/foundation/policies/generativeAI/). Every theorem and gate is deterministically verified by Python unit/property tests and the Lean 4.36.0 (`--trust=0`, `0 sorryAx`) kernel.
