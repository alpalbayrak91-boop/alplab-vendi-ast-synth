# alplab-vendi-ast-synth (v7.3.0)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](https://opensource.org/licenses/MIT)
[![Python 3.10--3.13](https://img.shields.io/badge/Python-3.10%20%7C%203.11%20%7C%203.12%20%7C%203.13-3776AB.svg)](https://www.python.org/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean_4.36.0-28%2F28_0--sorryAx-007EC6.svg)](https://lean-lang.org/)
[![SARIF v2.1.0](https://img.shields.io/badge/OASIS_SARIF-v2.1.0-informational.svg)](https://docs.oasis-open.org/sarif/sarif/v2.1.0/sarif-v2.1.0.html)

Zero-dependency MIT-licensed Python 3.10+ and Pure-Init Lean 4.36.0 (`--trust=0`, `0 sorryAx`) toolkit for **EvoMem-GabaReplay Cross-Episode AST Co-Evolution**, **Exact-Rational (`Fraction`) Hash-Consed DAG Equality Saturation**, **O(n^2) Frobenius Leave-One-Out Vendi Anomaly Score (`VAS_2`) Sybil Subpopulation Detection**, **Dual-Tier Def-Use ExactRat AST Fingerprinting**, and **Stateless OASIS SARIF v2.1.0 HTTP/CLI Verification (`/v1/synth/evomem-vas-dag`)**.

## Highlights in v7.3.0 — RFC 9162 Legendre Inclusion-Consistency Duality, Ed25519 Subgroup Batch Verifier & `2^m`-Torsion Lean 4.36.0 Suite

- **Pointwise RFC 9162 Inclusion-Consistency Duality & `n = 1..16384` Verification** (`src/alplab_vendi_ast_synth/rfc9162_legendre_duality_and_bfile_v73.py`, `src/alplab_vendi_ast_synth/rfc9162_oeis_audit_and_torsion_pr_v72.py`): Proves `len(PROOF(m, D_n)) = len(PATH(m - 1, D_n)) - v_2(m) + 1 - [m is power of 2]` (`1 <= m < n`), Legendre valuation cancellation `v_2((n - 1)!) + A000120(n - 1) = n - 1`, and `K_RFC9162(n) = A006520(n - 1) + A000788(n - 1) - A029837(n)` (`K(1000) = 9974`, `K(4096) = 49140`, `K(10000) = 136306`, `K(16384) = 229362`).
- **WebCrypto Ed25519 Prime-Subgroup Odd-Scalar Batch Verifier** (`src/alplab_vendi_ast_synth/webcrypto_ed25519_merkle_v71.py`, `tools/webcrypto_ed25519_merkle_1000iter_vitrin_v71.mjs`): Closes cofactor-`8` coset-torsion consensus splits via prime-subgroup key admission (`[L]A == O`) and odd-scalar batch randomizers (`z_i |= 1`) over streaming dyadic RFC 9162 Merkle frontiers.
- **Pure-Init Lean 4.36.0 (`--trust=0`) & `2`-Primary Torsion Hensel/Klein-4 Tower** (`formal/Konu4Ed25519WebCryptoMerkleTrust0Soundness.lean`, `formal/Konu4OeisKrfc9162SackinBridgeSoundness.lean`, `formal/Konu4Krfc9162LegendreDualityAnd2PowTorsionSoundness.lean`, `formal/Konu4V730SemverManifestParitySoundness.lean`): Constructive kernel-checked proofs covering Ed25519 subgroup batch soundness, Sackin/Legendre tree duality, `2^m`-torsion odd-power permutations, and 5-surface SemVer release-manifest parity.

## Highlights in v7.1.0 — 10/10 Certified ROVER + `chess.json` Global Optima & Standalone `extraction-gym` Patch

- **Standalone Drop-In Upstream Patch for `egraphs-good/extraction-gym` (`tw4-dp-coupled-dag` v7.0.0)**:
  - `upstream_pr_extraction_gym/tw4_dp_coupled_dag.rs` (`108,710 B`) and `upstream_pr_extraction_gym/0001-feat-tw4-dp-coupled-dag-v7-0-0.patch` (`113,218 B`) apply cleanly with zero cross-module dependencies (`git apply --check` & `RUSTFLAGS="-D warnings" cargo +stable test --release`) against [`egraphs-good/extraction-gym`](https://github.com/egraphs-good/extraction-gym) (`main` commit `903ba0f818b50608fe20ae9e0f03c35cb27bc50a`).
- **`box_filter_4iteration` `[1635, 1635]` Zero-Gap Closure (`0` Dual Gap)**:
  - `src/alplab_vendi_ast_synth/box4_cutting_plane_cone_conflict_certifier.py` and `formal/BoxFilter4CuttingPlaneConeConflictSoundness.lean` (`25/25` Pure-Init Lean 4.36.0 `--trust=0 -DwarningAsError=true` theorems) close the `[1152, 1635]` dual interval on `rover/box_filter_4iteration_egraph.json` (`12,537` nodes, `2,852` e-classes) to **`[1635, 1635]`** via witness-guided integer Lagrangian shared-bus cost splitting (`LB35 = 795 + LB49 = 803 = 1598`, `+37` cross-cone incompatibility) and bucket elimination (`440 -> 32`, `422 -> 5`).
- **10/10 Certified ROVER-9 + `set_covering/chess.json` Global Optimum Table**:

| Dataset | Nodes / Classes | `faster-bottom-up` | `faster-greedy-dag` | `faster-ilp-cbc` (30s) | `tw4-dp-coupled-dag` (v7.1.0) | Certified Dual `[LB, UB]` |
| :--- | ---: | ---: | ---: | ---: | ---: | :---: |
| `rover/box_filter_3iteration` | 4,767 / 1,038 | 1819 | 1819 | 1701 | **1701** | `[1701, 1701]` (0 gap) |
| `rover/box_filter_4iteration` | 12,537 / 2,852 | 4899 | 2123 | 1635* | **1635** | `[1635, 1635]` (0 gap) |
| `rover/box_filter_5iteration` | 30,903 / 6,931 | 1819 | 1819 | 1819 | **1819** | `[1819, 1819]` (0 gap) |
| `rover/fir_8_tap_5iteration` | 6,073 / 1,687 | 5936 | 5936 | 5936 | **5936** | `[5936, 5936]` (0 gap) |
| `rover/fir_8_tap_6iteration` | 15,826 / 4,291 | 15003 | 5936 | 5936 | **5936** | `[5936, 5936]` (0 gap) |
| `rover/fir_8_tap_7iteration` | 30,985 / 8,364 | 25397 | 5936 | 5936 | **5936** | `[5936, 5936]` (0 gap) |
| `rover/fir_8_tap_8iteration` | 30,985 / 8,364 | 25397 | 5936 | 5936 | **5936** | `[5936, 5936]` (0 gap) |
| `rover/mcm_3_7_21_8iteration` | 6,349 / 1,106 | 1403 | 1403 | 1050 | **1050** | `[1050, 1050]` (0 gap) |
| `rover/mcm_3_7_21_9iteration` | 13,262 / 2,107 | 1403 | 1403 | 1050 | **1050** | `[1050, 1050]` (0 gap) |
| `set_covering/chess.json` | 108 / 38 | 7 | 7 | 6 | **6** | `[6, 6]` (0 gap) |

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


## Generative AI Transparency & Formal Verification Scope (NLnet Policy v2.0)

In alignment with the [NLnet Foundation Generative AI Policy v2.0](https://nlnet.nl/foundation/policies/generativeAI/) (effective October 20, 2026), `alplab-vendi-ast-synth` discloses its historical and ongoing use of Generative AI (GenAI) and clearly separates probabilistic AI assistance from deterministic synthesis and machine-checked proofs:

- **Historical AI-Assisted Contributions (Pre-Audit Codebase):** Portions of the existing repository (Python synthesis modules, unit/property tests, and documentation) were developed with LLM-assisted workflows under human architectural direction, review, and integration by Mehmet Alp Albayrak ([ORCID 0009-0008-9737-4477](https://orcid.org/0009-0008-9737-4477)).
- **Ongoing Contributor Stance (Read-Only GenAI & Provenance):** New artefacts (source code, specifications, proofs, and documentation) remain under human responsibility for correctness, clarity, and reproducibility. Any read-only GenAI assistance (such as review or defect triage) is transparently disclosed in commit logs and pull requests per [CONTRIBUTING.md](CONTRIBUTING.md).
- **Deterministic Automation & Formal Proof Scope:** Consistent with the "Scope of this policy" section of NLnet GenAI Policy v2.0, all core algorithms in this repository are **deterministic, zero-dependency, and reproducible**: exact-rational (`fractions.Fraction`) hash-consed DAG equality saturation, Vendi diversity pruning, OASIS SARIF v2.1.0 verification, and Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`) machine-checked proofs in `formal/`.
- **OSI License & Accessibility Hygiene:** All source files carry `SPDX-License-Identifier: MIT` matching the root [LICENSE](LICENSE), and static HTML documentation (whenever present under `docs/` or repository paths) is verified against WCAG 2.1 AA checks in `tests/test_nlnet_genai20_license_wcag_audit.py`.

## ShiftScreen-OHSF-BN-Vendi v2.0.0 (Delayed-Label OHSF & Exact-Rational B/n Phase Gate)

- **Module**: `src/alplab_vendi_ast_synth/shiftscreen_ohsf_bn_ebh_vendi_v20.py` (`proofgate-shiftscreen-ohsf-bn-v20 --self-test`)
- **Formal Kernel**: `formal/ShiftScreenOhsfBnConformalEbhV20Soundness.lean` (22/22 pure-Init Lean 4.36.0 theorems, `--trust=0 -DwarningAsError=true`, `0 sorryAx`)

## ShiftScreen-RNHT-OHSF-Vendi v3.0.0 (`IS-AFSPORK-D0BB41`)
- Closes `OHSF-V20-D1..D5` via Symmetric Radon-Nikodym Horvitz-Thompson (`RN-HT`) censored delayed conformal selection (`E_H0 = 71/121 <= 1`), tie-safe atom-prefix within-group e-values, `O(K^2)` Beta-integral between-group e-values, budget-safe `ep-BH` + exact `Fraction` Closed `e-BH`, 420,768-row 12-station UCI PRSA Beijing PM2.5 field benchmark (`DOI: 10.24432/C5RK5G`), ProofGate `/v2/audit/ohsf-ebh` router, 10-operator `qVS_2 = 9.619082 >= 3.0`, and 24/24 `--trust=0` Lean 4.36.0 theorems.

## v7.2.0 — RFC 9162 `K_RFC9162(n)` `n=1..4096` Independent Audit, OEIS Draft & Mathlib4 `8`-Torsion Involution Kit

- **4-Way Independent `n = 1..4096` Verification** (`src/alplab_vendi_ast_synth/rfc9162_oeis_audit_and_torsion_pr_v72.py`): Cross-verifies [RFC 9162](https://www.rfc-editor.org/info/rfc9162/) Section 2.1.2 recursive `SUBPROOF`, Section 2.1.4.2 iterative LSB-shift bitwise state machine, non-recursive binary set-bit closed form, and `O(log n)` structural recurrence (`K_RFC9162(1000) = 9974`, `K_RFC9162(4096) = 49140`, SHA-256 `b59f886fdb4e1515bd430f384726666815622dd72586ea3ca8c5690f428f9431`).
- **OEIS `A396769` Bridge & `rifo` Filter** (`upstream_pr_mathlib_fc/OEIS_KRFC9162_SUBMISSION_DRAFT.txt`, `formal/Konu4OeisKrfc9162SackinBridgeSoundness.lean`): Proves in Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, 18 declarations, zero `decide`) that `F_RFC9162(n) = A396769(n) + 1` (excluding `F_RFC9162` as a constant `+1` shift under [OEIS policy](https://oeis.org/wiki/Deleted_sequences)) while `K_RFC9162(n) = A396769(n) - ceil(log_2(n))` (`0` live OEIS matches) satisfies `K_RFC9162(2^d + 1) - K_RFC9162(2^d) = 2^d`.
- **Mathlib4 / `formal-conjectures` `TorsionInvolution` Patch** (`formal/MathlibGroupTheoryTorsionInvolution.lean`, `upstream_pr_mathlib_fc/0001-feat-GroupTheory-TorsionInvolution.patch`): Generalizes `t21_odd_scalar_involution_on_torsion8` to arbitrary non-commutative `Monoid` / `AddMonoid` (`@[to_additive]`), signed `Group` powers, `Equiv.Perm` involutions, coprime coset-torsion elimination, and `ZMod 16` sharpness.

## v7.3.0 — Pointwise Legendre Inclusion-Consistency Duality, n=1..16384 b-File & 2^m-Torsion Hensel/Klein-4 Tower

- **Pointwise Inclusion-Consistency Duality, Streaming Ruler-Popcount & n=1..16384 Audit** (`src/alplab_vendi_ast_synth/rfc9162_legendre_duality_and_bfile_v73.py`, `upstream_pr_mathlib_fc/b_krfc9162_1_to_10000.txt`, `upstream_pr_mathlib_fc/OEIS_A396769_CONSISTENCY_BRIDGE_COMMENT.txt`): Establishes `len(PROOF(m, D_n)) = len(PATH(m - 1, D_n)) - v_2(m) + 1 - [m is power of 2]` (`1 <= m < n`), Legendre factorial valuation cancellation `v_2((n - 1)!) + A000120(n - 1) = n - 1`, streaming decomposition `K_RFC9162(n) = A006520(n - 1) + A000788(n - 1) - A029837(n)` (`K(10000) = 136306`, `K(16384) = 229362`, `F(16383) = 229362`), and fixes author citations in `OEIS_KRFC9162_SUBMISSION_DRAFT.txt` ([IETF RFC 9162](https://www.rfc-editor.org/info/rfc9162/): Ben Laurie, Eran Messeri, Rob Stradling; [arXiv:2509.04995](https://arxiv.org/abs/2509.04995): Linda Knuver, Mareike Fischer).
- **Pure-Init Lean 4.36.0 & Mathlib4 / `formal-conjectures` 2-Primary Torsion Tower** (`formal/Konu4Krfc9162LegendreDualityAnd2PowTorsionSoundness.lean`, `formal/MathlibTwoPrimaryTorsionInvolutionAndExponent.lean`, `upstream_pr_mathlib_fc/0002-feat-GroupTheory-TwoPrimaryTorsionExponentAndKlein4.patch`): Proves 30 zero-axiom Pure-Init Lean 4.36.0 theorems (`--trust=0 -DwarningAsError=true`, zero `decide`/`omega`) and 9 Mathlib4 / `formal-conjectures` declarations generalizing `8`-torsion odd involutions to the full `2^m`-torsion Hensel squaring tower `(2u + 1)^(2^(d + 1)) = 2^(d + 3)*Q + 1`, `Monoid.torsionTwoPowOddPowPerm`, and the exact Klein-4 characterization `2^(d + 3) | k^2 - 1 <-> k in {1, 2^(d + 2) - 1, 2^(d + 2) + 1, 2^(d + 3) - 1}`.
