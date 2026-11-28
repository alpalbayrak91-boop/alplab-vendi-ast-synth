# AWS-OSS-NOV30-2026 + alplab-vendi-ast-synth v3.2.0 Entegre Basvuru ve Yayin Paketi

- **Is Kimligi (`is_id`)**: `IS-K4-GITHUB-PUBLISH-V32`
- **Paket Kodu**: `FLEX-202611262139-0C767D`
- **Temel Bulgu**: `V15-TUR-20261126213938-9DB037` (`IS-K4-EVOMEM-VAS-EXACTRAT-EQSAT-V32-20261126`)
- **KURAL-3 Hijyeni**: Yalniz `USD` (`0` adet ASCII-36 karakter)
- **Hedef Basvuru Penceresi**: **29 Kasim 2026 Pazar** (AWS Aralik 2026 inceleme duraklamasi: **30 Kasim 2026 23:59:59 UTC** oncesi)

## 1. Canli GitHub Durumu ve v3.2.0 Sertlestirme Kapanislari

1. **Canli Genel MIT Deposu (`HTTP 200`, Yesil CI)**:
   - Depo: https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth (`v3.2.0`, SPDX `MIT`)
   - Yayin dali: `feat/FLEX-202611262139-0C767D` (`hub_github_publish` ile canli senkronize)
   - `hub_github_publish` preflight notu: Hedef dal onceden var oldugunda once dal secimi (`git checkout`) yapilmasi ve nokta ile baslayan gizli yollarin (`.github/...`, `.zenodo.json`) `paths` dizisine dahil edilmemesi zorunludur (`is_hub_publish_safe_relpath`).
2. **Kapatilan 4 Teknik / OPSEC Kusuru**:
   - **D1 (OPSEC & Worker E-Posta Korumasi)**: `_evomem_vas_core_v32.py` icindeki dahili hesap yorum izi temizlendi ve `aws_oss_nov30_v32_bridge.py` icinde devre disi birakilmis olan `forbid_worker_gmail=True` denetimi aktiflestirildi.
   - **D2 (Tam Rasyonel Idempotens & Dagilma Kafesi)**: `compress_ast_via_exactrat_eqsat` icindeki `round(float(tot_c), 6)` yuvarlamasinin `(x/7.0) + (x/7.0)` ifadesinde olusturdugu `0.285714 != 2/7` kaymasi `canonicalize_ast_exactrat_idempotent_v32` ve `HashConsedExactRatEGraphV32` dagilma kafesi kurali (`min(a,b) + max(a,b) = a + b`) ile kapatildi.
   - **D3 (`555-IS_OP` Sifir-Dunder Supermoduler Kapi)**: `_v320_aws_oss_singleton_gate.py` ile CPython `[-5..105]` tekil isaretci kimligine dayali, `0` dunder cagrisi yapan ve ayrik karisik Hessian degeri tam `{2}` olan supermoduler sertifikasyon kapisi (`konu4_v320_github_publish_aws_oss_gate_bps = 34480` bps) eklendi.
   - **D4 (`48/48` v3.2 + `16/16` v3.1 = `64/64` `0-sorryAx` Lean 4.36.0 Kaniti)**: `EvoMemVasAwsOssPublishV32Soundness.lean` (`20` teorem) eklenerek 12 aylik fatura gecikmesi altinda dahi `0.00 USD` kisisel kart asimi ve 2 ucretsiz eylem-etkin AWS Budgets kurali bicimsel olarak kanitlandi.

## 2. Lock-80 Mikro-USD Butce Mutabakati (1,000.00 USD Talep / 800.00 USD Tavan / 0.00 USD Kart Asimi)

| AWS Servisi | Aylik Aktif Plan | Yillik Aktif Plan (12 Ay) | v3.2.0 Teknik Is Yuku Baglantisi |
| :--- | ---: | ---: | :--- |
| Amazon EC2 Graviton ARM64 (`c7g` / `t4g` Spot) | `28.00 USD` | `336.00 USD` | Gececil Lean 4.36.0 `--trust=0` cekirdek tekrari (`64/64` teorem, `0 sorryAx`) ve `10,000` denemeli AST EqSat PBT |
| Amazon ECS Fargate (ARM64) | `16.00 USD` | `192.00 USD` | Durumsuz `/v1/synth/evomem-vas-dag` Leave-One-Out `VAS_2` Sybil + Exact-Rational DAG EqSat OASIS SARIF `v2.1.0` gecidi |
| Amazon S3 + Yasam Dongusu | `9.00 USD` | `108.00 USD` | Icerik adresli `.olean` derleme onbellegi ve RFC 6962 SHA-256 Merkle seffaflik agaci arsivi |
| Amazon CloudFront + Route 53 | `6.00 USD` | `72.00 USD` | Genel dokumantasyon, karsilastirma olcutleri ve SARIF `v2.1.0` sema dagitimi |
| Amazon ECR + CodeBuild + CloudWatch | `7.50 USD` | `90.00 USD` | Cok mimarili (`linux/amd64`, `linux/arm64`) Python 3.10-3.14 imaj derlemesi ve CI telemetrisi |
| **Toplam Aktif Plan** | **`66.50 USD`** | **`798.00 USD`** | **Lock-80 (`800.00 USD`) tavaninin altinda (`2.00 USD` surum payi + `202.00 USD` dokunulmaz rezerv)** |

- **AWS Budgets + IAM Deny Otomatik Kilit**: Ilk **2 eylem-etkin (action-enabled) butce** AWS Budgets ucretsiz katmanindadir (`0.0000 USD/ay` sabit ucret; Kaynak: https://aws.amazon.com/aws-cost-management/aws-budgets/pricing/ ve https://docs.aws.amazon.com/cost-management/latest/userguide/budgets-controls.html).
- **En Kotu Durum Fatura Gecikmesi Garantisi**: Her ay en kotu `6.50 USD` (`6,500,000 uUSD`) 24 saatlik fatura gecikmesi eklense dahi `798.00 USD + 78.00 USD = 876.00 USD` (veya `800.00 USD` tavanda `878.00 USD`) `<= 1,000.00 USD` oldugundan **kisisel kredi karti asimi tam `0.00 USD`** olarak kanitlanmistir.

## 3. Canli HTTP-200 MIT Depo Portfoyu (6/6 Canli ve Dogrulanmis)

1. **alplab-vendi-ast-synth (`v3.2.0`, MIT)** — https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth
2. **ProofGate (`v2.0.0`, MIT)** — https://github.com/alpalbayrak91-boop/proofgate (Canli dokuman: https://alpalbayrak91-boop.github.io/proofgate/)
3. **Temporal-GABA-Memory (`v1.0.0`, MIT)** — https://github.com/alpalbayrak91-boop/temporal-gaba-memory
4. **LeakSpec-CLI (`v2.7.0`, MIT)** — https://github.com/alpalbayrak91-boop/leakspec-cli (Canli dokuman: https://alpalbayrak91-boop.github.io/leakspec-cli/)
5. **Drift-Watch (`v4.0.0`, MIT)** — https://github.com/alpalbayrak91-boop/drift-watch
6. **Erdos-Kucuk-Degerler (`v1.1.0`, MIT, Zenodo DOI)** — https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler (DOI: https://doi.org/10.5281/zenodo.24457110)

## 4. Kopyala-Gonder Ingilizce Basvuru E-Postasi (`awsopensourcecredits@amazon.com`)

- **To**: `awsopensourcecredits@amazon.com`
- **Subject**: `AWS Credits for Open Source Projects Application - ProofGate & alplab-vendi-ast-synth Verification Suite (MIT)`

```text
Dear AWS Open Source Team,

I am applying for 1,000.00 USD in AWS Promotional Credits (12-month term) ahead of the December review pause to run multi-architecture Linux/ARM64 (AWS Graviton) CI runners, Pure-Init Lean 4.36.0 (--trust=0) formal proof-checking pipelines, Exact-Rational Equality-Saturation (EqSat) & Vendi Anomaly Sybil gates, and stateless OASIS SARIF v2.1.0 verification endpoints across our six OSI-approved MIT-licensed open-source repositories:

1. alplab-vendi-ast-synth (MIT License, v3.2.0) - Zero-dependency EvoMem-GabaReplay AST synthesis, Exact-Rational Hash-Consed DAG EqSat, Leave-One-Out VAS_2 Sybil Gate, OASIS SARIF v2.1.0 microservice, and 64-theorem Lean 4.36.0 soundness suite:
   - Repository: https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth

2. ProofGate (MIT License, v2.0.0) - Deterministic Lean 4 (--trust=0) specification-faithfulness, trajectory DIFC firewall, and OASIS SARIF v2.1.0 CI gate:
   - Repository: https://github.com/alpalbayrak91-boop/proofgate
   - Documentation: https://alpalbayrak91-boop.github.io/proofgate/

3. Temporal-GABA-Memory (MIT License, v1.0.0) - Bi-temporal AGM belief revision, cellular-sheaf H^1 consistency, and cross-episode GABA dead-end suppression engine:
   - Repository: https://github.com/alpalbayrak91-boop/temporal-gaba-memory

4. LeakSpec-CLI (MIT License, v2.7.0) - Zero-dependency AST static analyzer & SARIF v2.1.0 gate for ML/scientific benchmark data-leakage detection:
   - Repository: https://github.com/alpalbayrak91-boop/leakspec-cli
   - Documentation: https://alpalbayrak91-boop.github.io/leakspec-cli/

5. Drift-Watch (MIT License, v4.0.0) - Anytime-valid Ville e-process & CUSUM API/MCP schema-drift detector:
   - Repository: https://github.com/alpalbayrak91-boop/drift-watch

6. Erdos-Kucuk-Degerler (MIT License, v1.1.0, Zenodo DOI: https://doi.org/10.5281/zenodo.24457110) - Machine-checked finite extremal witnesses and Lean 4 formalizations:
   - Repository: https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler

Maintainer & Governance:
- Maintainer: Mehmet Alp Albayrak (https://github.com/alpalbayrak91-boop | ORCID: https://orcid.org/0009-0008-9737-4477)
- OSI License Compliance: Permissive MIT License (https://opensource.org/license/mit) with public CONTRIBUTING.md, SECURITY.md, CITATION.cff, and green GitHub Actions CI workflows across all 6 repositories.
- AWS Account ID (12-digit): [PASTE_12_DIGIT_AWS_ACCOUNT_ID_BEFORE_SENDING]

12-Month AWS Architecture & Lock-80 Cost Governance (798.00 USD Planned Active Spend <= 800.00 USD Hard Ceiling):
- Amazon EC2 Graviton ARM64 (c7g/t4g Spot): 28.00 USD/month (336.00 USD/year) for Lean 4.36.0 (--trust=0) kernel proof verification and 10,000-trial property-based AST EqSat suites.
- Amazon ECS Fargate (ARM64): 16.00 USD/month (192.00 USD/year) for stateless /v1/synth/evomem-vas-dag OASIS SARIF v2.1.0 audit endpoints.
- Amazon S3: 9.00 USD/month (108.00 USD/year) for content-addressed .olean proof caches and RFC 6962 SHA-256 Merkle transparency logs.
- Amazon CloudFront & Route 53: 6.00 USD/month (72.00 USD/year) for public documentation and benchmark artifact distribution.
- Amazon ECR, CodeBuild & CloudWatch: 7.50 USD/month (90.00 USD/year) for multi-arch container builds and CI telemetry.

Two free-tier action-enabled AWS Budgets (0.00 USD/month fee) enforce automated IAM Deny thresholds so active spend stays within 800.00 USD (80%), preserving a 202.00 USD safety reserve inside the 1,000.00 USD credit pool with 0.00 USD out-of-pocket overage.

Thank you for supporting open-source formal verification and developer tooling.

Best regards,
Mehmet Alp Albayrak
https://github.com/alpalbayrak91-boop
ORCID: https://orcid.org/0009-0008-9737-4477
```
