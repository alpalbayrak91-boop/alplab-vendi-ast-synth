# AWS-OSS-NOV30-2026 Open-Source Infrastructure & Lock-80 Budget Specification (v3.2.0)

- **Repository**: [alpalbayrak91-boop/alplab-vendi-ast-synth](https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth) (`v3.2.0`, initial `main` commit `476216d8fafd`)
- **License**: OSI-Approved MIT License (`0` external runtime dependencies, independent maintainer, non-VC-funded)
- **Program**: [AWS Cloud Credits for Open Source Projects](https://aws.amazon.com/blogs/opensource/aws-cloud-credits-for-open-source-projects-affirming-our-commitment/) (`awsopensourcecredits@amazon.com`, pre-December freeze cutoff `2026-11-30`)
- **Credit Request & Lock-80 Ceiling**: `1000.00 USD` total promotional credit, `800.00 USD` (`80.00%`) Lock-80 hard ceiling, `798.00 USD` (`66.50 USD/month`) 12-month active workload schedule, `202.00 USD` (`20.20%`) safety reserve, `0.00 USD` personal card overage.
- **Cryptographic JCS Receipt SHA-256**: `a83f870cf7742b879177a9f8abc4c878ed4100677b617dac9e9a343fed6b6d14` (`release_bridge_gate_bps = 5249`)

## 12-Month AWS Graviton & Serverless Verification Budget (`1000.00 USD`)

| AWS Service Tier | Open-Source Verification Role | Monthly Cap (`USD`) | 12-Month Cap (`USD`) | Automated Cost Guardrail |
| :--- | :--- | ---: | ---: | :--- |
| Amazon EC2 Graviton ARM64 (`c7g`/`t4g` Spot) | Pure-Init Lean 4.36.0 (`--trust=0`, `28/28` `0-sorryAx` theorems) & `10,000`-trial AST EqSat PBT CI | `28.00 USD` | `336.00 USD` | IAM `ec2:InstanceType` allowlist + 4h Spot TTL |
| Amazon ECS on AWS Fargate (ARM64) | Stateless `/v1/synth/evomem-vas-dag` OASIS SARIF v2.1.0 & ProofGate DIFC benchmarks | `16.00 USD` | `192.00 USD` | Scale-to-zero ephemeral task mode (`0` idle daemons) |
| Amazon S3 Standard + Lifecycle & RDS PG17 | Reproducible `.olean` proof cache, RFC 6962 Merkle transparency logs & SQL-3VL snapshots | `9.00 USD` | `108.00 USD` | 90-day S3 Lifecycle auto-expiration rule |
| Amazon CloudFront + Route 53 | Public distribution of SARIF v2.1.0 schemas, docs & benchmark corpora | `6.00 USD` | `72.00 USD` | Static cached artifacts only |
| Amazon ECR + AWS CodeBuild + CloudWatch | Multi-arch (`arm64`/`amd64`) Python 3.10--3.14 matrix & 14-day build logs | `7.50 USD` | `90.00 USD` | ECR 5-image cap + 14-day CloudWatch log TTL |
| **Active Lock-80 Workload Schedule (`79.80%`)** | **Within `800.00 USD` (`80.00%`) Lock-80 Ceiling** | **`66.50 USD`** | **`798.00 USD`** | **AWS Budget #1 (`66.50 USD/mo`, `IncludeCredit=false`, `AUTOMATIC` IAM Deny)** |
| **Unallocated Safety Reserve (`20.20%`)** | **Absorbs compilation/egress spikes** | **`16.83 USD`** | **`202.00 USD`** | **AWS Budget #2 (`1.00 USD/mo` net, `IncludeCredit=true`, `AUTOMATIC` IAM Deny)** |
| **Total Promotional Credit Request** | **Zero out-of-pocket card risk (`0.00 USD`)** | **`83.33 USD`** | **`1000.00 USD`** | **2 free action-enabled AWS Budgets (`0.0000 USD/mo` fee)** |
