"""alplab-vendi-ast-synth v3.2.0: EvoMem-GabaReplay Cross-Episode AST Co-Evolution,
Exact-Rational Hash-Consed DAG EqSat, Leave-One-Out VAS_2 Sybil Gate,
OASIS SARIF v2.1.0 Cloud Run Microservice, and Pure-Init Lean 4.36.0 Soundness Proofs.
"""

__version__ = "3.2.0"

from ._evomem_vas_core_v32 import (
    ExactRatEqSatSplicerV32,
    HashConsedExactRatEGraphV32,
    PureASTBoundedEvaluatorV32,
    ThreadSafeBoundedLRU,
    compute_dual_tier_ast_defuse_sha256_v32,
    konu4_evomem_vas_exactrat_v32_gate_bps,
)
from .evomem_vas_eqsat_v32 import (
    EvoMemGabaReplayBankV32,
    build_exactrat_hybrid_gram_v32,
    compute_leave_one_out_vas_v32,
    evaluate_evomem_vas_dag_request,
    export_evomem_vas_sarif_v210,
    handle_evomem_vas_http,
    main_cli_v32,
    run_evomem_vas_v32_benchmark,
    run_full_v32_verification,
)
from .aws_oss_nov30_v32_bridge import (
    AWS_OSS_PROGRAM_ID,
    CANONICAL_AWS_LOCK80_ALLOCATIONS,
    aws_oss_nov30_v32_release_gate_bps,
    evaluate_aws_oss_nov30_v32_package,
    main_aws_oss_v32_cli,
)

from ._v320_aws_oss_singleton_gate import (
    GATE_SOURCE_V320_PUB,
    konu4_v320_github_publish_aws_oss_gate_bps,
    verify_pure_ast_and_zero_dunder_gate_v320_pub,
)
from .v320_aws_oss_publish_bridge import (
    canonicalize_ast_exactrat_idempotent_v32,
    compute_dual_tier_ast_seal_v32,
    is_hub_publish_safe_relpath,
    reconcile_aws_oss_nov30_lock80_v32,
    scan_opsec_and_kural3_hygiene,
    verify_v320_publish_and_aws_oss_suite,
)
