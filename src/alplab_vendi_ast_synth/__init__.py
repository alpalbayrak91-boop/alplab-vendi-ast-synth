# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v7.3.0: EvoMem-GabaReplay Cross-Episode AST Co-Evolution,
Exact-Rational Hash-Consed DAG EqSat, Leave-One-Out VAS_2 Sybil Gate,
OASIS SARIF v2.1.0 Cloud Run Microservice, and Pure-Init Lean 4.36.0 Soundness Proofs.
"""

__version__ = "7.3.0"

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

from .shiftscreen_ohsf_bn_ebh_vendi_v20 import (
    CausalDelayedOhsfStreamControllerV20,
    CausalDelayedQuarantineQueue,
    ExactRationalBnPhaseAuditorV20,
    konu4_shiftscreen_ohsf_bn_v20_gate_bps,
    lim_theorem6_full_deflated_q,
    run_full_shiftscreen_ohsf_v20_verification,
)

from .shiftscreen_rnht_censored_epbh_vendi_v30 import (
    CausalRnhtOhsfStreamControllerV30,
    ExactRationalRnhtAuditorV30,
    audit_uci_prsa_12station_real_dataset,
    closed_ebh_exact_fraction,
    dispatch_ohsf_rnht_v2_http,
    ignatiadis_budget_safe_ep_bh,
    konu4_shiftscreen_rnht_v30_gate_bps,
    main_shiftscreen_rnht_v30_cli,
    run_full_shiftscreen_rnht_v30_verification,
)

from .vendi_egraph_entropy_pruner import (
    CoupledEGraph,
    ENode,
    cift01_vendi_egraph_prune_gate_bps,
    exact_coupled_dag_cost,
    prune_egraph_naive_topk,
    prune_egraph_vendi_entropy,
    run_cift01_vendi_egraph_benchmark,
)

from .vendi_quadruple_cooccur_hypergraph_pruner import (
    QuadrupleCooccurAuditMetrics,
    build_12cand_multihub_ast_suite,
    compute_quadruple_incidence_duality,
    k4_quadruple_cooccur_vendi_gate_bps,
    prune_ast_candidates_quadruple_cooccur_vendi,
    run_quadruple_cooccur_benchmark,
)

from .rfc9162_legendre_duality_and_bfile_v73 import (
    largest_pow2_lt,
    ceil_log2,
)
from .v730_semver_manifest_parity_auditor import (
    CANONICAL_V730_RELEASE_ASSETS,
    audit_v730_semver_and_release_manifest,
    parse_strict_semver,
)
