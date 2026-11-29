"""alplab-vendi-ast-synth v3.4.0: StatClaim Protocol Proof Obligations,
Scale-Invariant Trace-Normalized True-LOO VAS_2, GapScore Diversity Guidance,
Boolean Kleene + Chained-Compare ExactRat Hash-Consed DAG EqSat, OASIS SARIF v2.1.0,
and Pure-Init Lean 4.36.0 Soundness Proofs.
"""

from __future__ import annotations
import importlib
from typing import Any

__version__ = "3.4.0"

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    "ExactRatEqSatSplicerV32": ("._evomem_vas_core_v32", "ExactRatEqSatSplicerV32"),
    "HashConsedExactRatEGraphV32": ("._evomem_vas_core_v32", "HashConsedExactRatEGraphV32"),
    "PureASTBoundedEvaluatorV32": ("._evomem_vas_core_v32", "PureASTBoundedEvaluatorV32"),
    "ThreadSafeBoundedLRU": ("._evomem_vas_core_v32", "ThreadSafeBoundedLRU"),
    "compute_dual_tier_ast_defuse_sha256_v32": ("._evomem_vas_core_v32", "compute_dual_tier_ast_defuse_sha256_v32"),
    "konu4_evomem_vas_exactrat_v32_gate_bps": ("._evomem_vas_core_v32", "konu4_evomem_vas_exactrat_v32_gate_bps"),
    "EvoMemGabaReplayBankV32": (".evomem_vas_eqsat_v32", "EvoMemGabaReplayBankV32"),
    "build_exactrat_hybrid_gram_v32": (".evomem_vas_eqsat_v32", "build_exactrat_hybrid_gram_v32"),
    "compute_leave_one_out_vas_v32": (".evomem_vas_eqsat_v32", "compute_leave_one_out_vas_v32"),
    "evaluate_evomem_vas_dag_request": (".evomem_vas_eqsat_v32", "evaluate_evomem_vas_dag_request"),
    "export_evomem_vas_sarif_v210": (".evomem_vas_eqsat_v32", "export_evomem_vas_sarif_v210"),
    "handle_evomem_vas_http": (".evomem_vas_eqsat_v32", "handle_evomem_vas_http"),
    "main_cli_v32": (".evomem_vas_eqsat_v32", "main_cli_v32"),
    "run_evomem_vas_v32_benchmark": (".evomem_vas_eqsat_v32", "run_evomem_vas_v32_benchmark"),
    "run_full_v32_verification": (".evomem_vas_eqsat_v32", "run_full_v32_verification"),
    "AWS_OSS_PROGRAM_ID": (".aws_oss_nov30_v32_bridge", "AWS_OSS_PROGRAM_ID"),
    "CANONICAL_AWS_LOCK80_ALLOCATIONS": (".aws_oss_nov30_v32_bridge", "CANONICAL_AWS_LOCK80_ALLOCATIONS"),
    "aws_oss_nov30_v32_release_gate_bps": (".aws_oss_nov30_v32_bridge", "aws_oss_nov30_v32_release_gate_bps"),
    "evaluate_aws_oss_nov30_v32_package": (".aws_oss_nov30_v32_bridge", "evaluate_aws_oss_nov30_v32_package"),
    "main_aws_oss_v32_cli": (".aws_oss_nov30_v32_bridge", "main_aws_oss_v32_cli"),
    "ExactRatEqSatSplicerV34": (".statclaim_trueloovas_eqsat_v34", "ExactRatEqSatSplicerV34"),
    "HashConsedExactRatEGraphV34": (".statclaim_trueloovas_eqsat_v34", "HashConsedExactRatEGraphV34"),
    "ProofObligationV34": (".statclaim_trueloovas_eqsat_v34", "ProofObligationV34"),
    "PureASTBoundedEvaluatorV34": (".statclaim_trueloovas_eqsat_v34", "PureASTBoundedEvaluatorV34"),
    "StatClaimV34CloudRunHandler": (".statclaim_trueloovas_eqsat_v34", "StatClaimV34CloudRunHandler"),
    "ThreadSafeBoundedLRUV34": (".statclaim_trueloovas_eqsat_v34", "ThreadSafeBoundedLRUV34"),
    "assert_kural3_clean_v34": (".statclaim_trueloovas_eqsat_v34", "assert_kural3_clean_v34"),
    "check_candidate_ast_safety_v34": (".statclaim_trueloovas_eqsat_v34", "check_candidate_ast_safety_v34"),
    "compile_pure_veron_fn_v34": (".statclaim_trueloovas_eqsat_v34", "compile_pure_veron_fn_v34"),
    "compile_statclaim_certificate_v34": (".statclaim_trueloovas_eqsat_v34", "compile_statclaim_certificate_v34"),
    "compute_gap_scores_v34": (".statclaim_trueloovas_eqsat_v34", "compute_gap_scores_v34"),
    "compute_task_dict_digest_v34": (".statclaim_trueloovas_eqsat_v34", "compute_task_dict_digest_v34"),
    "compute_trace_normalized_vendi_v34": (".statclaim_trueloovas_eqsat_v34", "compute_trace_normalized_vendi_v34"),
    "compute_true_loo_vas_v34": (".statclaim_trueloovas_eqsat_v34", "compute_true_loo_vas_v34"),
    "evaluate_ast_pure_v34": (".statclaim_trueloovas_eqsat_v34", "evaluate_ast_pure_v34"),
    "evaluate_statclaim_vas_dag_request_v34": (".statclaim_trueloovas_eqsat_v34", "evaluate_statclaim_vas_dag_request_v34"),
    "exactrat_hash_and_wl_v34": (".statclaim_trueloovas_eqsat_v34", "exactrat_hash_and_wl_v34"),
    "export_statclaim_sarif_v210": (".statclaim_trueloovas_eqsat_v34", "export_statclaim_sarif_v210"),
    "generate_veron_corridor_tasks_v34": (".statclaim_trueloovas_eqsat_v34", "generate_veron_corridor_tasks_v34"),
    "handle_statclaim_v34_http": (".statclaim_trueloovas_eqsat_v34", "handle_statclaim_v34_http"),
    "jcs_canonical_bytes_v34": (".statclaim_trueloovas_eqsat_v34", "jcs_canonical_bytes_v34"),
    "jcs_domain_sha256_hex_v34": (".statclaim_trueloovas_eqsat_v34", "jcs_domain_sha256_hex_v34"),
    "konu4_statclaim_trueloovas_v34_gate_bps": (".statclaim_trueloovas_eqsat_v34", "konu4_statclaim_trueloovas_v34_gate_bps"),
    "main_cli_v34": (".statclaim_trueloovas_eqsat_v34", "main_cli_v34"),
    "normalize_sarif_uri_v34": (".statclaim_trueloovas_eqsat_v34", "normalize_sarif_uri_v34"),
    "rfc6962_merkle_root_hex_v34": (".statclaim_trueloovas_eqsat_v34", "rfc6962_merkle_root_hex_v34"),
    "run_full_v34_verification": (".statclaim_trueloovas_eqsat_v34", "run_full_v34_verification"),
    "verify_six_v32_defect_closures_v34": (".statclaim_trueloovas_eqsat_v34", "verify_six_v32_defect_closures_v34"),
}

__all__ = ["__version__", *sorted(_LAZY_EXPORTS.keys())]

def __getattr__(name: str) -> Any:
    target = _LAZY_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    mod = importlib.import_module(target[0], __name__)
    val = getattr(mod, target[1])
    globals()[name] = val
    return val
