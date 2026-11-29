"""alplab-vendi-ast-synth v6.3.1: EvoMem-GabaReplay Cross-Episode AST Co-Evolution,
Exact-Rational Hash-Consed DAG EqSat, Leave-One-Out VAS_2 Sybil Gate, CreativeDC + IaI PEP 654/567 TryStar Isolation,
ProofGate G69 PDG-Vendi+PROVE SARIF CLI & Cloud Run /v1/audit/g69/pdg-prove-sarif Router,
ProofGate G70 v7.1 Scoped CharLex Entailment-Graph/Leverage/Dissent SARIF CLI & Cloud Run /v1/audit/g70 Router,
HapBO-LexGate-AST v1.1 PoolDPP-Schur Operator, and Pure-Init Lean 4.36.0 Soundness Proofs.
"""

from __future__ import annotations

import importlib
from typing import Any

__version__ = "6.3.1"

_LAZY_EXPORTS: dict[str, tuple[str, str]] = {
    # _evomem_vas_core_v32
    "ExactRatEqSatSplicerV32": ("._evomem_vas_core_v32", "ExactRatEqSatSplicerV32"),
    "HashConsedExactRatEGraphV32": ("._evomem_vas_core_v32", "HashConsedExactRatEGraphV32"),
    "PureASTBoundedEvaluatorV32": ("._evomem_vas_core_v32", "PureASTBoundedEvaluatorV32"),
    "ThreadSafeBoundedLRU": ("._evomem_vas_core_v32", "ThreadSafeBoundedLRU"),
    "compute_dual_tier_ast_defuse_sha256_v32": ("._evomem_vas_core_v32", "compute_dual_tier_ast_defuse_sha256_v32"),
    "konu4_evomem_vas_exactrat_v32_gate_bps": ("._evomem_vas_core_v32", "konu4_evomem_vas_exactrat_v32_gate_bps"),
    # evomem_vas_eqsat_v32
    "EvoMemGabaReplayBankV32": (".evomem_vas_eqsat_v32", "EvoMemGabaReplayBankV32"),
    "build_exactrat_hybrid_gram_v32": (".evomem_vas_eqsat_v32", "build_exactrat_hybrid_gram_v32"),
    "compute_leave_one_out_vas_v32": (".evomem_vas_eqsat_v32", "compute_leave_one_out_vas_v32"),
    "evaluate_evomem_vas_dag_request": (".evomem_vas_eqsat_v32", "evaluate_evomem_vas_dag_request"),
    "export_evomem_vas_sarif_v210": (".evomem_vas_eqsat_v32", "export_evomem_vas_sarif_v210"),
    "handle_evomem_vas_http": (".evomem_vas_eqsat_v32", "handle_evomem_vas_http"),
    "main_cli_v32": (".evomem_vas_eqsat_v32", "main_cli_v32"),
    "run_evomem_vas_v32_benchmark": (".evomem_vas_eqsat_v32", "run_evomem_vas_v32_benchmark"),
    "run_full_v32_verification": (".evomem_vas_eqsat_v32", "run_full_v32_verification"),
    # aws_oss_nov30_v32_bridge
    "AWS_OSS_PROGRAM_ID": (".aws_oss_nov30_v32_bridge", "AWS_OSS_PROGRAM_ID"),
    "CANONICAL_AWS_LOCK80_ALLOCATIONS": (".aws_oss_nov30_v32_bridge", "CANONICAL_AWS_LOCK80_ALLOCATIONS"),
    "aws_oss_nov30_v32_release_gate_bps": (".aws_oss_nov30_v32_bridge", "aws_oss_nov30_v32_release_gate_bps"),
    "evaluate_aws_oss_nov30_v32_package": (".aws_oss_nov30_v32_bridge", "evaluate_aws_oss_nov30_v32_package"),
    "main_aws_oss_v32_cli": (".aws_oss_nov30_v32_bridge", "main_aws_oss_v32_cli"),
    # trystar_iai_vendi_synth_v33
    "MODULE_VERSION_TRYSTAR_IAI_V33": (".trystar_iai_vendi_synth_v33", "MODULE_VERSION_TRYSTAR_IAI_V33"),
    "TryStarContextVarAuditorV2": (".trystar_iai_vendi_synth_v33", "TryStarContextVarAuditorV2"),
    "audit_python_trystar_v2": (".trystar_iai_vendi_synth_v33", "audit_python_trystar_v2"),
    "build_creativdc_iai_6operator_pool": (".trystar_iai_vendi_synth_v33", "build_creativdc_iai_6operator_pool"),
    "compute_vendi_metrics": (".trystar_iai_vendi_synth_v33", "compute_vendi_metrics"),
    "konu4_trystar_iai_vendi_gate_bps": (".trystar_iai_vendi_synth_v33", "konu4_trystar_iai_vendi_gate_bps"),
    "run_full_v33_benchmark_and_selftest": (".trystar_iai_vendi_synth_v33", "run_full_v33_benchmark_and_selftest"),
    "select_greedy_quality_vendi_subset": (".trystar_iai_vendi_synth_v33", "select_greedy_quality_vendi_subset"),
    # proofgate_g69_cli_router
    "G69_ADAPTER_VERSION": (".proofgate_g69_cli_router", "ADAPTER_VERSION"),
    "G69_RULE_CATALOG": (".proofgate_g69_cli_router", "G69_RULE_CATALOG"),
    "alpha_rename_python_source": (".proofgate_g69_cli_router", "alpha_rename_python_source"),
    "build_g69_fastapi_router": (".proofgate_g69_cli_router", "build_g69_fastapi_router"),
    "collect_python_corpus_from_dirs": (".proofgate_g69_cli_router", "collect_python_corpus_from_dirs"),
    "compute_g69_collision_free_fingerprint": (".proofgate_g69_cli_router", "compute_g69_collision_free_fingerprint"),
    "export_g69_hardened_sarif_v210": (".proofgate_g69_cli_router", "export_g69_hardened_sarif_v210"),
    "extract_raw_ast_signature": (".proofgate_g69_cli_router", "extract_raw_ast_signature"),
    "handle_g69_ablation_payload": (".proofgate_g69_cli_router", "handle_g69_ablation_payload"),
    "handle_g69_health": (".proofgate_g69_cli_router", "handle_g69_health"),
    "handle_g69_http": (".proofgate_g69_cli_router", "handle_g69_http"),
    "handle_g69_pdg_prove_sarif_payload": (".proofgate_g69_cli_router", "handle_g69_pdg_prove_sarif_payload"),
    "main_g69_cli": (".proofgate_g69_cli_router", "main_g69_cli"),
    "run_raw_ast_vs_pdg_vendi_ablation": (".proofgate_g69_cli_router", "run_raw_ast_vs_pdg_vendi_ablation"),
    "sanitize_g69_sarif_uri": (".proofgate_g69_cli_router", "sanitize_g69_sarif_uri"),
    # proofgate_g70_cli_router
    "G70_ADAPTER_VERSION": (".proofgate_g70_cli_router", "ADAPTER_VERSION"),
    "G70_CORE_VERSION": (".proofgate_g70_cli_router", "G70_CORE_VERSION"),
    "G70_RULE_CATALOG": (".proofgate_g70_cli_router", "G70_RULE_CATALOG"),
    "build_g70_fastapi_router": (".proofgate_g70_cli_router", "build_g70_fastapi_router"),
    "compute_g70_collision_free_fingerprint": (".proofgate_g70_cli_router", "compute_g70_collision_free_fingerprint"),
    "dispatch_g70_v71_get": (".proofgate_g70_cli_router", "dispatch_g70_v71_get"),
    "dispatch_g70_v71_post": (".proofgate_g70_cli_router", "dispatch_g70_v71_post"),
    "export_g70_hardened_sarif_v210": (".proofgate_g70_cli_router", "export_g70_hardened_sarif_v210"),
    "handle_g70_audit_payload": (".proofgate_g70_cli_router", "handle_g70_audit_payload"),
    "handle_g70_eg_payload": (".proofgate_g70_cli_router", "handle_g70_eg_payload"),
    "handle_g70_health": (".proofgate_g70_cli_router", "handle_g70_health"),
    "handle_g70_http": (".proofgate_g70_cli_router", "handle_g70_http"),
    "handle_g70_v71_audit_payload": (".proofgate_g70_cli_router", "handle_g70_v71_audit_payload"),
    "handle_g70_v71_health": (".proofgate_g70_cli_router", "handle_g70_v71_health"),
    "handle_g70_vendi_payload": (".proofgate_g70_cli_router", "handle_g70_vendi_payload"),
    "main_g70_cli": (".proofgate_g70_cli_router", "main_g70_cli"),
    "proofgate_g70_strict_gate_bps": (".proofgate_g70_cli_router", "proofgate_g70_strict_gate_bps"),
    "sanitize_g70_sarif_uri": (".proofgate_g70_cli_router", "sanitize_g70_sarif_uri"),
    "v71_g70_gate_score_bps": (".proofgate_g70_cli_router", "v71_g70_gate_score_bps"),
    # v631_g70_scoped_charlex_eg_vendi_sarif
    "CLI_ENTRYPOINT_G70_V71": (".v631_g70_scoped_charlex_eg_vendi_sarif", "CLI_ENTRYPOINT_G70_V71"),
    "MODULE_VERSION_G70_V71": (".v631_g70_scoped_charlex_eg_vendi_sarif", "MODULE_VERSION_G70_V71"),
    "CandidateFormulaV71": (".v631_g70_scoped_charlex_eg_vendi_sarif", "CandidateFormulaV71"),
    "EntailmentGraphFrontierV71": (".v631_g70_scoped_charlex_eg_vendi_sarif", "EntailmentGraphFrontierV71"),
    "ProofGateG70V71ScopedAuditor": (".v631_g70_scoped_charlex_eg_vendi_sarif", "ProofGateG70V71ScopedAuditor"),
    "benchmark_g70_v71_operator_diversity": (".v631_g70_scoped_charlex_eg_vendi_sarif", "benchmark_g70_v71_operator_diversity"),
    "main_cli_g70_v71": (".v631_g70_scoped_charlex_eg_vendi_sarif", "main_cli_g70_v71"),
    "strip_lean_comments_and_strings_v71": (".v631_g70_scoped_charlex_eg_vendi_sarif", "strip_lean_comments_and_strings_v71"),
    # hapbo_lexgate_ast_operator
    "MODULE_VERSION_HAPBO_LEXGATE": (".hapbo_lexgate_ast_operator", "MODULE_VERSION_HAPBO_LEXGATE"),
    "CanonicalASTNormalizer": (".hapbo_lexgate_ast_operator", "CanonicalASTNormalizer"),
    "compute_qvs_pure": (".hapbo_lexgate_ast_operator", "compute_qvs_pure"),
    "compute_schur_cqvs_pure": (".hapbo_lexgate_ast_operator", "compute_schur_cqvs_pure"),
    "compute_vendi_score_pure": (".hapbo_lexgate_ast_operator", "compute_vendi_score_pure"),
    "hapbo_psl_gate_prior": (".hapbo_lexgate_ast_operator", "hapbo_psl_gate_prior"),
    "konu4_hapbo_lexgate_vendi_ast_gate_bps": (".hapbo_lexgate_ast_operator", "konu4_hapbo_lexgate_vendi_ast_gate_bps"),
    "main_hapbo_lexgate_cli": (".hapbo_lexgate_ast_operator", "main_hapbo_lexgate_cli"),
    "run_hapbo_lexgate_verification": (".hapbo_lexgate_ast_operator", "run_full_verification"),
    "select_pooldpp_schur_archive": (".hapbo_lexgate_ast_operator", "select_pooldpp_schur_archive"),
    "synthesize_iai_ast": (".hapbo_lexgate_ast_operator", "synthesize_iai_ast"),
    "wl_ast_feature_vector": (".hapbo_lexgate_ast_operator", "wl_ast_feature_vector"),
}

__all__ = ["__version__", *sorted(_LAZY_EXPORTS.keys())]


def __getattr__(name: str) -> Any:
    target = _LAZY_EXPORTS.get(name)
    if target is None:
        raise AttributeError(f"module {__name__!r} has no attribute {name!r}")
    mod_name, attr_name = target
    mod = importlib.import_module(mod_name, __name__)
    value = getattr(mod, attr_name)
    globals()[name] = value
    return value
