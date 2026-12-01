"""leakspec-cli: Static AST and dataset leakage auditor."""

from .auditor import (
    EXIT_CLEAN,
    EXIT_INPUT_ERROR,
    EXIT_LEAK,
    IS_ID,
    RULE_METADATA,
    AuditReport,
    Finding,
    InputValidationError,
    audit_all,
    audit_dataset,
    audit_pipeline_ast,
    build_sarif_log,
    compute_simhash64,
    guard_row_index,
    hamming_distance64,
    safe_row_at,
)

__version__ = "0.1.0"

__all__ = [
    "AuditReport",
    "EXIT_CLEAN",
    "EXIT_INPUT_ERROR",
    "EXIT_LEAK",
    "Finding",
    "IS_ID",
    "InputValidationError",
    "RULE_METADATA",
    "__version__",
    "audit_all",
    "audit_dataset",
    "audit_pipeline_ast",
    "build_sarif_log",
    "compute_simhash64",
    "guard_row_index",
    "hamming_distance64",
    "safe_row_at",
]
