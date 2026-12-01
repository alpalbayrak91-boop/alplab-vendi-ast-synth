"""TasteTwin sensory twin and Vendi diversity recommendation package."""

from __future__ import annotations

from .engine import (
    EU1169_ALLERGENS,
    IS_ID,
    MAX_ALLERGEN_MASK,
    MenuItem,
    SlateRecommendation,
    UserRequest,
    ValidationError,
    cosine_similarity,
    decode_allergen_mask,
    parse_user_request,
    passes_allergen_gate,
    recommend_slate,
    run_recommendation,
    schur_hadamard_kernel_matrix,
    validate_allergen_mask,
    vendi_score_q1,
    vendi_score_q2,
)

__version__ = "1.0.0"

__all__ = [
    "EU1169_ALLERGENS",
    "IS_ID",
    "MAX_ALLERGEN_MASK",
    "MenuItem",
    "SlateRecommendation",
    "UserRequest",
    "ValidationError",
    "__version__",
    "cosine_similarity",
    "decode_allergen_mask",
    "parse_user_request",
    "passes_allergen_gate",
    "recommend_slate",
    "run_recommendation",
    "schur_hadamard_kernel_matrix",
    "validate_allergen_mask",
    "vendi_score_q1",
    "vendi_score_q2",
]
