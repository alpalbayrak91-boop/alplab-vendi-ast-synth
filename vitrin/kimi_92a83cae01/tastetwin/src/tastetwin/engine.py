"""Core engine for TasteTwin: EU-1169 allergen gate, USD budget filter, and Schur-Hadamard Vendi slate selector."""

from __future__ import annotations

from dataclasses import dataclass, field
import math
import re
from typing import Any, Mapping, Sequence

IS_ID = "IS-KONU4-TASTETWIN-VENDI-ALLERGEN-20261201"

EU1169_ALLERGENS: tuple[str, ...] = (
    "gluten",
    "crustaceans",
    "eggs",
    "fish",
    "peanuts",
    "soybeans",
    "milk",
    "nuts",
    "celery",
    "mustard",
    "sesame",
    "sulphites",
    "lupin",
    "molluscs",
)

ALLERGEN_BIT_COUNT = 14
MAX_ALLERGEN_MASK = (1 << ALLERGEN_BIT_COUNT) - 1
IDENTIFIER_RE = re.compile(r"\A[A-Za-z0-9_.-]{1,64}\Z")


class ValidationError(ValueError):
    """Raised when input payload or mathematical preconditions violate the schema."""


@dataclass(frozen=True)
class MenuItem:
    """Candidate dish representation with sensory profile, 14-bit EU-1169 mask, and USD price."""

    item_id: str
    name: str
    sensory_vector: tuple[float, ...]
    allergen_mask: int
    price_usd: float
    texture_vector: tuple[float, ...] = field(default_factory=lambda: (1.0,))
    cuisine: str = "general"


@dataclass(frozen=True)
class UserRequest:
    """User sensory twin request, safety constraints, and slate configuration."""

    user_id: str
    sensory_vector: tuple[float, ...]
    allergen_mask: int
    max_budget_usd: float
    slate_size: int
    candidates: tuple[MenuItem, ...]
    diversity_weight: float = 0.45
    incumbent_ids: tuple[str, ...] = ()


@dataclass(frozen=True)
class SlateRecommendation:
    """Structured output containing the recommended slate, baseline comparison, Vendi lift, and safety audit."""

    is_id: str
    user_id: str
    recommended_slate: tuple[dict[str, Any], ...]
    baseline_slate: tuple[dict[str, Any], ...]
    vendi_q1: float
    vendi_q2: float
    baseline_vendi_q1: float
    baseline_vendi_q2: float
    vendi_q1_lift: float
    vendi_q2_lift: float
    mean_twin_score: float
    baseline_mean_twin_score: float
    safety_audit: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "is_id": self.is_id,
            "user_id": self.user_id,
            "recommended_slate": list(self.recommended_slate),
            "baseline_slate": list(self.baseline_slate),
            "metrics": {
                "slate_size": len(self.recommended_slate),
                "vendi_q1": round(self.vendi_q1, 6),
                "vendi_q2": round(self.vendi_q2, 6),
                "baseline_vendi_q1": round(self.baseline_vendi_q1, 6),
                "baseline_vendi_q2": round(self.baseline_vendi_q2, 6),
                "vendi_q1_lift": round(self.vendi_q1_lift, 6),
                "vendi_q2_lift": round(self.vendi_q2_lift, 6),
                "mean_twin_score": round(self.mean_twin_score, 6),
                "baseline_mean_twin_score": round(self.baseline_mean_twin_score, 6),
            },
            "safety_audit": self.safety_audit,
        }


def _validate_clean_text(value: Any, field_name: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ValidationError(f"Field '{field_name}' must be a non-empty string.")
    if chr(36) in value:
        raise ValidationError(f"Field '{field_name}' contains forbidden chr(36); use USD.")
    for ch in value:
        if 0xD800 <= ord(ch) <= 0xDFFF:
            raise ValidationError(f"Field '{field_name}' contains lone UTF-16 surrogate.")
    return value


def _validate_identifier(value: Any, field_name: str) -> str:
    if not isinstance(value, str) or not IDENTIFIER_RE.match(value):
        raise ValidationError(
            f"Invalid identifier in '{field_name}': expected 1..64 ASCII [A-Za-z0-9_.-] characters."
        )
    return value


def _validate_number(value: Any, field_name: str) -> float:
    if isinstance(value, bool) or not isinstance(value, (int, float)):
        raise ValidationError(f"Field '{field_name}' must be a finite number.")
    as_float = float(value)
    if not math.isfinite(as_float):
        raise ValidationError(f"Field '{field_name}' must be finite.")
    return as_float


def _validate_vector(value: Any, field_name: str) -> tuple[float, ...]:
    if not isinstance(value, (list, tuple)) or len(value) == 0:
        raise ValidationError(f"Field '{field_name}' must be a non-empty numeric vector.")
    vec = tuple(_validate_number(v, field_name) for v in value)
    norm_sq = sum(x * x for x in vec)
    if norm_sq <= 1e-18:
        raise ValidationError(f"Field '{field_name}' must have non-zero Euclidean norm.")
    return vec


def validate_allergen_mask(mask: Any, field_name: str = "allergen_mask") -> int:
    """Validate that a bitmask is an integer strictly inside the 14-bit EU-1169 range [0, 16383]."""
    if isinstance(mask, bool) or not isinstance(mask, int):
        raise ValidationError(f"Field '{field_name}' must be an integer bitmask.")
    if mask < 0 or mask > MAX_ALLERGEN_MASK:
        raise ValidationError(
            f"Field '{field_name}'={mask} out of 14-bit EU-1169 bounds [0, {MAX_ALLERGEN_MASK}]."
        )
    return mask


def decode_allergen_mask(mask: int) -> list[str]:
    """Decode active 14-bit EU-1169 allergen flags into human-readable names."""
    validated = validate_allergen_mask(mask)
    return [
        EU1169_ALLERGENS[bit]
        for bit in range(ALLERGEN_BIT_COUNT)
        if (validated & (1 << bit)) != 0
    ]


def passes_allergen_gate(allergen_mask: int, candidate_mask: int) -> bool:
    """Zero-tolerance 14-bit EU-1169 allergen gate: passes iff (allergen_mask & candidate_mask) == 0."""
    u_mask = validate_allergen_mask(allergen_mask, "allergen_mask")
    c_mask = validate_allergen_mask(candidate_mask, "candidate_mask")
    return (u_mask & c_mask) == 0


def cosine_similarity(vec_a: Sequence[float], vec_b: Sequence[float]) -> float:
    """Compute L2-normalized cosine twin similarity between two equal-dimension sensory vectors."""
    a = _validate_vector(list(vec_a), "vec_a")
    b = _validate_vector(list(vec_b), "vec_b")
    if len(a) != len(b):
        raise ValidationError(
            f"Vector dimension mismatch: len(vec_a)={len(a)} vs len(vec_b)={len(b)}."
        )
    dot = sum(x * y for x, y in zip(a, b))
    norm_a = math.sqrt(sum(x * x for x in a))
    norm_b = math.sqrt(sum(y * y for y in b))
    raw = dot / (norm_a * norm_b)
    return max(-1.0, min(1.0, raw))


def schur_hadamard_kernel_matrix(items: Sequence[MenuItem]) -> list[list[float]]:
    """Construct PSD unit-diagonal Schur-Hadamard similarity kernel K = G_sensory o G_texture."""
    m = len(items)
    if m == 0:
        return []
    sensory_dim = len(items[0].sensory_vector)
    texture_dim = len(items[0].texture_vector)
    for item in items:
        if len(item.sensory_vector) != sensory_dim:
            raise ValidationError("Inconsistent sensory_vector dimensions across items.")
        if len(item.texture_vector) != texture_dim:
            raise ValidationError("Inconsistent texture_vector dimensions across items.")

    kernel: list[list[float]] = [[0.0] * m for _ in range(m)]
    for i in range(m):
        kernel[i][i] = 1.0
        for j in range(i + 1, m):
            g_sensory = cosine_similarity(items[i].sensory_vector, items[j].sensory_vector)
            g_texture = cosine_similarity(items[i].texture_vector, items[j].texture_vector)
            k_ij = max(-1.0, min(1.0, g_sensory * g_texture))
            kernel[i][j] = k_ij
            kernel[j][i] = k_ij
    return kernel


def _validate_kernel_matrix(kernel_matrix: Sequence[Sequence[float]]) -> list[list[float]]:
    m = len(kernel_matrix)
    if m == 0:
        return []
    mat: list[list[float]] = []
    for i, row in enumerate(kernel_matrix):
        if len(row) != m:
            raise ValidationError("Kernel matrix must be square.")
        float_row = [_validate_number(v, f"kernel[{i}]") for v in row]
        mat.append(float_row)
    for i in range(m):
        if abs(mat[i][i] - 1.0) > 1e-6:
            raise ValidationError(f"Kernel diagonal entry K[{i}][{i}] must equal 1.0.")
        for j in range(i + 1, m):
            if abs(mat[i][j] - mat[j][i]) > 1e-6:
                raise ValidationError("Kernel matrix must be symmetric.")
    return mat


def _jacobi_symmetric_eigenvalues(matrix: list[list[float]], max_sweeps: int = 100) -> list[float]:
    """Compute eigenvalues of a real symmetric matrix using cyclic max-pivot Jacobi rotations."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [matrix[0][0]]

    a = [row[:] for row in matrix]
    for _ in range(max_sweeps * n * n):
        max_val = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                cand = abs(a[i][j])
                if cand > max_val:
                    max_val = cand
                    p, q = i, j
        if max_val < 1e-13:
            break

        app = a[p][p]
        aqq = a[q][q]
        apq = a[p][q]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            tau = (aqq - app) / (2.0 * apq)
            t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
            theta = math.atan(t)

        c = math.cos(theta)
        s = math.sin(theta)

        for k in range(n):
            if k != p and k != q:
                akp = a[k][p]
                akq = a[k][q]
                a[k][p] = c * akp - s * akq
                a[p][k] = a[k][p]
                a[k][q] = s * akp + c * akq
                a[q][k] = a[k][q]

        a[p][p] = c * c * app - 2.0 * s * c * apq + s * s * aqq
        a[q][q] = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p][q] = 0.0
        a[q][p] = 0.0

    return [a[i][i] for i in range(n)]


def vendi_score_q1(kernel_matrix: Sequence[Sequence[float]]) -> float:
    """Order-1 Vendi diversity score via von Neumann / Shannon eigenvalue entropy of K / m."""
    mat = _validate_kernel_matrix(kernel_matrix)
    m = len(mat)
    if m == 0:
        return 0.0
    if m == 1:
        return 1.0

    scaled = [[val / m for val in row] for row in mat]
    raw_eigs = _jacobi_symmetric_eigenvalues(scaled)
    for eig in raw_eigs:
        if eig < -1e-6:
            raise ValidationError(f"Kernel matrix is not positive semidefinite (min eig={eig:.6g}).")

    clipped = [max(0.0, eig) for eig in raw_eigs]
    total = sum(clipped)
    if total <= 0.0:
        raise ValidationError("Normalized kernel trace must be positive.")
    probs = [eig / total for eig in clipped if eig > 1e-15]
    entropy = -sum(p * math.log(p) for p in probs)
    return max(1.0, min(float(m), math.exp(entropy)))


def vendi_score_q2(kernel_matrix: Sequence[Sequence[float]]) -> float:
    """Order-2 collision Vendi diversity score: 1 / tr((K / m)^2) = m^2 / ||K||_F^2."""
    mat = _validate_kernel_matrix(kernel_matrix)
    m = len(mat)
    if m == 0:
        return 0.0
    if m == 1:
        return 1.0

    frob_sq = sum(val * val for row in mat for val in row)
    if frob_sq <= 0.0:
        raise ValidationError("Frobenius norm of kernel matrix must be positive.")
    score = (m * m) / frob_sq
    return max(1.0, min(float(m), score))


def _serialize_item(item: MenuItem, twin_score: float, role: str) -> dict[str, Any]:
    return {
        "item_id": item.item_id,
        "name": item.name,
        "cuisine": item.cuisine,
        "price_usd": round(item.price_usd, 2),
        "allergen_mask": item.allergen_mask,
        "allergens": decode_allergen_mask(item.allergen_mask),
        "twin_score": round(twin_score, 6),
        "selection_role": role,
    }


def recommend_slate(request: UserRequest) -> SlateRecommendation:
    """Run safety filtering, USD budget filtering, and greedy Incumbent-as-Ingredient Vendi selection."""
    _validate_identifier(request.user_id, "user.user_id")
    _validate_vector(request.sensory_vector, "user.sensory_vector")
    validate_allergen_mask(request.allergen_mask, "user.allergen_mask")
    max_budget = _validate_number(request.max_budget_usd, "user.max_budget_usd")
    if max_budget <= 0.0:
        raise ValidationError("max_budget_usd must be a positive finite USD amount.")
    if isinstance(request.slate_size, bool) or not isinstance(request.slate_size, int) or request.slate_size < 1:
        raise ValidationError("slate_size must be an integer >= 1.")
    div_w = _validate_number(request.diversity_weight, "user.diversity_weight")
    if not (0.0 <= div_w <= 1.0):
        raise ValidationError("diversity_weight must lie in [0.0, 1.0].")
    if len(request.candidates) == 0:
        raise ValidationError("candidates list must be non-empty.")

    user_dim = len(request.sensory_vector)
    expected_tex_dim = len(request.candidates[0].texture_vector)
    seen_ids: set[str] = set()

    allergen_rejected: list[dict[str, Any]] = []
    budget_rejected: list[dict[str, Any]] = []
    eligible: list[MenuItem] = []

    for item in request.candidates:
        _validate_identifier(item.item_id, "candidate.item_id")
        _validate_clean_text(item.name, "candidate.name")
        _validate_clean_text(item.cuisine, "candidate.cuisine")
        _validate_vector(item.sensory_vector, f"candidate[{item.item_id}].sensory_vector")
        _validate_vector(item.texture_vector, f"candidate[{item.item_id}].texture_vector")
        if item.item_id in seen_ids:
            raise ValidationError(f"Duplicate candidate item_id '{item.item_id}'.")
        seen_ids.add(item.item_id)

        if len(item.sensory_vector) != user_dim:
            raise ValidationError(
                f"Candidate '{item.item_id}' sensory_vector dimension {len(item.sensory_vector)} != user dimension {user_dim}."
            )
        if len(item.texture_vector) != expected_tex_dim:
            raise ValidationError(
                f"Candidate '{item.item_id}' texture_vector dimension mismatch."
            )
        cand_price = _validate_number(item.price_usd, f"candidate[{item.item_id}].price_usd")
        if cand_price < 0.0:
            raise ValidationError(f"Candidate '{item.item_id}' price_usd must be >= 0.")

        if not passes_allergen_gate(request.allergen_mask, item.allergen_mask):
            overlap = request.allergen_mask & item.allergen_mask
            allergen_rejected.append(
                {
                    "item_id": item.item_id,
                    "name": item.name,
                    "candidate_mask": item.allergen_mask,
                    "overlap_mask": overlap,
                    "conflicting_allergens": decode_allergen_mask(overlap),
                }
            )
            continue

        if item.price_usd > request.max_budget_usd:
            budget_rejected.append(
                {
                    "item_id": item.item_id,
                    "name": item.name,
                    "price_usd": round(item.price_usd, 2),
                    "max_budget_usd": round(request.max_budget_usd, 2),
                }
            )
            continue

        eligible.append(item)

    eligible_by_id = {item.item_id: item for item in eligible}
    for inc_id in request.incumbent_ids:
        if inc_id not in seen_ids:
            raise ValidationError(f"Incumbent item_id '{inc_id}' does not exist in candidates.")
        if inc_id not in eligible_by_id:
            raise ValidationError(
                f"Incumbent item_id '{inc_id}' failed 14-bit allergen safety gate or USD budget limit."
            )

    twin_scores: dict[str, float] = {
        item.item_id: cosine_similarity(request.sensory_vector, item.sensory_vector)
        for item in eligible
    }

    ranked_eligible = sorted(
        eligible,
        key=lambda x: (-twin_scores[x.item_id], x.price_usd, x.item_id),
    )
    target_k = min(request.slate_size, len(ranked_eligible))

    baseline_items = ranked_eligible[:target_k]
    if target_k == 0:
        safety_audit = {
            "user_allergen_mask": request.allergen_mask,
            "user_allergens": decode_allergen_mask(request.allergen_mask),
            "max_budget_usd": round(request.max_budget_usd, 2),
            "total_candidates": len(request.candidates),
            "eligible_count": 0,
            "allergen_rejected_count": len(allergen_rejected),
            "budget_rejected_count": len(budget_rejected),
            "allergen_rejected": allergen_rejected,
            "budget_rejected": budget_rejected,
            "allergen_zero_leakage_verified": True,
            "budget_compliance_verified": True,
        }
        return SlateRecommendation(
            is_id=IS_ID,
            user_id=request.user_id,
            recommended_slate=(),
            baseline_slate=(),
            vendi_q1=0.0,
            vendi_q2=0.0,
            baseline_vendi_q1=0.0,
            baseline_vendi_q2=0.0,
            vendi_q1_lift=0.0,
            vendi_q2_lift=0.0,
            mean_twin_score=0.0,
            baseline_mean_twin_score=0.0,
            safety_audit=safety_audit,
        )

    selected: list[MenuItem] = []
    selected_roles: dict[str, str] = {}
    selected_ids: set[str] = set()

    for inc_id in request.incumbent_ids[:target_k]:
        if inc_id not in selected_ids:
            inc_item = eligible_by_id[inc_id]
            selected.append(inc_item)
            selected_ids.add(inc_id)
            selected_roles[inc_id] = "incumbent_seed"

    if not selected:
        anchor = ranked_eligible[0]
        selected.append(anchor)
        selected_ids.add(anchor.item_id)
        selected_roles[anchor.item_id] = "incumbent_anchor"

    w = request.diversity_weight
    while len(selected) < target_k:
        best_candidate: MenuItem | None = None
        best_key: tuple[float, float, float, str] | None = None

        for cand in ranked_eligible:
            if cand.item_id in selected_ids:
                continue
            trial = selected + [cand]
            k_trial = schur_hadamard_kernel_matrix(trial)
            vq2_norm = vendi_score_q2(k_trial) / len(trial)
            mean_twin = sum(twin_scores[it.item_id] for it in trial) / len(trial)
            utility = (1.0 - w) * mean_twin + w * vq2_norm
            cand_key = (
                round(utility, 12),
                round(twin_scores[cand.item_id], 12),
                -cand.price_usd,
                cand.item_id,
            )
            if best_key is None or (
                cand_key[:3] > best_key[:3]
                or (cand_key[:3] == best_key[:3] and cand.item_id < best_key[3])
            ):
                best_key = cand_key
                best_candidate = cand

        if best_candidate is None:
            break
        selected.append(best_candidate)
        selected_ids.add(best_candidate.item_id)
        selected_roles[best_candidate.item_id] = "vendi_complement"

    for item in selected:
        if (request.allergen_mask & item.allergen_mask) != 0:
            raise AssertionError("Zero-leakage invariant violated.")
        if item.price_usd > request.max_budget_usd:
            raise AssertionError("Budget upper bound invariant violated.")

    k_sel = schur_hadamard_kernel_matrix(selected)
    k_base = schur_hadamard_kernel_matrix(baseline_items)

    vq1 = vendi_score_q1(k_sel)
    vq2 = vendi_score_q2(k_sel)
    base_vq1 = vendi_score_q1(k_base)
    base_vq2 = vendi_score_q2(k_base)

    mean_twin_sel = sum(twin_scores[it.item_id] for it in selected) / len(selected)
    mean_twin_base = sum(twin_scores[it.item_id] for it in baseline_items) / len(baseline_items)

    safety_audit = {
        "user_allergen_mask": request.allergen_mask,
        "user_allergens": decode_allergen_mask(request.allergen_mask),
        "max_budget_usd": round(request.max_budget_usd, 2),
        "total_candidates": len(request.candidates),
        "eligible_count": len(eligible),
        "allergen_rejected_count": len(allergen_rejected),
        "budget_rejected_count": len(budget_rejected),
        "allergen_rejected": allergen_rejected,
        "budget_rejected": budget_rejected,
        "allergen_zero_leakage_verified": True,
        "budget_compliance_verified": True,
    }

    return SlateRecommendation(
        is_id=IS_ID,
        user_id=request.user_id,
        recommended_slate=tuple(
            _serialize_item(it, twin_scores[it.item_id], selected_roles[it.item_id])
            for it in selected
        ),
        baseline_slate=tuple(
            _serialize_item(it, twin_scores[it.item_id], "baseline_top_cosine")
            for it in baseline_items
        ),
        vendi_q1=vq1,
        vendi_q2=vq2,
        baseline_vendi_q1=base_vq1,
        baseline_vendi_q2=base_vq2,
        vendi_q1_lift=vq1 - base_vq1,
        vendi_q2_lift=vq2 - base_vq2,
        mean_twin_score=mean_twin_sel,
        baseline_mean_twin_score=mean_twin_base,
        safety_audit=safety_audit,
    )


def parse_user_request(payload: Mapping[str, Any]) -> UserRequest:
    """Validate and parse raw JSON dictionary into a typed UserRequest."""
    if not isinstance(payload, Mapping):
        raise ValidationError("Top-level input must be a JSON object.")

    required_top = ("user_id", "sensory_vector", "allergen_mask", "max_budget_usd", "slate_size", "candidates")
    missing = [key for key in required_top if key not in payload]
    if missing:
        raise ValidationError(f"Missing required input field(s): {', '.join(missing)}.")

    user_id = _validate_identifier(payload["user_id"], "user_id")
    sensory_vec = _validate_vector(payload["sensory_vector"], "sensory_vector")
    allergen_mask = validate_allergen_mask(payload["allergen_mask"], "allergen_mask")
    max_budget_usd = _validate_number(payload["max_budget_usd"], "max_budget_usd")
    if max_budget_usd <= 0.0:
        raise ValidationError("Field 'max_budget_usd' must be strictly positive.")

    slate_size = payload["slate_size"]
    if isinstance(slate_size, bool) or not isinstance(slate_size, int) or slate_size < 1:
        raise ValidationError("Field 'slate_size' must be an integer >= 1.")

    diversity_weight = 0.45
    if "diversity_weight" in payload:
        diversity_weight = _validate_number(payload["diversity_weight"], "diversity_weight")
        if not (0.0 <= diversity_weight <= 1.0):
            raise ValidationError("Field 'diversity_weight' must lie in [0.0, 1.0].")

    incumbent_ids: tuple[str, ...] = ()
    if "incumbent_ids" in payload:
        raw_inc = payload["incumbent_ids"]
        if not isinstance(raw_inc, list):
            raise ValidationError("Field 'incumbent_ids' must be a list of item identifiers.")
        incumbent_ids = tuple(_validate_identifier(v, "incumbent_ids") for v in raw_inc)

    raw_candidates = payload["candidates"]
    if not isinstance(raw_candidates, list) or len(raw_candidates) == 0:
        raise ValidationError("Field 'candidates' must be a non-empty list of candidate dishes.")

    parsed_candidates: list[MenuItem] = []
    for idx, raw_item in enumerate(raw_candidates):
        if not isinstance(raw_item, Mapping):
            raise ValidationError(f"Candidate at index {idx} must be a JSON object.")
        req_item = ("item_id", "name", "sensory_vector", "allergen_mask", "price_usd")
        missing_item = [k for k in req_item if k not in raw_item]
        if missing_item:
            raise ValidationError(
                f"Candidate at index {idx} missing required field(s): {', '.join(missing_item)}."
            )
        item_id = _validate_identifier(raw_item["item_id"], f"candidates[{idx}].item_id")
        name = raw_item["name"]
        if not isinstance(name, str) or not name.strip():
            raise ValidationError(f"Candidate '{item_id}' must have a non-empty string 'name'.")
        item_vec = _validate_vector(raw_item["sensory_vector"], f"candidates[{idx}].sensory_vector")
        if len(item_vec) != len(sensory_vec):
            raise ValidationError(
                f"Candidate '{item_id}' sensory_vector length {len(item_vec)} != user sensory_vector length {len(sensory_vec)}."
            )
        item_mask = validate_allergen_mask(raw_item["allergen_mask"], f"candidates[{idx}].allergen_mask")
        price_usd = _validate_number(raw_item["price_usd"], f"candidates[{idx}].price_usd")
        if price_usd < 0.0:
            raise ValidationError(f"Candidate '{item_id}' price_usd cannot be negative.")

        if "texture_vector" in raw_item:
            tex_vec = _validate_vector(raw_item["texture_vector"], f"candidates[{idx}].texture_vector")
        else:
            tex_vec = (1.0,)

        cuisine = raw_item.get("cuisine", "general")
        if not isinstance(cuisine, str) or not cuisine.strip():
            raise ValidationError(f"Candidate '{item_id}' cuisine must be a non-empty string.")

        parsed_candidates.append(
            MenuItem(
                item_id=item_id,
                name=name.strip(),
                sensory_vector=item_vec,
                allergen_mask=item_mask,
                price_usd=price_usd,
                texture_vector=tex_vec,
                cuisine=cuisine.strip(),
            )
        )

    return UserRequest(
        user_id=user_id,
        sensory_vector=sensory_vec,
        allergen_mask=allergen_mask,
        max_budget_usd=max_budget_usd,
        slate_size=slate_size,
        candidates=tuple(parsed_candidates),
        diversity_weight=diversity_weight,
        incumbent_ids=incumbent_ids,
    )


def run_recommendation(payload: Mapping[str, Any]) -> dict[str, Any]:
    """Validate payload, execute TasteTwin slate selection, and return JSON-serializable report."""
    req = parse_user_request(payload)
    result = recommend_slate(req)
    return result.to_dict()
