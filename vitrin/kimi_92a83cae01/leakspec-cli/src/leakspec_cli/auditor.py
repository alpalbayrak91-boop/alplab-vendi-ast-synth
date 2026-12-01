"""Core leakage auditing rules for leakspec-cli (standard library only)."""

from __future__ import annotations

import ast
import hashlib
import json
import math
import re
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any, Mapping, Sequence

IS_ID = "IS-KONU4-LEAKSPEC-CLI-AST-TEMPORAL-20261201"
TOOL_NAME = "leakspec-cli"
TOOL_VERSION = "0.1.0"

EXIT_CLEAN = 0
EXIT_LEAK = 2
EXIT_INPUT_ERROR = 3

STATUS_CLEAN = "CLEAN"
STATUS_LEAK = "LEAK_DETECTED"
STATUS_INPUT_ERROR = "INPUT_ERROR"

RULE_SPLIT = "LS-SPLIT-001"
RULE_TIME = "LS-TIME-001"
RULE_TARGET = "LS-TARGET-001"
RULE_AST = "LS-AST-001"

RULE_METADATA: dict[str, dict[str, str]] = {
    RULE_SPLIT: {
        "name": "TrainTestSplitAndSimHashLeakage",
        "shortDescription": "Train/test record ID overlap or 64-bit SimHash near-duplicate leakage.",
    },
    RULE_TIME: {
        "name": "TemporalMonotonicityAndEmbargoViolation",
        "shortDescription": "Split timestamp non-monotonicity or embargo gap violation.",
    },
    RULE_TARGET: {
        "name": "DirectTargetFeatureLeakage",
        "shortDescription": "Feature column duplicates or deterministically leaks the target column.",
    },
    RULE_AST: {
        "name": "PreSplitFitTransformAstLeakage",
        "shortDescription": "fit or fit_transform called before train_test_split or on non-train data.",
    },
}

_TEST_VAR_PATTERN = re.compile(r"\A(?:.*_test|test_.*|.*_val|val_.*)\Z", re.IGNORECASE)
_TRAIN_VAR_PATTERN = re.compile(r"\A(?:.*_train|train_.*)\Z", re.IGNORECASE)
_FIT_METHODS = frozenset({"fit", "fit_transform"})


class InputValidationError(Exception):
    """Raised when CLI arguments, input files, or schemas are invalid."""


@dataclass(frozen=True)
class Finding:
    """Single rule violation detected during audit."""

    rule_id: str
    severity: str
    message: str
    location: str
    line: int | None = None
    details: dict[str, Any] = field(default_factory=dict)

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class AuditReport:
    """Structured output report for a leakspec-cli audit run."""

    is_id: str
    tool: str
    version: str
    status: str
    exit_code: int
    dataset_path: str
    pipeline_path: str | None
    embargo_sec: int
    violated_rules: list[str]
    finding_count: int
    findings: list[Finding]
    summary: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "is_id": self.is_id,
            "tool": self.tool,
            "version": self.version,
            "status": self.status,
            "exit_code": self.exit_code,
            "dataset_path": self.dataset_path,
            "pipeline_path": self.pipeline_path,
            "embargo_sec": self.embargo_sec,
            "violated_rules": list(self.violated_rules),
            "finding_count": self.finding_count,
            "findings": [f.to_dict() for f in self.findings],
            "summary": self.summary,
        }


def guard_row_index(index: Any, length: int) -> int:
    """Reject boolean and negative/out-of-range indices explicitly."""
    if isinstance(length, bool) or not isinstance(length, int) or length < 0:
        raise ValueError(f"Invalid sequence length: {length!r}")
    if isinstance(index, bool):
        raise ValueError("Boolean row index is forbidden by temporal index guard.")
    if not isinstance(index, int):
        raise ValueError(f"Row index must be int, got {type(index).__name__}.")
    if index < 0 or index >= length:
        raise IndexError(f"Row index {index} out of valid non-negative range [0, {length}).")
    return index


def safe_row_at(rows: Sequence[Mapping[str, Any]], index: Any) -> Mapping[str, Any]:
    """Access sequence element safely using guard_row_index."""
    checked = guard_row_index(index, len(rows))
    return rows[checked]


def _is_real_number(value: Any) -> bool:
    """Return True iff value is int or float (excluding bool) and finite."""
    if isinstance(value, bool):
        return False
    if isinstance(value, (int, float)):
        return math.isfinite(float(value))
    return False


def _hash64(token: str) -> int:
    digest = hashlib.blake2b(token.encode("utf-8"), digest_size=8).digest()
    return int.from_bytes(digest, byteorder="big", signed=False)


def _feature_tokens(features: Mapping[str, Any]) -> list[tuple[str, int]]:
    """Convert feature mapping into weighted canonical tokens for 64-bit SimHash."""
    tokens: list[tuple[str, int]] = []
    for key in sorted(features.keys()):
        val = features[key]
        if isinstance(val, bool):
            tokens.append((f"{key}:bool={int(val)}", 2))
        elif isinstance(val, int):
            tokens.append((f"{key}:int={val}", 2))
        elif isinstance(val, float):
            if math.isfinite(val):
                tokens.append((f"{key}:q2={val:.2f}", 2))
                tokens.append((f"{key}:q4={val:.4f}", 1))
            else:
                tokens.append((f"{key}:nonfinite", 2))
        elif isinstance(val, str):
            norm = " ".join(val.strip().lower().split())
            tokens.append((f"{key}:str={norm}", 2))
            if len(norm) >= 6:
                for pos in range(len(norm) - 2):
                    tokens.append((f"{key}:sh3={norm[pos:pos + 3]}", 1))
        else:
            tokens.append((f"{key}:repr={ json.dumps(val, sort_keys=True) }", 2))
    return tokens


def compute_simhash64(features: Mapping[str, Any]) -> int:
    """Compute a deterministic 64-bit SimHash fingerprint for a feature dictionary."""
    weights = [0] * 64
    for token, weight in _feature_tokens(features):
        hval = _hash64(token)
        for bit in range(64):
            if (hval >> bit) & 1:
                weights[bit] += weight
            else:
                weights[bit] -= weight
    fingerprint = 0
    for bit in range(64):
        if weights[bit] >= 0:
            fingerprint |= 1 << bit
    return fingerprint


def hamming_distance64(a: int, b: int) -> int:
    """Compute Hamming distance between two 64-bit integers."""
    return ((a ^ b) & ((1 << 64) - 1)).bit_count()


def _check_json_strings_clean(obj: Any, ctx: str = "dataset") -> None:
    if isinstance(obj, str):
        if chr(36) in obj:
            raise InputValidationError(f"Forbidden chr(36) in {ctx}; use USD.")
        for ch in obj:
            if 0xD800 <= ord(ch) <= 0xDFFF:
                raise InputValidationError(f"Invalid lone UTF-16 surrogate in {ctx}.")
    elif isinstance(obj, list):
        for i, item in enumerate(obj):
            _check_json_strings_clean(item, f"{ctx}[{i}]")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            _check_json_strings_clean(k, f"{ctx}.key")
            _check_json_strings_clean(v, f"{ctx}.{k}")


def _validate_and_load_dataset(dataset_path: Path) -> dict[str, Any]:
    if not dataset_path.exists():
        raise InputValidationError(f"Dataset file does not exist: {dataset_path}")
    if not dataset_path.is_file():
        raise InputValidationError(f"Dataset path is not a regular file: {dataset_path}")
    try:
        raw_text = dataset_path.read_text(encoding="utf-8")
    except OSError as exc:
        raise InputValidationError(f"Cannot read dataset file {dataset_path}: {exc}") from exc
    except UnicodeDecodeError as exc:
        raise InputValidationError(f"Dataset file {dataset_path} is not valid UTF-8: {exc}") from exc

    try:
        payload = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        raise InputValidationError(
            f"Malformed JSON in dataset file {dataset_path} (line {exc.lineno}, col {exc.colno}): {exc.msg}"
        ) from exc

    if not isinstance(payload, dict):
        raise InputValidationError("Dataset root JSON value must be an object.")
    _check_json_strings_clean(payload, "dataset")

    for split_key in ("train", "test"):
        if split_key not in payload:
            raise InputValidationError(f"Dataset schema missing required '{split_key}' array.")
        split_val = payload[split_key]
        if not isinstance(split_val, list) or len(split_val) == 0:
            raise InputValidationError(f"Dataset '{split_key}' must be a non-empty list of record objects.")

    id_field = payload.get("id_field", "id")
    ts_field = payload.get("timestamp_field", "timestamp")
    target_field = payload.get("target_field", "target")
    for field_label, field_name in (
        ("id_field", id_field),
        ("timestamp_field", ts_field),
        ("target_field", target_field),
    ):
        if not isinstance(field_name, str) or not field_name.strip():
            raise InputValidationError(f"Schema '{field_label}' must be a non-empty string.")

    reserved = {id_field, ts_field, target_field}
    explicit_features = payload.get("feature_fields")
    if explicit_features is not None:
        if (
            not isinstance(explicit_features, list)
            or len(explicit_features) == 0
            or not all(isinstance(col, str) and col.strip() and col not in reserved for col in explicit_features)
        ):
            raise InputValidationError(
                "Schema 'feature_fields' must be a non-empty list of valid feature column names."
            )
        feature_fields = list(explicit_features)
    else:
        first_row = payload["train"][0]
        if not isinstance(first_row, dict):
            raise InputValidationError("Each record in 'train' must be a JSON object.")
        feature_fields = sorted(k for k in first_row.keys() if k not in reserved)
        if not feature_fields:
            raise InputValidationError(
                "Dataset records must include at least one feature column besides id, timestamp, and target."
            )

    expected_keys = reserved | set(feature_fields)
    for split_key in ("train", "test"):
        rows = payload[split_key]
        for idx in range(len(rows)):
            row = safe_row_at(rows, idx)
            if not isinstance(row, dict):
                raise InputValidationError(f"Record {split_key}[{idx}] must be a JSON object.")
            missing = sorted(expected_keys - set(row.keys()))
            if missing:
                raise InputValidationError(
                    f"Record {split_key}[{idx}] is missing required field(s): {', '.join(missing)}"
                )
            rec_id = row[id_field]
            if isinstance(rec_id, bool) or not isinstance(rec_id, (str, int)) or (
                isinstance(rec_id, str) and not rec_id.strip()
            ):
                raise InputValidationError(
                    f"Record {split_key}[{idx}] field '{id_field}' must be a non-empty string or non-bool integer."
                )
            ts_val = row[ts_field]
            if not _is_real_number(ts_val) or float(ts_val) < 0.0:
                raise InputValidationError(
                    f"Record {split_key}[{idx}] field '{ts_field}' must be a non-negative finite number (non-bool)."
                )
            target_val = row[target_field]
            if target_val is None or not isinstance(target_val, (bool, int, float, str)):
                raise InputValidationError(
                    f"Record {split_key}[{idx}] field '{target_field}' must be a scalar (bool, int, float, or str)."
                )
            if isinstance(target_val, float) and not math.isfinite(target_val):
                raise InputValidationError(
                    f"Record {split_key}[{idx}] field '{target_field}' must be finite."
                )

    simhash_threshold = payload.get("simhash_max_distance", 3)
    if isinstance(simhash_threshold, bool) or not isinstance(simhash_threshold, int) or not (0 <= simhash_threshold <= 16):
        raise InputValidationError("Schema 'simhash_max_distance' must be an integer in [0, 16].")

    return {
        "train": payload["train"],
        "test": payload["test"],
        "id_field": id_field,
        "ts_field": ts_field,
        "target_field": target_field,
        "feature_fields": feature_fields,
        "simhash_max_distance": simhash_threshold,
    }


def _check_split_leakage(
    spec: Mapping[str, Any],
    dataset_label: str,
) -> list[Finding]:
    """LS-SPLIT-001: Exact train/test ID overlap and 64-bit SimHash near-duplicate detection."""
    findings: list[Finding] = []
    train_rows: Sequence[Mapping[str, Any]] = spec["train"]
    test_rows: Sequence[Mapping[str, Any]] = spec["test"]
    id_field: str = spec["id_field"]
    feature_fields: list[str] = spec["feature_fields"]
    max_dist: int = spec["simhash_max_distance"]

    train_id_map: dict[tuple[str, Any], list[int]] = {}
    for idx in range(len(train_rows)):
        row = safe_row_at(train_rows, idx)
        key = (type(row[id_field]).__name__, row[id_field])
        train_id_map.setdefault(key, []).append(idx)

    overlapping_ids: list[Any] = []
    overlapping_keys: set[tuple[str, Any]] = set()
    for idx in range(len(test_rows)):
        row = safe_row_at(test_rows, idx)
        key = (type(row[id_field]).__name__, row[id_field])
        if key in train_id_map and key not in overlapping_keys:
            overlapping_keys.add(key)
            overlapping_ids.append(row[id_field])

    if overlapping_ids:
        findings.append(
            Finding(
                rule_id=RULE_SPLIT,
                severity="error",
                message=(
                    f"Exact train/test record ID intersection detected for {len(overlapping_ids)} ID(s): "
                    f"{overlapping_ids}"
                ),
                location=dataset_label,
                details={
                    "kind": "id_intersection",
                    "overlapping_ids": overlapping_ids,
                },
            )
        )

    train_hashes: list[tuple[int, Any, int]] = []
    for idx in range(len(train_rows)):
        row = safe_row_at(train_rows, idx)
        feats = {col: row[col] for col in feature_fields}
        train_hashes.append((idx, row[id_field], compute_simhash64(feats)))

    near_dup_pairs: list[dict[str, Any]] = []
    for t_idx in range(len(test_rows)):
        t_row = safe_row_at(test_rows, t_idx)
        t_id = t_row[id_field]
        t_feats = {col: t_row[col] for col in feature_fields}
        t_hash = compute_simhash64(t_feats)
        for tr_idx, tr_id, tr_hash in train_hashes:
            if type(tr_id) is type(t_id) and tr_id == t_id:
                continue
            dist = hamming_distance64(tr_hash, t_hash)
            if dist <= max_dist:
                near_dup_pairs.append(
                    {
                        "train_index": tr_idx,
                        "train_id": tr_id,
                        "test_index": t_idx,
                        "test_id": t_id,
                        "hamming_distance": dist,
                        "train_simhash_hex": f"0x{tr_hash:016x}",
                        "test_simhash_hex": f"0x{t_hash:016x}",
                    }
                )

    if near_dup_pairs:
        first_pair = near_dup_pairs[0]
        findings.append(
            Finding(
                rule_id=RULE_SPLIT,
                severity="error",
                message=(
                    f"64-bit SimHash near-duplicate leakage across train/test ({len(near_dup_pairs)} pair(s), "
                    f"e.g. train_id={first_pair['train_id']!r} vs test_id={first_pair['test_id']!r}, "
                    f"hamming_distance={first_pair['hamming_distance']} <= {max_dist})."
                ),
                location=dataset_label,
                details={
                    "kind": "simhash_near_duplicate",
                    "max_hamming_distance": max_dist,
                    "pairs": near_dup_pairs,
                },
            )
        )

    return findings


def _check_temporal_leakage(
    spec: Mapping[str, Any],
    embargo_sec: int,
    dataset_label: str,
) -> list[Finding]:
    """LS-TIME-001: Within-split timestamp monotonicity and embargo gap check."""
    if isinstance(embargo_sec, bool) or not isinstance(embargo_sec, int) or embargo_sec < 0:
        raise InputValidationError(f"embargo_sec must be a non-negative integer (non-bool), got {embargo_sec!r}.")

    findings: list[Finding] = []
    ts_field: str = spec["ts_field"]
    id_field: str = spec["id_field"]

    split_timestamps: dict[str, list[float]] = {"train": [], "test": []}
    for split_name in ("train", "test"):
        rows: Sequence[Mapping[str, Any]] = spec[split_name]
        for idx in range(len(rows)):
            row = safe_row_at(rows, idx)
            split_timestamps[split_name].append(float(row[ts_field]))
            if idx > 0:
                prev_row = safe_row_at(rows, idx - 1)
                prev_ts = float(prev_row[ts_field])
                curr_ts = float(row[ts_field])
                if curr_ts < prev_ts:
                    findings.append(
                        Finding(
                            rule_id=RULE_TIME,
                            severity="error",
                            message=(
                                f"Non-monotonic timestamp in '{split_name}' split at indices {idx - 1}->{idx} "
                                f"(id={prev_row[id_field]!r} ts={prev_ts} > id={row[id_field]!r} ts={curr_ts})."
                            ),
                            location=dataset_label,
                            details={
                                "kind": "monotonicity_violation",
                                "split": split_name,
                                "prev_index": idx - 1,
                                "curr_index": idx,
                                "prev_id": prev_row[id_field],
                                "curr_id": row[id_field],
                                "prev_timestamp": prev_ts,
                                "curr_timestamp": curr_ts,
                            },
                        )
                    )

    max_train_ts = max(split_timestamps["train"])
    min_test_ts = min(split_timestamps["test"])
    observed_gap = min_test_ts - max_train_ts
    if observed_gap < float(embargo_sec):
        findings.append(
            Finding(
                rule_id=RULE_TIME,
                severity="error",
                message=(
                    f"Temporal embargo gap violated: min_test_ts ({min_test_ts}) - max_train_ts ({max_train_ts}) "
                    f"= {observed_gap}s < required embargo_sec ({embargo_sec}s)."
                ),
                location=dataset_label,
                details={
                    "kind": "embargo_violation",
                    "max_train_ts": max_train_ts,
                    "min_test_ts": min_test_ts,
                    "observed_gap_sec": observed_gap,
                    "required_embargo_sec": embargo_sec,
                },
            )
        )

    return findings


def _pearson_abs_r(xs: Sequence[float], ys: Sequence[float]) -> float | None:
    if len(xs) != len(ys) or len(xs) < 2:
        return None
    n = float(len(xs))
    mean_x = math.fsum(xs) / n
    mean_y = math.fsum(ys) / n
    dx = [x - mean_x for x in xs]
    dy = [y - mean_y for y in ys]
    var_x = math.fsum(v * v for v in dx)
    var_y = math.fsum(v * v for v in dy)
    if var_x <= 1e-15 or var_y <= 1e-15:
        return None
    cov = math.fsum(a * b for a, b in zip(dx, dy))
    return min(1.0, abs(cov / math.sqrt(var_x * var_y)))


def _as_numeric_target_or_feature(values: Sequence[Any]) -> list[float] | None:
    converted: list[float] = []
    for val in values:
        if isinstance(val, bool):
            converted.append(1.0 if val else 0.0)
        elif _is_real_number(val):
            converted.append(float(val))
        else:
            return None
    return converted


def _check_target_leakage(
    spec: Mapping[str, Any],
    dataset_label: str,
) -> list[Finding]:
    """LS-TARGET-001: Direct target copy, categorical label bijection, or |r| >= 0.9999."""
    findings: list[Finding] = []
    all_rows: list[Mapping[str, Any]] = list(spec["train"]) + list(spec["test"])
    target_field: str = spec["target_field"]
    feature_fields: list[str] = spec["feature_fields"]

    if len(all_rows) < 2:
        return findings

    target_vals = [safe_row_at(all_rows, i)[target_field] for i in range(len(all_rows))]
    numeric_target = _as_numeric_target_or_feature(target_vals)
    distinct_targets = {(type(v).__name__, v) for v in target_vals}

    for col in feature_fields:
        col_vals = [safe_row_at(all_rows, i)[col] for i in range(len(all_rows))]

        if all(type(a) is type(b) and a == b for a, b in zip(col_vals, target_vals)):
            findings.append(
                Finding(
                    rule_id=RULE_TARGET,
                    severity="error",
                    message=f"Feature column '{col}' is an exact copy of target column '{target_field}'.",
                    location=dataset_label,
                    details={"feature": col, "kind": "exact_target_copy", "abs_pearson_r": 1.0},
                )
            )
            continue

        numeric_col = _as_numeric_target_or_feature(col_vals)
        if numeric_col is not None and numeric_target is not None:
            abs_r = _pearson_abs_r(numeric_col, numeric_target)
            if abs_r is not None and abs_r >= 0.9999:
                findings.append(
                    Finding(
                        rule_id=RULE_TARGET,
                        severity="error",
                        message=(
                            f"Feature column '{col}' exhibits near-unit correlation with '{target_field}' "
                            f"(abs_pearson_r={abs_r:.6f} >= 0.9999)."
                        ),
                        location=dataset_label,
                        details={"feature": col, "kind": "perfect_correlation", "abs_pearson_r": round(abs_r, 6)},
                    )
                )
                continue

        if all(isinstance(v, str) for v in col_vals) and len(distinct_targets) >= 2:
            mapping: dict[str, tuple[str, Any]] = {}
            deterministic = True
            for f_val, t_val in zip(col_vals, target_vals):
                t_key = (type(t_val).__name__, t_val)
                if f_val in mapping and mapping[f_val] != t_key:
                    deterministic = False
                    break
                mapping[f_val] = t_key
            if deterministic and len(mapping) == len(distinct_targets):
                findings.append(
                    Finding(
                        rule_id=RULE_TARGET,
                        severity="error",
                        message=(
                            f"Categorical feature column '{col}' has a deterministic 1-to-1 bijection "
                            f"with target '{target_field}'."
                        ),
                        location=dataset_label,
                        details={"feature": col, "kind": "categorical_target_bijection"},
                    )
                )

    return findings


def _callee_name(func_node: ast.AST) -> str | None:
    if isinstance(func_node, ast.Name):
        return func_node.id
    if isinstance(func_node, ast.Attribute):
        return func_node.attr
    return None


def _iter_scope_nodes(statements: Sequence[ast.stmt]) -> list[ast.AST]:
    """Collect AST nodes inside a single lexical scope without descending into nested defs/classes."""
    collected: list[ast.AST] = []
    stack: list[ast.AST] = [
        stmt
        for stmt in reversed(statements)
        if not isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
    ]
    while stack:
        node = stack.pop()
        collected.append(node)
        for child in reversed(list(ast.iter_child_nodes(node))):
            if isinstance(child, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                continue
            stack.append(child)
    return collected


def _extract_target_names(target: ast.AST) -> list[str]:
    if isinstance(target, (ast.Tuple, ast.List)):
        names: list[str] = []
        for elt in target.elts:
            names.extend(_extract_target_names(elt))
        return names
    if isinstance(target, ast.Name):
        return [target.id]
    return []


def _root_arg_name(expr: ast.AST) -> str | None:
    cur = expr
    while True:
        if isinstance(cur, ast.Name):
            return cur.id
        if isinstance(cur, (ast.Attribute, ast.Subscript)):
            cur = cur.value
        elif isinstance(cur, ast.Call) and isinstance(cur.func, ast.Attribute):
            cur = cur.func.value
        else:
            return None


def _analyze_scope_statements(
    statements: Sequence[ast.stmt],
    scope_name: str,
    pipeline_label: str,
    module_has_split: bool,
    param_names: frozenset[str] = frozenset(),
    inherited_split_line: int | None = None,
    inherited_full_vars: frozenset[str] = frozenset(),
    inherited_train_vars: frozenset[str] = frozenset(),
    inherited_test_vars: frozenset[str] = frozenset(),
) -> list[Finding]:
    findings: list[Finding] = []
    nodes = _iter_scope_nodes(statements)

    split_calls: list[ast.Call] = []
    full_data_vars: set[str] = set(inherited_full_vars)
    test_split_vars: set[str] = set(inherited_test_vars) | {p for p in param_names if _TEST_VAR_PATTERN.match(p)}
    train_split_vars: set[str] = set(inherited_train_vars) | {p for p in param_names if _TRAIN_VAR_PATTERN.match(p)}

    for node in nodes:
        if isinstance(node, ast.Assign) and isinstance(node.value, ast.Call):
            if _callee_name(node.value.func) == "train_test_split":
                for tgt in node.targets:
                    unpacked = _extract_target_names(tgt)
                    for pos, var_name in enumerate(unpacked):
                        if pos % 2 == 0:
                            train_split_vars.add(var_name)
                        else:
                            test_split_vars.add(var_name)
        if isinstance(node, ast.Call) and _callee_name(node.func) == "train_test_split":
            split_calls.append(node)
            for arg in node.args:
                root_nm = _root_arg_name(arg)
                if root_nm is not None:
                    full_data_vars.add(root_nm)

    local_split_line = min((c.lineno for c in split_calls), default=None)
    first_split_line = local_split_line if local_split_line is not None else inherited_split_line

    fit_calls: list[tuple[ast.Call, str]] = []
    for node in nodes:
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            if isinstance(node.func.value, ast.Name) and node.func.value.id in ("self", "cls"):
                continue
            if node.func.attr in _FIT_METHODS:
                fit_calls.append((node, node.func.attr))
    fit_calls.sort(key=lambda item: (item[0].lineno, item[0].col_offset))

    for call_node, method_name in fit_calls:
        first_arg_name = _root_arg_name(call_node.args[0]) if call_node.args else None

        if first_split_line is not None and call_node.lineno < first_split_line:
            findings.append(
                Finding(
                    rule_id=RULE_AST,
                    severity="error",
                    message=(
                        f"AST scope '{scope_name}': '{method_name}' called at line {call_node.lineno} "
                        f"before 'train_test_split' at line {first_split_line} (pre-split preprocessing leakage)."
                    ),
                    location=pipeline_label,
                    line=call_node.lineno,
                    details={
                        "kind": "fit_before_train_test_split",
                        "scope": scope_name,
                        "method": method_name,
                        "fit_line": call_node.lineno,
                        "split_line": first_split_line,
                        "argument": first_arg_name,
                    },
                )
            )
            continue

        if first_arg_name is not None and (
            first_arg_name in test_split_vars or _TEST_VAR_PATTERN.match(first_arg_name)
        ):
            findings.append(
                Finding(
                    rule_id=RULE_AST,
                    severity="error",
                    message=(
                        f"AST scope '{scope_name}': '{method_name}' called on test/validation split variable "
                        f"'{first_arg_name}' at line {call_node.lineno}."
                    ),
                    location=pipeline_label,
                    line=call_node.lineno,
                    details={
                        "kind": "fit_on_test_split",
                        "scope": scope_name,
                        "method": method_name,
                        "fit_line": call_node.lineno,
                        "argument": first_arg_name,
                    },
                )
            )
            continue

        if (
            first_split_line is not None
            and first_arg_name is not None
            and first_arg_name in full_data_vars
            and first_arg_name not in train_split_vars
        ):
            findings.append(
                Finding(
                    rule_id=RULE_AST,
                    severity="error",
                    message=(
                        f"AST scope '{scope_name}': '{method_name}' called on unsplit full-dataset variable "
                        f"'{first_arg_name}' at line {call_node.lineno}."
                    ),
                    location=pipeline_label,
                    line=call_node.lineno,
                    details={
                        "kind": "fit_on_unsplit_dataset",
                        "scope": scope_name,
                        "method": method_name,
                        "fit_line": call_node.lineno,
                        "argument": first_arg_name,
                    },
                )
            )
            continue

        if not module_has_split and first_split_line is None:
            if first_arg_name not in train_split_vars:
                findings.append(
                    Finding(
                        rule_id=RULE_AST,
                        severity="error",
                        message=(
                            f"AST scope '{scope_name}': '{method_name}' called at line {call_node.lineno} "
                            f"in pipeline without any 'train_test_split' guard."
                        ),
                        location=pipeline_label,
                        line=call_node.lineno,
                        details={
                            "kind": "fit_without_train_test_split",
                            "scope": scope_name,
                            "method": method_name,
                            "fit_line": call_node.lineno,
                            "argument": first_arg_name,
                        },
                    )
                )

    nested_funcs = [
        stmt for stmt in statements if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef))
    ]
    nested_funcs.sort(key=lambda fn: fn.lineno)
    for fn_node in nested_funcs:
        params = frozenset(arg.arg for arg in fn_node.args.args + fn_node.args.kwonlyargs)
        findings.extend(
            _analyze_scope_statements(
                fn_node.body,
                scope_name=fn_node.name if scope_name == "<module>" else f"{scope_name}.{fn_node.name}",
                pipeline_label=pipeline_label,
                module_has_split=module_has_split,
                param_names=params,
                inherited_split_line=first_split_line,
                inherited_full_vars=frozenset(full_data_vars),
                inherited_train_vars=frozenset(train_split_vars - params),
                inherited_test_vars=frozenset(test_split_vars - params),
            )
        )

    return findings


def audit_pipeline_ast(pipeline_path: Path, display_path: str | None = None) -> list[Finding]:
    """LS-AST-001: Static AST analysis of a Python ML preprocessing/training pipeline."""
    if not pipeline_path.exists():
        raise InputValidationError(f"Pipeline script does not exist: {pipeline_path}")
    if not pipeline_path.is_file():
        raise InputValidationError(f"Pipeline path is not a regular file: {pipeline_path}")

    try:
        source = pipeline_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise InputValidationError(f"Cannot read pipeline script {pipeline_path}: {exc}") from exc

    label = display_path or str(pipeline_path)
    try:
        tree = ast.parse(source, filename=label)
    except SyntaxError as exc:
        raise InputValidationError(
            f"Python syntax error in pipeline script {label} (line {exc.lineno}): {exc.msg}"
        ) from exc

    module_has_split = any(
        isinstance(node, ast.Call) and _callee_name(node.func) == "train_test_split"
        for node in ast.walk(tree)
    )

    return _analyze_scope_statements(
        tree.body,
        scope_name="<module>",
        pipeline_label=label,
        module_has_split=module_has_split,
    )


def audit_dataset(
    dataset_path: Path,
    embargo_sec: int = 0,
    display_path: str | None = None,
) -> list[Finding]:
    """Run LS-SPLIT-001, LS-TIME-001, and LS-TARGET-001 against a dataset JSON file."""
    label = display_path or str(dataset_path)
    spec = _validate_and_load_dataset(dataset_path)
    findings: list[Finding] = []
    findings.extend(_check_split_leakage(spec, dataset_label=label))
    findings.extend(_check_temporal_leakage(spec, embargo_sec=embargo_sec, dataset_label=label))
    findings.extend(_check_target_leakage(spec, dataset_label=label))
    return findings


def audit_all(
    dataset_path: Path | str,
    pipeline_path: Path | str | None = None,
    embargo_sec: int = 0,
) -> AuditReport:
    """Execute dataset and optional pipeline AST leakage checks and return an AuditReport."""
    ds_str = str(dataset_path)
    ds_path = Path(dataset_path)
    pl_str = str(pipeline_path) if pipeline_path is not None else None

    if isinstance(embargo_sec, bool) or not isinstance(embargo_sec, int) or embargo_sec < 0:
        raise InputValidationError(f"embargo_sec must be a non-negative integer, got {embargo_sec!r}.")

    findings = audit_dataset(ds_path, embargo_sec=embargo_sec, display_path=ds_str)
    if pipeline_path is not None:
        findings.extend(audit_pipeline_ast(Path(pipeline_path), display_path=pl_str))

    violated_rules = sorted({f.rule_id for f in findings})
    if findings:
        status = STATUS_LEAK
        exit_code = EXIT_LEAK
        summary = (
            f"LEAK_DETECTED: {len(findings)} finding(s) across rule(s) "
            f"{', '.join(violated_rules)}."
        )
    else:
        status = STATUS_CLEAN
        exit_code = EXIT_CLEAN
        summary = "CLEAN: 0 leakage findings detected across dataset and pipeline checks."

    return AuditReport(
        is_id=IS_ID,
        tool=TOOL_NAME,
        version=TOOL_VERSION,
        status=status,
        exit_code=exit_code,
        dataset_path=ds_str,
        pipeline_path=pl_str,
        embargo_sec=embargo_sec,
        violated_rules=violated_rules,
        finding_count=len(findings),
        findings=findings,
        summary=summary,
    )


def build_sarif_log(report: AuditReport) -> dict[str, Any]:
    """Serialize an AuditReport as OASIS SARIF v2.1.0 without chr(36) keys."""
    rules_payload: list[dict[str, Any]] = []
    for rule_id in sorted(RULE_METADATA.keys()):
        meta = RULE_METADATA[rule_id]
        rules_payload.append(
            {
                "id": rule_id,
                "name": meta["name"],
                "shortDescription": {"text": meta["shortDescription"]},
                "defaultConfiguration": {"level": "error"},
            }
        )

    results_payload: list[dict[str, Any]] = []
    for finding in report.findings:
        physical_location: dict[str, Any] = {
            "artifactLocation": {"uri": finding.location},
        }
        if finding.line is not None:
            physical_location["region"] = {"startLine": finding.line}
        results_payload.append(
            {
                "ruleId": finding.rule_id,
                "level": finding.severity,
                "message": {"text": finding.message},
                "locations": [{"physicalLocation": physical_location}],
                "properties": finding.details,
            }
        )

    return {
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": report.tool,
                        "version": report.version,
                        "informationUri": "https://example.org/alplab/leakspec-cli",
                        "rules": rules_payload,
                    }
                },
                "properties": {
                    "is_id": report.is_id,
                    "status": report.status,
                    "exit_code": report.exit_code,
                    "violated_rules": report.violated_rules,
                },
                "results": results_payload,
            }
        ],
    }
