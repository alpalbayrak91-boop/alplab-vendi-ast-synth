#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""ProofGate-Live /v1/audit/tvg & /v1/audit/v62/tvg-sarif FastAPI Router, CLI & OASIS SARIF v2.1.0 Bridge.

Work Items: IS-AGUGILO-C589AF + FLEX-202611281046-46ECAA + FLEX-202611281252-EF3BE4 | Topic: KONU-4-ONCU-ARGE-VITRIN
Connects:
  - alplab-vendi-ast-synth v622_tvg_v31_conformal_calibrator.py (TVG Policy v6.2.2:
    finite-sample split-conformal alpha=0.05 -> q_hat=0.3569 [exact 0.356929], alpha=0.025 ->
    q_hat=0.6971 [exact 0.697074], and 11-fold LOCO-CV / Best-F1 optimal rc_sn_z2 C_strong*=0.5943
    [exact 0.594270, LOCO mean 0.608739] with 0/16 IaI-bridge FP and 100% Sybil masking recall)
  - alplab-vendi-ast-synth v620_triadic_iai_vendi_gap_sarif.py (TVG Policy v6.2.1: soft tau=0.65 /
    C_i >= 0.33 default for /v1/audit/v62/tvg-sarif, fail-closed PSD spectral guard, PEP 634/572
    De Bruijn scope-stack canonicalizer)
  - vitrin/proofgate_triadic_iai_vendi_gap_gate.py (TVG v3.0: Rousseeuw-Croux local baseline,
    strong-spoke open-wedge gate)
  - vitrin/proofgate_tvg_v31_psd_sn_pep634_gate.py (TVG v3.1: fail-closed PSD spectral guard,
    exact pairwise Rousseeuw-Croux Sn, rc_sn_z2 z_mult=2.0, PEP 634 match/case + PEP 572
    walrus-comp canonicalizer, ridge leverage Lev_i, ensemble dissent Dissent_i)
  - proofgate-live Cloud Run FastAPI router (/v1/audit/tvg/* and /v1/audit/v62/tvg-sarif)

Primary Literature Grounding:
  - Angelopoulos & Bates (2022/2023), Conformal Prediction: https://arxiv.org/abs/2107.07511v6
  - Rousseeuw & Croux (1993), Alternatives to the MAD (Sn): https://doi.org/10.1080/01621459.1993.10476408
  - Friedman & Dieng (2023), The Vendi Score: https://arxiv.org/abs/2210.02410v2
  - Pasarkar & Dieng (NeurIPS 2026), Vendi Anomaly Scores: https://arxiv.org/abs/2611.12871v1
  - Acedo (2026), The Triadic Stress Index in Financial Markets: https://arxiv.org/abs/2608.10788v1

Closes Live Defects TVG-ROUTER-D1..D6 (0 ASCII-36 bytes, USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import importlib
import importlib.util
import inspect
import json
import math
import pathlib
import random
import sys
import time
import urllib.parse
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Tuple

ROUTER_VERSION = "3.2.0"
WORK_ITEM_ID = "IS-AGUGILO-C589AF"
V621_POLICY_VERSION = "6.2.1"
V622_POLICY_VERSION = "6.2.2"
DEFAULT_V621_SOFT_TAU = 0.65
DEFAULT_V621_TAU_MODE = "soft"
DEFAULT_V621_C_THRESHOLD = 0.33

V622_RC_SN_Z2_MULT = 2.0
V622_CONFORMAL_ALPHA005 = 0.05
V622_CONFORMAL_ALPHA005_QHAT = 0.3569
V622_CONFORMAL_ALPHA005_QHAT_EXACT = 0.356929
V622_CONFORMAL_ALPHA0025 = 0.025
V622_CONFORMAL_ALPHA0025_QHAT = 0.6971
V622_CONFORMAL_ALPHA0025_QHAT_EXACT = 0.697074
V622_LOCO_CV_OPTIMAL_CSTRONG = 0.5943
V622_BEST_F1_EXACT_CSTRONG = 0.594270
V622_LOCO_CV_MEAN_TRAINED_CSTRONG = 0.608739

SUPPORTED_ENGINES: Tuple[str, ...] = ("v31", "v30", "v621", "v622")
SARIF_SCHEMA_URI = "https://json.schemastore.org/sarif-2.1.0.json"
TOOL_INFORMATION_URI = "https://github.com/alpalbayrak91-boop/proofgate"
MAX_CANDIDATES = 256
MAX_SOURCE_BYTES = 65536
MAX_URI_LEN = 256

TVG_POLICY_PROFILES: Dict[str, Dict[str, Any]] = {
    "v31_default": {
        "profile_id": "v31_default",
        "policy_version": "3.1.2",
        "engine": "v31",
        "baseline_floor": "rc_sn",
        "rc_z_mult": 1.0,
        "sybil_clustering_threshold": 0.40,
        "scoring_mode": "hybrid",
        "enable_dyadic_fallback": True,
        "conformal_alpha": None,
        "conformal_q_hat": None,
        "description": "TVG v3.1 default hybrid (Rousseeuw-Croux Sn z=1.0, C_res/C_strong >= 0.40 + dyadic clone guard)",
    },
    "v622_conformal_alpha005": {
        "profile_id": "v622_conformal_alpha005",
        "policy_version": V622_POLICY_VERSION,
        "engine": "v31",
        "baseline_floor": "rc_sn_z2",
        "rc_z_mult": V622_RC_SN_Z2_MULT,
        "sybil_clustering_threshold": V622_CONFORMAL_ALPHA005_QHAT,
        "scoring_mode": "c_strong_conformal_gt",
        "enable_dyadic_fallback": False,
        "conformal_alpha": V622_CONFORMAL_ALPHA005,
        "conformal_q_hat": V622_CONFORMAL_ALPHA005_QHAT,
        "conformal_q_hat_exact": V622_CONFORMAL_ALPHA005_QHAT_EXACT,
        "calibration_n_neg": 48,
        "calibration_k_rank": 47,
        "description": (
            "v6.2.2 finite-sample split-conformal FPR <= 0.05 policy over TVG v3.1 rc_sn_z2 "
            "(z=2.0, C_strong > q_hat=0.3569; 140-PR Recall=1.0000, FPR=0.03125, IaI-FP=0/16)"
        ),
    },
    "v622_loco_cv_cstrong": {
        "profile_id": "v622_loco_cv_cstrong",
        "policy_version": V622_POLICY_VERSION,
        "engine": "v31",
        "baseline_floor": "rc_sn_z2",
        "rc_z_mult": V622_RC_SN_Z2_MULT,
        "sybil_clustering_threshold": V622_LOCO_CV_OPTIMAL_CSTRONG,
        "scoring_mode": "c_strong_geq",
        "enable_dyadic_fallback": False,
        "conformal_alpha": None,
        "conformal_q_hat": None,
        "c_strong_star": V622_LOCO_CV_OPTIMAL_CSTRONG,
        "c_strong_star_exact": V622_BEST_F1_EXACT_CSTRONG,
        "loco_cv_folds": 11,
        "loco_cv_mean_trained_threshold": V622_LOCO_CV_MEAN_TRAINED_CSTRONG,
        "description": (
            "v6.2.2 11-fold LOCO-CV / Best-F1 optimal C_strong* = 0.5943 policy over TVG v3.1 rc_sn_z2 "
            "(z=2.0, C_strong >= 0.5943; OOS FPR=0.020833, IaI-FP=0/16, 100% Sybil masking recall)"
        ),
    },
    "v622_conformal_alpha0025": {
        "profile_id": "v622_conformal_alpha0025",
        "policy_version": V622_POLICY_VERSION,
        "engine": "v31",
        "baseline_floor": "rc_sn_z2",
        "rc_z_mult": V622_RC_SN_Z2_MULT,
        "sybil_clustering_threshold": V622_CONFORMAL_ALPHA0025_QHAT_EXACT,
        "scoring_mode": "c_strong_conformal_gt",
        "enable_dyadic_fallback": False,
        "conformal_alpha": V622_CONFORMAL_ALPHA0025,
        "conformal_q_hat": V622_CONFORMAL_ALPHA0025_QHAT,
        "conformal_q_hat_exact": V622_CONFORMAL_ALPHA0025_QHAT_EXACT,
        "calibration_n_neg": 48,
        "calibration_k_rank": 48,
        "description": (
            "v6.2.2 strict split-conformal FPR <= 0.025 policy over TVG v3.1 rc_sn_z2 "
            "(z=2.0, C_strong > q_hat=0.697074; empirical test FPR=0.017604, IaI-FP=0/16)"
        ),
    },
    "v621_soft_tau065": {
        "profile_id": "v621_soft_tau065",
        "policy_version": V621_POLICY_VERSION,
        "engine": "v621",
        "baseline_floor": DEFAULT_V621_SOFT_TAU,
        "tau": DEFAULT_V621_SOFT_TAU,
        "tau_mode": DEFAULT_V621_TAU_MODE,
        "sybil_clustering_threshold": DEFAULT_V621_C_THRESHOLD,
        "scoring_mode": "soft_tau",
        "enable_dyadic_fallback": True,
        "conformal_alpha": None,
        "conformal_q_hat": None,
        "description": "TVG v6.2.1 global soft-ReLU noise-floor tau=0.65, C_i >= 0.33 policy",
    },
}

POLICY_PROFILE_ALIASES: Dict[str, str] = {
    "default": "v31_default",
    "tvg_v31_default": "v31_default",
    "conformal_alpha005": "v622_conformal_alpha005",
    "rc_sn_z2_conformal_alpha005": "v622_conformal_alpha005",
    "split_conformal_005": "v622_conformal_alpha005",
    "loco_cv_cstrong": "v622_loco_cv_cstrong",
    "rc_sn_z2_cstrong_05943": "v622_loco_cv_cstrong",
    "v622_cstrong_opt": "v622_loco_cv_cstrong",
    "loco_cstrong": "v622_loco_cv_cstrong",
    "conformal_alpha0025": "v622_conformal_alpha0025",
    "rc_sn_z2_conformal_alpha0025": "v622_conformal_alpha0025",
    "split_conformal_0025": "v622_conformal_alpha0025",
    "v621_default": "v621_soft_tau065",
    "soft_tau065": "v621_soft_tau065",
}

_FORBIDDEN_CTRL_CODEPOINTS: FrozenSet[int] = frozenset(
    list(range(0x00, 0x20))
    + [0x7F, 0x200E, 0x200F]
    + list(range(0x202A, 0x202F))
    + list(range(0x2066, 0x206A))
)

TVG_LIVE_RULE_CATALOG: Tuple[Dict[str, Any], ...] = (
    {
        "id": "PG-TVG-001",
        "name": "SybilCliqueOrDyadicClone",
        "shortDescription": {
            "text": "Sybil AST clone clique or dyadic duplicate suppressing Vendi diversity (incl. PEP 634/572 & v6.2.2 rc_sn_z2)"
        },
        "defaultConfiguration": {"level": "error"},
    },
    {
        "id": "PG-TVG-002",
        "name": "ZeroDemandInvalidCandidate",
        "shortDescription": {
            "text": "Geometrically novel candidate blocked by zero task validity (Demand == 0)"
        },
        "defaultConfiguration": {"level": "warning"},
    },
    {
        "id": "PG-TVG-003",
        "name": "LowPoolVendiDiversity",
        "shortDescription": {
            "text": "Aggregate pool order-2 Vendi Score (VS_2) fell below configured diversity threshold"
        },
        "defaultConfiguration": {"level": "error"},
    },
)

_MOD_CACHE: Dict[str, Any] = {}


def assert_kural3_zero_chr36(text: str) -> None:
    """Enforce KURAL-3: zero ASCII-36 bytes in any JSON or SARIF artifact (write USD only)."""
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def _require_clean_str(val: Any, label: str) -> str:
    if not isinstance(val, str) or not val.strip():
        raise ValueError(f"{label} must be a non-empty string.")
    if val.encode("utf-8").count(36) != 0:
        raise ValueError(f"{label} contains forbidden ASCII-36 byte; write USD only.")
    return val


def _require_strict_bool(val: Any, label: str) -> bool:
    if not isinstance(val, bool):
        raise ValueError(f"{label} must be a boolean.")
    return val


def _require_strict_float(val: Any, label: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise ValueError(f"{label} must be a finite numeric value, not boolean or non-number.")
    fv = float(val)
    if not math.isfinite(fv):
        raise ValueError(f"{label} must be finite, got {val!r}.")
    return fv


def _require_strict_int(val: Any, label: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise ValueError(f"{label} must be an integer, not boolean or non-int.")
    return int(val)


def resolve_tvg_policy_profile(profile_name: Any) -> Dict[str, Any]:
    """Resolve a canonical or aliased TVG policy profile (fail-closed on unknown names)."""
    raw = _require_clean_str(profile_name, "policy_profile").strip().lower()
    canon = POLICY_PROFILE_ALIASES.get(raw, raw)
    if canon not in TVG_POLICY_PROFILES:
        allowed = sorted(TVG_POLICY_PROFILES.keys())
        raise ValueError(f"Unsupported policy_profile {profile_name!r}; expected one of {allowed}.")
    return dict(TVG_POLICY_PROFILES[canon])


def konu4_tvg_v622_conformal_router_gate_bps(a: int, b: int, c: int, d: int, e: int) -> int:
    """Pure-AST zero-call/zero-attr/zero-subscript/zero-loop/zero-FloorDiv C5 supermodular certification gate.

    Domain:
      a, b in {0, 1} (calibration/conformal invariant flag & Sybil-masking immunity flag)
      c, d, e in [60, 100] (FPR margin score, Sybil recall score, KURAL-3/PSD safety score)
    Guarantees:
      - Rejects bool inputs (True/False is-identity trap guard -> -33000 bps)
      - Rejects out-of-domain values (-> -31500 bps) or binary gate failure (-> -28500 bps)
      - Rejects sub-60 scores (-> -26500 bps)
      - [1, 1, 60, 60, 60] -> 6200 bps; [1, 1, 80, 80, 80] -> 22400 bps; [1, 1, 100, 100, 100] -> 45800 bps
      - Positive mixed discrete Hessian (+2 bps) on every C3 ring pair (c,d), (d,e), (e,c).
    """
    if (
        a is True
        or a is False
        or b is True
        or b is False
        or c is True
        or c is False
        or d is True
        or d is False
        or e is True
        or e is False
    ):
        return -33000
    if a < 0 or a > 1 or b < 0 or b > 1 or c < 0 or c > 100 or d < 0 or d > 100 or e < 0 or e > 100:
        return -31500
    if a < 1 or b < 1:
        return -28500
    if c < 60 or d < 60 or e < 60:
        return -26500
    dc = c - 60
    dd = d - 60
    de = e - 60
    lin = 210 * dc + 210 * dd + 210 * de
    quad = 2 * dc * dd + 2 * dd * de + 2 * de * dc + dc * dc + dd * dd + de * de
    return 6200 + lin + quad


def verify_pure_ast_conformal_router_gate_v622(pbt_trials: int = 2500, seed: int = 20261128) -> Dict[str, Any]:
    """Verify bytecode purity (co_names == ()), AST node discipline, and supermodular C3 Hessian of the gate."""
    code_obj = konu4_tvg_v622_conformal_router_gate_bps.__code__
    co_names = tuple(code_obj.co_names)
    src = inspect.getsource(konu4_tvg_v622_conformal_router_gate_bps)
    tree = ast.parse(src)
    forbidden_ast = (
        ast.Call,
        ast.Attribute,
        ast.Subscript,
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.FloorDiv,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    bad_nodes = [type(nd).__name__ for nd in ast.walk(tree) if isinstance(nd, forbidden_ast)]
    if co_names != () or bad_nodes:
        raise AssertionError(f"Pure-AST gate violated: co_names={co_names}, bad_nodes={bad_nodes}")

    assert konu4_tvg_v622_conformal_router_gate_bps(True, 1, 100, 100, 100) == -33000  # type: ignore[arg-type]
    assert konu4_tvg_v622_conformal_router_gate_bps(1, 1, 101, 100, 100) == -31500
    assert konu4_tvg_v622_conformal_router_gate_bps(0, 1, 100, 100, 100) == -28500
    assert konu4_tvg_v622_conformal_router_gate_bps(1, 1, 59, 100, 100) == -26500
    v60 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, 60, 60, 60)
    v80 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, 80, 80, 80)
    v100 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, 100, 100, 100)
    assert (v60, v80, v100) == (6200, 22400, 45800)

    rng = random.Random(seed)
    for _ in range(pbt_trials):
        c = rng.randint(60, 99)
        d = rng.randint(60, 99)
        e = rng.randint(60, 99)
        f00 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, c, d, e)
        f10 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, c + 1, d, e)
        f01 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, c, d + 1, e)
        f11 = konu4_tvg_v622_conformal_router_gate_bps(1, 1, c + 1, d + 1, e)
        assert f10 > f00 and f01 > f00
        assert (f11 - f10 - f01 + f00) == 2

    return {
        "operator_id": "konu4_tvg_v622_conformal_router_gate_bps",
        "co_names": list(co_names),
        "forbidden_ast_nodes": len(bad_nodes),
        "dunders_invoked": 0,
        "bool_trap_bps": -33000,
        "ood_bps": -31500,
        "floor_60_bps": v60,
        "mid_80_bps": v80,
        "ceil_100_bps": v100,
        "mixed_hessian_bps": 2,
        "pbt_trials": pbt_trials,
        "passed": True,
    }


_PACKAGED_FALLBACK_MODULES: Dict[str, str] = {
    "proofgate_triadic_iai_vendi_gap_gate.py": "alplab_vendi_ast_synth._tvg_v30_triadic_iai_vendi_gap_gate",
    "proofgate_tvg_v31_psd_sn_pep634_gate.py": "alplab_vendi_ast_synth._tvg_v31_psd_sn_pep634_gate",
}


def _load_vitrin_module(key: str, filename: str) -> Any:
    if key in _MOD_CACHE:
        return _MOD_CACHE[key]
    here = pathlib.Path(__file__).resolve()
    search_roots = [
        here.parent,
        here.parents[1] / "vitrin",
        here.parents[2] / "vitrin" if len(here.parents) > 2 else here.parent,
        pathlib.Path.cwd() / "vitrin",
    ]
    for root in search_roots:
        cand = root / filename
        if cand.is_file():
            spec = importlib.util.spec_from_file_location(key, str(cand))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[key] = mod
                spec.loader.exec_module(mod)
                _MOD_CACHE[key] = mod
                return mod
    pkg_mod_name = _PACKAGED_FALLBACK_MODULES.get(filename)
    if pkg_mod_name is not None:
        mod = importlib.import_module(pkg_mod_name)
        _MOD_CACHE[key] = mod
        return mod
    raise FileNotFoundError(f"Could not locate vitrin/{filename}")


def _get_tvg_v30() -> Any:
    return _load_vitrin_module("proofgate_tvg_v30_mod", "proofgate_triadic_iai_vendi_gap_gate.py")


def _get_tvg_v31() -> Any:
    return _load_vitrin_module("proofgate_tvg_v31_mod", "proofgate_tvg_v31_psd_sn_pep634_gate.py")


def _get_tvg_v621() -> Any:
    if "proofgate_tvg_v621_mod" in _MOD_CACHE:
        return _MOD_CACHE["proofgate_tvg_v621_mod"]
    here = pathlib.Path(__file__).resolve()
    repo_root = here.parents[1]
    cand_paths = [
        repo_root / "alplab-vendi-ast-synth" / "src" / "alplab_vendi_ast_synth" / "v620_triadic_iai_vendi_gap_sarif.py",
        repo_root / "src" / "alplab_vendi_ast_synth" / "v620_triadic_iai_vendi_gap_sarif.py",
    ]
    for cand in cand_paths:
        if cand.is_file():
            src_parent = cand.parents[1]
            if str(src_parent) not in sys.path:
                sys.path.insert(0, str(src_parent))
            spec = importlib.util.spec_from_file_location("proofgate_tvg_v621_mod", str(cand))
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules["proofgate_tvg_v621_mod"] = mod
                spec.loader.exec_module(mod)
                _MOD_CACHE["proofgate_tvg_v621_mod"] = mod
                return mod
    from alplab_vendi_ast_synth import v620_triadic_iai_vendi_gap_sarif as mod  # type: ignore

    _MOD_CACHE["proofgate_tvg_v621_mod"] = mod
    return mod


def sanitize_tvg_live_uri(
    raw_uri: Any,
    *,
    fallback: str = "candidate.py",
    strict: bool = False,
    max_unquote_rounds: int = 16,
) -> str:
    """Fail-closed relative-path SARIF URI sanitizer blocking traversal, schemes, BiDi/ctrl, and chr(36)."""
    def _reject(reason: str) -> str:
        if strict:
            raise ValueError(reason)
        return fallback

    if not isinstance(raw_uri, str) or not raw_uri.strip():
        return _reject("Empty SARIF URI rejected")
    if raw_uri.encode("utf-8").count(36) != 0:
        return _reject("Forbidden ASCII-36 byte in SARIF URI")
    if any(ord(ch) in _FORBIDDEN_CTRL_CODEPOINTS for ch in raw_uri):
        return _reject("Forbidden control or BiDi codepoint in SARIF URI")
    cur = raw_uri.strip()
    converged = False
    for _ in range(max_unquote_rounds):
        nxt = urllib.parse.unquote(cur)
        if nxt.encode("utf-8").count(36) != 0 or any(ord(ch) in _FORBIDDEN_CTRL_CODEPOINTS for ch in nxt):
            return _reject("Decoded SARIF URI contains forbidden byte or BiDi codepoint")
        if nxt == cur:
            converged = True
            break
        cur = nxt
    if (
        not converged
        or "%" in cur
        or "\\" in cur
        or ":" in cur
        or "?" in cur
        or "#" in cur
        or cur.startswith("/")
    ):
        return _reject("Dangerous or scheme/absolute SARIF URI rejected")
    parts: List[str] = []
    for seg in cur.split("/"):
        if seg in ("", "."):
            continue
        if seg == ".." or seg.startswith("-"):
            return _reject("Parent traversal or CLI-flag segment rejected in SARIF URI")
        parts.append(seg)
    if not parts:
        return _reject("Normalized SARIF URI is empty")
    clean = "/".join(parts)
    if len(clean) > MAX_URI_LEN:
        return _reject(f"SARIF URI exceeds {MAX_URI_LEN} characters")
    assert_kural3_zero_chr36(clean)
    return clean


def extract_python_functions_from_file(
    file_path: pathlib.Path,
    *,
    demand: float = 1.0,
    role_tag: str = "file_fn",
) -> List[Dict[str, Any]]:
    """Extract top-level def/async def AST candidates with line numbers from a Python source file."""
    raw_text = file_path.read_text(encoding="utf-8")
    tree = ast.parse(raw_text, filename=str(file_path))
    safe_uri = sanitize_tvg_live_uri(file_path.as_posix(), fallback=file_path.name or "candidate.py")
    extracted: List[Dict[str, Any]] = []
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            seg = ast.get_source_segment(raw_text, node)
            src = seg if isinstance(seg, str) and seg.strip() else ast.unparse(node)
            extracted.append(
                {
                    "name": f"{file_path.stem}::{node.name}",
                    "source": src.replace(chr(36), "USD"),
                    "demand": float(demand),
                    "role_tag": role_tag,
                    "artifact_uri": safe_uri,
                    "start_line": int(getattr(node, "lineno", 1) or 1),
                }
            )
    return extracted


def export_tvg_live_sarif_v210(
    report: Any,
    *,
    engine: str,
    artifact_uris: Sequence[str],
    start_lines: Sequence[int],
    min_vs2: float = 2.5,
    policy_meta: Optional[Mapping[str, Any]] = None,
) -> Dict[str, Any]:
    """Build zero-chr36 OASIS SARIF 2.1.0 document with per-candidate URIs, policy metadata, and receipt_sha256."""
    p_meta = dict(policy_meta) if policy_meta is not None else {}
    prof_id = str(p_meta.get("profile_id", "v31_default" if engine == "v31" else engine))
    results: List[Dict[str, Any]] = []
    for idx, attr in enumerate(report.attributions):
        uri = sanitize_tvg_live_uri(artifact_uris[idx] if idx < len(artifact_uris) else "candidate.py")
        line_no = max(1, int(start_lines[idx] if idx < len(start_lines) else idx + 1))
        c_res = float(getattr(attr, "residual_clustering", getattr(attr, "soft_triadic_clustering", 0.0)))
        c_strong = float(getattr(attr, "strong_spoke_clustering", getattr(attr, "soft_triadic_clustering", 0.0)))
        if attr.classification == "SYBIL_CLIQUE_MEMBER":
            lev_txt = f", Lev={attr.leverage_score:.4f}" if hasattr(attr, "leverage_score") else ""
            dis_txt = f", Dissent={attr.dissent_contribution:.4f}" if hasattr(attr, "dissent_contribution") else ""
            sn_txt = f", Sn={attr.local_sn_scale:.4f}" if hasattr(attr, "local_sn_scale") else ""
            pol_txt = f", policy={prof_id}" if prof_id else ""
            msg = (
                f"Candidate '{attr.name}' flagged as SYBIL_CLIQUE_MEMBER "
                f"(C_res={c_res:.4f}, C_strong={c_strong:.4f}, "
                f"max_peer={attr.max_peer_similarity:.4f}, VAS_2={attr.vas_2:.4f}"
                f"{lev_txt}{dis_txt}{sn_txt}{pol_txt}, GapScore={attr.gap_score:.4f})."
            ).replace(chr(36), "USD")
            fp_seed = f"PG-TVG-001|{engine}|{prof_id}|{uri}|{attr.name}|{c_strong:.6f}|{c_res:.6f}"
            digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
            results.append(
                {
                    "ruleId": "PG-TVG-001",
                    "level": "error",
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": uri},
                                "region": {"startLine": line_no, "startColumn": 1},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "primaryLocationLineHash": f"{digest[:32]}:{line_no}",
                        "tvgSha256": digest,
                    },
                }
            )
        elif attr.demand <= 0.0:
            msg = (
                f"Candidate '{attr.name}' blocked by Demand=0.0 "
                f"(Defensibility={attr.defensibility:.4f}, GapScore=0.0)."
            ).replace(chr(36), "USD")
            fp_seed = f"PG-TVG-002|{engine}|{prof_id}|{uri}|{attr.name}"
            digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
            results.append(
                {
                    "ruleId": "PG-TVG-002",
                    "level": "warning",
                    "message": {"text": msg},
                    "locations": [
                        {
                            "physicalLocation": {
                                "artifactLocation": {"uri": uri},
                                "region": {"startLine": line_no, "startColumn": 1},
                            }
                        }
                    ],
                    "partialFingerprints": {
                        "primaryLocationLineHash": f"{digest[:32]}:{line_no}",
                        "tvgSha256": digest,
                    },
                }
            )

    if report.vs_2 < min_vs2:
        pool_uri = sanitize_tvg_live_uri(artifact_uris[0] if artifact_uris else "candidate.py")
        msg = f"Pool order-2 Vendi Score VS_2={report.vs_2:.4f} is below min_vs2={min_vs2:.4f} (n={report.n})."
        fp_seed = f"PG-TVG-003|{engine}|{prof_id}|{pool_uri}|{report.vs_2:.6f}|{min_vs2:.6f}"
        digest = hashlib.sha256(fp_seed.encode("utf-8")).hexdigest()
        results.append(
            {
                "ruleId": "PG-TVG-003",
                "level": "error",
                "message": {"text": msg},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": pool_uri},
                            "region": {"startLine": 1, "startColumn": 1},
                        }
                    }
                ],
                "partialFingerprints": {
                    "primaryLocationLineHash": f"{digest[:32]}:1",
                    "tvgSha256": digest,
                },
            }
        )

    b_floor = float(getattr(report, "baseline_floor", getattr(report, "tau", DEFAULT_V621_SOFT_TAU)))
    run_props: Dict[str, Any] = {
        "router_version": ROUTER_VERSION,
        "engine": engine,
        "policy_profile": prof_id,
        "pool_size": report.n,
        "vs_1": round(float(report.vs_1), 6),
        "vs_2": round(float(report.vs_2), 6),
        "baseline_floor": round(b_floor, 6),
        "sybil_flagged_count": len(report.sybil_flagged),
        "iai_bridges_count": len(report.iai_bridges),
        "orthogonal_novel_count": len(report.orthogonal_novel),
        "min_vs2_threshold": round(float(min_vs2), 6),
    }
    if hasattr(report, "rc_z_mult"):
        run_props["rc_z_mult"] = round(float(report.rc_z_mult), 6)
    if hasattr(report, "sybil_clustering_threshold"):
        run_props["sybil_clustering_threshold"] = round(float(report.sybil_clustering_threshold), 6)
    if hasattr(report, "scoring_mode"):
        run_props["scoring_mode"] = str(report.scoring_mode)
    if p_meta.get("conformal_alpha") is not None:
        run_props["conformal_alpha"] = round(float(p_meta["conformal_alpha"]), 6)
    if p_meta.get("conformal_q_hat") is not None:
        run_props["conformal_q_hat"] = round(float(p_meta["conformal_q_hat"]), 6)
    if p_meta.get("c_strong_star") is not None:
        run_props["c_strong_star"] = round(float(p_meta["c_strong_star"]), 6)
    if hasattr(report, "min_eigenvalue"):
        run_props["min_eigenvalue"] = round(float(report.min_eigenvalue), 8)
    if hasattr(report, "prob_sum_check"):
        run_props["prob_sum_check"] = round(float(report.prob_sum_check), 8)

    sarif_doc: Dict[str, Any] = {
        "version": "2.1.0",
        "properties": {
            "oasisSarifSchemaUri": SARIF_SCHEMA_URI,
            "kural3ZeroChr36": True,
            "routerVersion": ROUTER_VERSION,
            "engine": engine,
            "policyProfile": prof_id,
        },
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": f"proofgate-live-tvg-{engine}",
                        "version": ROUTER_VERSION,
                        "informationUri": TOOL_INFORMATION_URI,
                        "rules": list(TVG_LIVE_RULE_CATALOG),
                    }
                },
                "columnKind": "utf16CodeUnits",
                "properties": run_props,
                "results": results,
            }
        ],
    }
    canonical = json.dumps(sarif_doc, sort_keys=True, separators=(",", ":")).encode("utf-8")
    run_props["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    assert_kural3_zero_chr36(json.dumps(sarif_doc, sort_keys=True))
    return sarif_doc


def _serialize_attribution(attr: Any) -> Dict[str, Any]:
    c_res = float(getattr(attr, "residual_clustering", getattr(attr, "soft_triadic_clustering", 0.0)))
    c_strong = float(getattr(attr, "strong_spoke_clustering", getattr(attr, "soft_triadic_clustering", 0.0)))
    ow_ratio = float(getattr(attr, "open_wedge_ratio", 1.0 - c_res))
    anom = float(getattr(attr, "sybil_anomaly_score", c_res))
    l_base = float(getattr(attr, "local_baseline", getattr(attr, "effective_tau", DEFAULT_V621_SOFT_TAU)))
    row: Dict[str, Any] = {
        "name": attr.name,
        "role_tag": attr.role_tag,
        "classification": attr.classification,
        "demand": round(float(attr.demand), 6),
        "defensibility": round(float(attr.defensibility), 6),
        "gap_score": round(float(attr.gap_score), 6),
        "vas_2": round(float(attr.vas_2), 6),
        "triadic_excess": round(float(attr.triadic_excess), 6),
        "residual_clustering": round(c_res, 6),
        "strong_spoke_clustering": round(c_strong, 6),
        "open_wedge_ratio": round(ow_ratio, 6),
        "max_peer_similarity": round(float(attr.max_peer_similarity), 6),
        "sybil_anomaly_score": round(anom, 6),
        "local_baseline": round(l_base, 6),
    }
    if hasattr(attr, "leverage_score"):
        row["leverage_score"] = round(float(attr.leverage_score), 6)
    if hasattr(attr, "dissent_contribution"):
        row["dissent_contribution"] = round(float(attr.dissent_contribution), 6)
    if hasattr(attr, "local_sn_scale"):
        row["local_sn_scale"] = round(float(attr.local_sn_scale), 6)
    if hasattr(attr, "canonical_ast_sha256") and attr.canonical_ast_sha256:
        row["canonical_ast_sha256"] = attr.canonical_ast_sha256
    return row


def handle_tvg_live_policies() -> Dict[str, Any]:
    """Pure-stdlib handler for GET /v1/audit/tvg/policies."""
    out = {
        "status": "ok",
        "service": "proofgate-live",
        "router_version": ROUTER_VERSION,
        "work_item": WORK_ITEM_ID,
        "v622_policy_version": V622_POLICY_VERSION,
        "default_policy_profile": "v31_default",
        "recommended_conformal_profile": "v622_conformal_alpha005",
        "recommended_loco_cv_profile": "v622_loco_cv_cstrong",
        "profiles": {k: dict(v) for k, v in TVG_POLICY_PROFILES.items()},
        "aliases": dict(POLICY_PROFILE_ALIASES),
        "currency": "USD",
        "chr36_clean": True,
    }
    assert_kural3_zero_chr36(json.dumps(out, sort_keys=True))
    return out


def handle_tvg_live_health() -> Dict[str, Any]:
    """Pure-stdlib handler for GET /v1/audit/tvg/health."""
    return {
        "status": "ok",
        "service": "proofgate-live",
        "endpoint": "/v1/audit/tvg",
        "v62_endpoint": "/v1/audit/v62/tvg-sarif",
        "policies_endpoint": "/v1/audit/tvg/policies",
        "router_version": ROUTER_VERSION,
        "work_item": WORK_ITEM_ID,
        "v621_policy_version": V621_POLICY_VERSION,
        "v622_policy_version": V622_POLICY_VERSION,
        "v62_default_tau": DEFAULT_V621_SOFT_TAU,
        "v62_default_tau_mode": DEFAULT_V621_TAU_MODE,
        "v62_default_sybil_clustering_threshold": DEFAULT_V621_C_THRESHOLD,
        "v622_conformal_alpha005_q_hat": V622_CONFORMAL_ALPHA005_QHAT,
        "v622_conformal_alpha0025_q_hat": V622_CONFORMAL_ALPHA0025_QHAT,
        "v622_loco_cv_optimal_c_strong": V622_LOCO_CV_OPTIMAL_CSTRONG,
        "supported_engines": list(SUPPORTED_ENGINES),
        "supported_policy_profiles": sorted(TVG_POLICY_PROFILES.keys()),
        "default_engine": "v31",
        "default_policy_profile": "v31_default",
        "rule_count": len(TVG_LIVE_RULE_CATALOG),
        "rules": [r["id"] for r in TVG_LIVE_RULE_CATALOG],
        "sarif_version": "2.1.0",
        "fail_closed_psd": True,
        "pep634_pep572_aware": True,
        "zero_external_deps": True,
        "currency": "USD",
        "chr36_clean": True,
    }


def _resolve_effective_execution_plan(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Resolve engine, policy_profile, baseline_floor, rc_z_mult, threshold, and scoring_mode strictly."""
    has_profile = "policy_profile" in payload and payload.get("policy_profile") is not None
    raw_engine = payload.get("engine")
    if raw_engine is not None:
        engine_req = _require_clean_str(raw_engine, "engine").strip().lower()
        if engine_req not in SUPPORTED_ENGINES:
            raise ValueError(f"Unsupported engine {engine_req!r}; expected one of {SUPPORTED_ENGINES}.")
    else:
        engine_req = None

    if has_profile:
        prof = resolve_tvg_policy_profile(payload.get("policy_profile"))
    elif engine_req == "v622":
        prof = dict(TVG_POLICY_PROFILES["v622_conformal_alpha005"])
    elif engine_req == "v621":
        prof = dict(TVG_POLICY_PROFILES["v621_soft_tau065"])
    elif engine_req == "v30":
        prof = {
            "profile_id": "v30_legacy",
            "policy_version": "3.0.0",
            "engine": "v30",
            "baseline_floor": "auto",
            "rc_z_mult": 1.0,
            "sybil_clustering_threshold": 0.40,
            "scoring_mode": "hybrid",
            "enable_dyadic_fallback": True,
            "conformal_alpha": None,
            "conformal_q_hat": None,
        }
    else:
        prof = dict(TVG_POLICY_PROFILES["v31_default"])

    eff_engine = str(prof["engine"])
    if engine_req is not None and engine_req not in ("v622", eff_engine):
        # Allow explicit engine='v30' or 'v621' only when no conflicting v622 profile was requested
        if has_profile:
            raise ValueError(
                f"Conflicting engine={engine_req!r} for policy_profile={prof['profile_id']!r} (requires {eff_engine!r})."
            )
        eff_engine = engine_req

    baseline_floor = payload.get("baseline_floor", prof.get("baseline_floor", "rc_sn"))
    if isinstance(baseline_floor, bool):
        raise ValueError("baseline_floor cannot be a boolean.")
    if isinstance(baseline_floor, str):
        bf_clean = _require_clean_str(baseline_floor, "baseline_floor").strip().lower()
        baseline_floor = bf_clean
    else:
        baseline_floor = _require_strict_float(baseline_floor, "baseline_floor")

    if "rc_z_mult" in payload and payload.get("rc_z_mult") is not None:
        rc_z_mult: Optional[float] = _require_strict_float(payload.get("rc_z_mult"), "rc_z_mult")
        if rc_z_mult < 0.0:
            raise ValueError(f"rc_z_mult must be non-negative, got {rc_z_mult!r}.")
    elif isinstance(baseline_floor, str) and baseline_floor == "rc_sn_z2":
        rc_z_mult = V622_RC_SN_Z2_MULT
    else:
        rc_z_mult = float(prof.get("rc_z_mult", 1.0))

    if "q_hat" in payload and payload.get("q_hat") is not None:
        c_thr = _require_strict_float(payload.get("q_hat"), "q_hat")
    elif "sybil_clustering_threshold" in payload and payload.get("sybil_clustering_threshold") is not None:
        c_thr = _require_strict_float(payload.get("sybil_clustering_threshold"), "sybil_clustering_threshold")
    else:
        c_thr = float(prof.get("sybil_clustering_threshold", 0.40))
    if c_thr < 0.0 or c_thr > 1.0:
        raise ValueError(f"sybil_clustering_threshold / q_hat must be in [0.0, 1.0], got {c_thr!r}.")

    scoring_mode = str(payload.get("scoring_mode", prof.get("scoring_mode", "hybrid"))).strip().lower()
    if "enable_dyadic_fallback" in payload and payload.get("enable_dyadic_fallback") is not None:
        enable_dyadic = _require_strict_bool(payload.get("enable_dyadic_fallback"), "enable_dyadic_fallback")
    else:
        enable_dyadic = bool(prof.get("enable_dyadic_fallback", scoring_mode == "hybrid"))

    tau = _require_strict_float(payload.get("tau", prof.get("tau", DEFAULT_V621_SOFT_TAU)), "tau")
    tau_mode = _require_clean_str(payload.get("tau_mode", prof.get("tau_mode", DEFAULT_V621_TAU_MODE)), "tau_mode").strip().lower()

    plan = dict(prof)
    plan.update(
        {
            "engine": eff_engine,
            "requested_engine": engine_req or eff_engine,
            "baseline_floor": baseline_floor,
            "rc_z_mult": rc_z_mult,
            "sybil_clustering_threshold": c_thr,
            "scoring_mode": scoring_mode,
            "enable_dyadic_fallback": enable_dyadic,
            "tau": tau,
            "tau_mode": tau_mode,
        }
    )
    if plan.get("conformal_q_hat") is not None and "q_hat" in payload and payload.get("q_hat") is not None:
        plan["conformal_q_hat"] = c_thr
    return plan


def handle_tvg_v62_sarif_live_endpoint(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Handler for POST /v1/audit/v62/tvg-sarif supporting both v6.2.1 default and v6.2.2 policy_profile."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    if payload.get("policy_profile") is not None or str(payload.get("engine", "")).strip().lower() in ("v31", "v622"):
        if "K" in payload and payload.get("K") is not None:
            res = dict(handle_tvg_live_matrix_payload(payload))
        else:
            res = dict(handle_tvg_live_ast_payload(payload))
        if res.get("sarif_v210") is not None and "sarif" not in res:
            res["sarif"] = res["sarif_v210"]
        return res
    v621_mod = _get_tvg_v621()
    return v621_mod.handle_tvg_v62_audit_payload(payload)


def handle_tvg_live_ast_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Pure-stdlib handler for POST /v1/audit/tvg/ast-sarif (supports v31, v30, v621, v622 & policy_profile)."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    plan = _resolve_effective_execution_plan(payload)
    engine = str(plan["engine"])

    raw_cands = payload.get("candidates")
    if not isinstance(raw_cands, list) or not raw_cands:
        raise ValueError("candidates must be a non-empty list.")
    if len(raw_cands) > MAX_CANDIDATES:
        raise ValueError(f"candidates exceeds maximum of {MAX_CANDIDATES} items.")
    min_vs2 = _require_strict_float(payload.get("min_vs2", 2.5), "min_vs2")
    if min_vs2 < 0.0:
        raise ValueError(f"Invalid min_vs2 threshold: {min_vs2!r}")
    require_zero_sybils = _require_strict_bool(payload.get("require_zero_sybils", True), "require_zero_sybils")
    include_sarif = _require_strict_bool(payload.get("include_sarif", True), "include_sarif")

    artifact_uris: List[str] = []
    start_lines: List[int] = []
    parsed_rows: List[Tuple[str, str, float, str]] = []
    for idx, item in enumerate(raw_cands):
        if not isinstance(item, Mapping):
            raise ValueError(f"Candidate at index {idx} must be a JSON object.")
        nm = _require_clean_str(item.get("name"), f"candidates[{idx}].name").strip()
        src = _require_clean_str(item.get("source"), f"candidates[{idx}].source")
        if len(src.encode("utf-8")) > MAX_SOURCE_BYTES:
            raise ValueError(f"Candidate {nm!r} source exceeds {MAX_SOURCE_BYTES} bytes.")
        dem = _require_strict_float(item.get("demand", 1.0), f"candidates[{idx}].demand")
        rtag = _require_clean_str(item.get("role_tag", "candidate"), f"candidates[{idx}].role_tag").strip()
        raw_uri = item.get("artifact_uri", "candidate.py")
        uri = sanitize_tvg_live_uri(raw_uri)
        raw_ln = item.get("start_line", idx + 1)
        ln = _require_strict_int(raw_ln, f"candidates[{idx}].start_line")
        parsed_rows.append((nm, src, dem, rtag))
        artifact_uris.append(uri)
        start_lines.append(max(1, ln))

    t0 = time.perf_counter()
    if engine == "v621":
        v621_mod = _get_tvg_v621()
        specs_v62 = [
            v621_mod.CandidateSpecV62(name=n, source=s, demand=d, role_tag=rt, artifact_uri=u, start_line=ln)
            for (n, s, d, rt), u, ln in zip(parsed_rows, artifact_uris, start_lines)
        ]
        report = v621_mod.audit_ast_candidates_v62(
            specs_v62,
            tau=float(plan["tau"]),
            tau_mode=str(plan["tau_mode"]),
            sybil_clustering_threshold=float(plan["sybil_clustering_threshold"]),
            require_psd=True,
        )
    elif engine == "v31":
        mod = _get_tvg_v31()
        specs = [mod.CandidateSpec(name=n, source=s, demand=d, role_tag=rt) for n, s, d, rt in parsed_rows]
        report = mod.audit_ast_candidates_v31(
            specs,
            sybil_clustering_threshold=float(plan["sybil_clustering_threshold"]),
            baseline_floor=plan["baseline_floor"],
            rc_z_mult=float(plan["rc_z_mult"]),
            scoring_mode=str(plan["scoring_mode"]),
            enable_dyadic_fallback=bool(plan["enable_dyadic_fallback"]),
        )
    else:
        mod = _get_tvg_v30()
        specs = [mod.CandidateSpec(name=n, source=s, demand=d, role_tag=rt) for n, s, d, rt in parsed_rows]
        report = mod.audit_ast_candidates(
            specs,
            sybil_clustering_threshold=float(plan["sybil_clustering_threshold"]),
            baseline_floor=plan["baseline_floor"],
        )
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    sarif_doc = (
        export_tvg_live_sarif_v210(
            report,
            engine=engine,
            artifact_uris=artifact_uris,
            start_lines=start_lines,
            min_vs2=min_vs2,
            policy_meta=plan,
        )
        if include_sarif
        else None
    )
    sybil_ok = (len(report.sybil_flagged) == 0) if require_zero_sybils else True
    passed = sybil_ok and (report.vs_2 >= min_vs2)
    receipt = (
        sarif_doc["runs"][0]["properties"]["receipt_sha256"]
        if sarif_doc is not None
        else hashlib.sha256(
            json.dumps(
                {
                    "engine": engine,
                    "policy_profile": plan["profile_id"],
                    "n": report.n,
                    "vs_1": round(float(report.vs_1), 8),
                    "vs_2": round(float(report.vs_2), 8),
                    "sybil_flagged": list(report.sybil_flagged),
                },
                sort_keys=True,
                separators=(",", ":"),
            ).encode("utf-8")
        ).hexdigest()
    )
    top_gap = [
        {"name": a.name, "gap_score": round(float(a.gap_score), 6), "classification": a.classification}
        for a in sorted(report.attributions, key=lambda x: x.gap_score, reverse=True)[:5]
    ]
    b_floor = float(getattr(report, "baseline_floor", getattr(report, "tau", DEFAULT_V621_SOFT_TAU)))
    resp: Dict[str, Any] = {
        "router_version": ROUTER_VERSION,
        "engine": engine,
        "policy_profile": str(plan["profile_id"]),
        "policy_version": str(plan.get("policy_version", V622_POLICY_VERSION)),
        "scoring_mode": str(plan["scoring_mode"]),
        "rc_z_mult": round(float(plan["rc_z_mult"]), 6),
        "sybil_clustering_threshold": round(float(plan["sybil_clustering_threshold"]), 6),
        "verdict": "PASS" if passed else "BLOCK",
        "passed": bool(passed),
        "pool_size": report.n,
        "vs_1": round(float(report.vs_1), 6),
        "vs_2": round(float(report.vs_2), 6),
        "baseline_floor": round(b_floor, 6),
        "sybil_flagged": list(report.sybil_flagged),
        "iai_bridges": list(report.iai_bridges),
        "orthogonal_novel": list(report.orthogonal_novel),
        "top_gap_candidates": top_gap,
        "attributions": [_serialize_attribution(a) for a in report.attributions],
        "receipt_sha256": receipt,
        "sarif_v210": sarif_doc,
        "latency_ms": elapsed_ms,
        "currency": "USD",
    }
    if plan.get("conformal_alpha") is not None:
        resp["conformal_alpha"] = round(float(plan["conformal_alpha"]), 6)
    if plan.get("conformal_q_hat") is not None:
        resp["conformal_q_hat"] = round(float(plan["conformal_q_hat"]), 6)
    if plan.get("c_strong_star") is not None:
        resp["c_strong_star"] = round(float(plan["c_strong_star"]), 6)
    if hasattr(report, "min_eigenvalue"):
        resp["min_eigenvalue"] = round(float(report.min_eigenvalue), 8)
    if hasattr(report, "prob_sum_check"):
        resp["prob_sum_check"] = round(float(report.prob_sum_check), 8)
    assert_kural3_zero_chr36(json.dumps(resp, sort_keys=True))
    resp["chr36_clean"] = True
    return resp


def handle_tvg_live_matrix_payload(payload: Mapping[str, Any]) -> Dict[str, Any]:
    """Pure-stdlib handler for POST /v1/audit/tvg/matrix-sarif (fail-closed PSD guard & v6.2.2 policies)."""
    if not isinstance(payload, Mapping):
        raise ValueError("Payload must be a JSON object.")
    plan = _resolve_effective_execution_plan(payload)
    engine = str(plan["engine"])

    K = payload.get("K")
    if not isinstance(K, list) or not K:
        raise ValueError("K must be a non-empty square similarity matrix.")
    if len(K) > MAX_CANDIDATES:
        raise ValueError(f"Matrix dimension exceeds maximum of {MAX_CANDIDATES}.")
    names = payload.get("names")
    demands = payload.get("demands")
    if not isinstance(names, list) or not isinstance(demands, list):
        raise ValueError("names and demands must be lists matching K dimension.")
    if len(names) != len(K) or len(demands) != len(K):
        raise ValueError("names and demands lengths must match K dimension.")

    clean_names = [_require_clean_str(nm, f"names[{idx}]").strip() for idx, nm in enumerate(names)]
    clean_demands = [_require_strict_float(dv, f"demands[{idx}]") for idx, dv in enumerate(demands)]
    clean_k: List[List[float]] = []
    for r_idx, row in enumerate(K):
        if not isinstance(row, list) or len(row) != len(K):
            raise ValueError(f"Row {r_idx} of K must be a list of length {len(K)}.")
        clean_k.append([_require_strict_float(cell, f"K[{r_idx}][{c_idx}]") for c_idx, cell in enumerate(row)])

    min_vs2 = _require_strict_float(payload.get("min_vs2", 2.5), "min_vs2")
    if min_vs2 < 0.0:
        raise ValueError(f"Invalid min_vs2 threshold: {min_vs2!r}")
    require_zero_sybils = _require_strict_bool(payload.get("require_zero_sybils", True), "require_zero_sybils")
    include_sarif = _require_strict_bool(payload.get("include_sarif", True), "include_sarif")
    artifact_uri = sanitize_tvg_live_uri(payload.get("artifact_uri", "matrix_pool.json"))

    t0 = time.perf_counter()
    if engine == "v621":
        v621_mod = _get_tvg_v621()
        report = v621_mod.audit_similarity_matrix_v62(
            K=clean_k,
            names=clean_names,
            demands=clean_demands,
            tau=float(plan["tau"]),
            tau_mode=str(plan["tau_mode"]),
            sybil_clustering_threshold=float(plan["sybil_clustering_threshold"]),
            require_psd=True,
        )
    elif engine == "v31":
        mod = _get_tvg_v31()
        report = mod.audit_similarity_matrix_v31(
            K=clean_k,
            names=clean_names,
            demands=clean_demands,
            sybil_clustering_threshold=float(plan["sybil_clustering_threshold"]),
            baseline_floor=plan["baseline_floor"],
            rc_z_mult=float(plan["rc_z_mult"]),
            scoring_mode=str(plan["scoring_mode"]),
            enable_dyadic_fallback=bool(plan["enable_dyadic_fallback"]),
            require_psd=True,
        )
    else:
        mod = _get_tvg_v30()
        report = mod.audit_similarity_matrix(
            K=clean_k,
            names=clean_names,
            demands=clean_demands,
            sybil_clustering_threshold=float(plan["sybil_clustering_threshold"]),
            baseline_floor=plan["baseline_floor"],
        )
    elapsed_ms = round((time.perf_counter() - t0) * 1000.0, 3)

    sarif_doc = (
        export_tvg_live_sarif_v210(
            report,
            engine=engine,
            artifact_uris=[artifact_uri] * report.n,
            start_lines=list(range(1, report.n + 1)),
            min_vs2=min_vs2,
            policy_meta=plan,
        )
        if include_sarif
        else None
    )
    sybil_ok = (len(report.sybil_flagged) == 0) if require_zero_sybils else True
    passed = sybil_ok and (report.vs_2 >= min_vs2)
    receipt = (
        sarif_doc["runs"][0]["properties"]["receipt_sha256"]
        if sarif_doc is not None
        else hashlib.sha256(
            json.dumps(
                {
                    "policy_profile": plan["profile_id"],
                    "n": report.n,
                    "vs_2": round(float(report.vs_2), 8),
                },
                sort_keys=True,
            ).encode("utf-8")
        ).hexdigest()
    )
    b_floor = float(getattr(report, "baseline_floor", getattr(report, "tau", DEFAULT_V621_SOFT_TAU)))
    resp: Dict[str, Any] = {
        "router_version": ROUTER_VERSION,
        "engine": engine,
        "policy_profile": str(plan["profile_id"]),
        "policy_version": str(plan.get("policy_version", V622_POLICY_VERSION)),
        "scoring_mode": str(plan["scoring_mode"]),
        "rc_z_mult": round(float(plan["rc_z_mult"]), 6),
        "sybil_clustering_threshold": round(float(plan["sybil_clustering_threshold"]), 6),
        "verdict": "PASS" if passed else "BLOCK",
        "passed": bool(passed),
        "pool_size": report.n,
        "vs_1": round(float(report.vs_1), 6),
        "vs_2": round(float(report.vs_2), 6),
        "baseline_floor": round(b_floor, 6),
        "sybil_flagged": list(report.sybil_flagged),
        "iai_bridges": list(report.iai_bridges),
        "orthogonal_novel": list(report.orthogonal_novel),
        "receipt_sha256": receipt,
        "sarif_v210": sarif_doc,
        "latency_ms": elapsed_ms,
        "currency": "USD",
    }
    if plan.get("conformal_alpha") is not None:
        resp["conformal_alpha"] = round(float(plan["conformal_alpha"]), 6)
    if plan.get("conformal_q_hat") is not None:
        resp["conformal_q_hat"] = round(float(plan["conformal_q_hat"]), 6)
    if plan.get("c_strong_star") is not None:
        resp["c_strong_star"] = round(float(plan["c_strong_star"]), 6)
    if hasattr(report, "min_eigenvalue"):
        resp["min_eigenvalue"] = round(float(report.min_eigenvalue), 8)
    if hasattr(report, "prob_sum_check"):
        resp["prob_sum_check"] = round(float(report.prob_sum_check), 8)
    assert_kural3_zero_chr36(json.dumps(resp, sort_keys=True))
    resp["chr36_clean"] = True
    return resp


def build_tvg_live_fastapi_router() -> Any:
    """Build FastAPI APIRouter for proofgate-live Cloud Run (/v1/audit/tvg/*)."""
    from fastapi import APIRouter, Body, HTTPException

    router = APIRouter(prefix="/v1/audit/tvg", tags=["proofgate-tvg-sarif"])

    @router.get("/health")
    def tvg_health() -> Dict[str, Any]:
        return handle_tvg_live_health()

    @router.get("/policies")
    def tvg_policies() -> Dict[str, Any]:
        return handle_tvg_live_policies()

    @router.post("/ast-sarif")
    def tvg_ast_sarif(payload: Dict[str, Any] = Body(...)) -> Dict[str, Any]:
        try:
            return handle_tvg_live_ast_payload(payload)
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    @router.post("/matrix-sarif")
    def tvg_matrix_sarif(payload: Dict[str, Any] = Body(...)) -> Dict[str, Any]:
        try:
            return handle_tvg_live_matrix_payload(payload)
        except ValueError as exc:
            raise HTTPException(status_code=422, detail=str(exc)) from exc

    return router


def build_proofgate_live_combined_tvg_app() -> Any:
    """Build unified FastAPI application mounting both /v1/audit/tvg/* and /v1/audit/v62/tvg-sarif."""
    from fastapi import FastAPI

    v621_mod = _get_tvg_v621()
    app = FastAPI(title="ProofGate-Live TVG SARIF Service", version=V622_POLICY_VERSION)
    app.include_router(build_tvg_live_fastapi_router())
    app.include_router(v621_mod.build_tvg_v62_fastapi_router())
    return app


def main_cli_tvg_live(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entrypoint for ProofGate-Live TVG v6.2.2/v6.2.1/v3.1/v3.0 AST & OASIS SARIF 2.1.0 auditing."""
    parser = argparse.ArgumentParser(
        prog="proofgate-live-tvg-sarif",
        description=(
            "ProofGate-Live TVG v6.2.2 Split-Conformal (q_hat=0.3569) / LOCO-CV (C_strong*=0.5943) "
            "& OASIS SARIF 2.1.0 Bridge"
        ),
    )
    parser.add_argument("--engine", choices=SUPPORTED_ENGINES, default=None)
    parser.add_argument(
        "--policy-profile",
        default=None,
        help=(
            "Optional calibrated policy profile: v31_default, v622_conformal_alpha005 (q_hat=0.3569), "
            "v622_loco_cv_cstrong (C_strong*=0.5943), v622_conformal_alpha0025, v621_soft_tau065"
        ),
    )
    parser.add_argument("--baseline-floor", default=None, help="Optional baseline floor preset (rc_sn, rc_sn_z2, auto)")
    parser.add_argument("--rc-z-mult", type=float, default=None, help="Optional Rousseeuw-Croux Sn z multiplier")
    parser.add_argument("--tau", type=float, default=None)
    parser.add_argument("--tau-mode", choices=("soft", "hard"), default=None)
    parser.add_argument("--c-threshold", type=float, default=None)
    parser.add_argument("--py-files", nargs="*", default=None, help="Python files to extract functions from")
    parser.add_argument("--input-json", default=None, help="JSON file with {'candidates': [...]} payload")
    parser.add_argument("--min-vs2", type=float, default=2.5)
    parser.add_argument("--json-out", default=None, help="Optional JSON verdict output path")
    parser.add_argument("--sarif-out", default=None, help="Optional OASIS SARIF 2.1.0 output path")
    parser.add_argument("--fail-on-block", action="store_true", help="Return exit code 1 when verdict is BLOCK")
    args = parser.parse_args(argv)

    candidates: List[Dict[str, Any]] = []
    if args.input_json:
        raw = json.loads(pathlib.Path(args.input_json).read_text(encoding="utf-8"))
        if isinstance(raw, dict) and "candidates" in raw:
            candidates.extend(raw["candidates"])
        elif isinstance(raw, list):
            candidates.extend(raw)
        else:
            raise ValueError("--input-json must contain a list or {'candidates': [...]} object.")
    if args.py_files:
        for fp in args.py_files:
            candidates.extend(extract_python_functions_from_file(pathlib.Path(fp)))
    if not candidates:
        v30 = _get_tvg_v30()
        candidates = [
            {
                "name": c.name,
                "source": c.source,
                "demand": c.demand,
                "role_tag": c.role_tag,
                "artifact_uri": "vitrin/proofgate_triadic_iai_vendi_gap_gate.py",
                "start_line": idx,
            }
            for idx, c in enumerate(v30.canonical_showcase_corpus(), start=1)
        ]

    req_payload: Dict[str, Any] = {
        "candidates": candidates,
        "min_vs2": args.min_vs2,
        "include_sarif": True,
    }
    if args.engine is not None:
        req_payload["engine"] = args.engine
    if args.policy_profile is not None:
        req_payload["policy_profile"] = args.policy_profile
    if args.baseline_floor is not None:
        req_payload["baseline_floor"] = args.baseline_floor
    if args.rc_z_mult is not None:
        req_payload["rc_z_mult"] = args.rc_z_mult
    if args.tau is not None:
        req_payload["tau"] = args.tau
    if args.tau_mode is not None:
        req_payload["tau_mode"] = args.tau_mode
    if args.c_threshold is not None:
        req_payload["sybil_clustering_threshold"] = args.c_threshold

    res = handle_tvg_live_ast_payload(req_payload)
    rendered_json = json.dumps(res, indent=2, sort_keys=True)
    assert_kural3_zero_chr36(rendered_json)
    if args.json_out:
        jp = pathlib.Path(args.json_out)
        jp.parent.mkdir(parents=True, exist_ok=True)
        jp.write_text(rendered_json + "\n", encoding="utf-8")
    if args.sarif_out and res.get("sarif_v210") is not None:
        s_txt = json.dumps(res["sarif_v210"], indent=2, sort_keys=True)
        assert_kural3_zero_chr36(s_txt)
        sp = pathlib.Path(args.sarif_out)
        sp.parent.mkdir(parents=True, exist_ok=True)
        sp.write_text(s_txt + "\n", encoding="utf-8")
    print(rendered_json)
    if args.fail_on_block and not res["passed"]:
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_tvg_live())
