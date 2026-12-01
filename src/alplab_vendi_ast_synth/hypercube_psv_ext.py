# SPDX-License-Identifier: MIT
"""Hypercube nonstar spectral bounds and PSV-style step verification helper.

Models induced hypercube subgraph spectral radius bounds for Q_n (n=3..6)
and verifies step-by-step formal conjecture obligations under bounded risk caps.
Currency in comments/strings strictly uses USD without symbol.
"""
from __future__ import annotations

import hashlib
import json
import math
from typing import Dict, List, Tuple


def hypercube_star_edge_count(n: int, k: int) -> int:
    """Number of edges in a Hamming star of radius k in Q_n (sum_{j=0}^{k-1} C(n, j))."""
    if n < 1 or k < 1 or k > n:
        raise ValueError("Invalid hypercube star parameters")
    total = 0
    comb = 1
    for j in range(k):
        total += comb
        comb = comb * (n - j) // (j + 1)
    return total


def spectral_radius_upper_bound_q(n: int, edge_count: int) -> float:
    """Simple upper bound sqrt(2 * |E|) for adjacency spectral radius of a graph."""
    if n < 1 or edge_count < 0:
        raise ValueError("Invalid graph parameters")
    return math.sqrt(2.0 * float(edge_count))


def verify_psv_step_trace(steps: List[Tuple[str, bool, int]], max_risk_bps: int = 2500) -> Dict[str, object]:
    """Verifies each proof/check step and enforces a bounded risk budget in basis points."""
    if max_risk_bps < 0:
        raise ValueError("max_risk_bps must be non-negative")
    passed_steps = 0
    accumulated_risk_bps = 0
    step_records: List[Dict[str, object]] = []
    for name, ok, risk_bps in steps:
        if risk_bps < 0:
            raise ValueError("Step risk_bps must be non-negative")
        accumulated_risk_bps += risk_bps
        step_ok = bool(ok) and (accumulated_risk_bps <= max_risk_bps)
        if step_ok:
            passed_steps += 1
        step_records.append({
            "step": name,
            "ok": step_ok,
            "cum_risk_bps": accumulated_risk_bps,
        })
    result = {
        "total_steps": len(steps),
        "passed_steps": passed_steps,
        "all_passed": passed_steps == len(steps),
        "cum_risk_bps": accumulated_risk_bps,
        "max_risk_bps": max_risk_bps,
        "marginal_cost_usd": 0.0,
        "steps": step_records,
    }
    result["sha256"] = hashlib.sha256(
        json.dumps(result, sort_keys=True).encode("utf-8")
    ).hexdigest()
    return result
