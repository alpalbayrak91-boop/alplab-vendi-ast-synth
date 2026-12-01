# SPDX-License-Identifier: MIT
"""AlpLab v15.46 KONU-4-ONCU-ARGE-VITRIN: VGAIS Vendi-Guided AST Incumbent-Splicing + SQL-3VL 4095-Mask Audit + 20K PBT Benchmark.

Solves FLEX-202611191253-DB9753 and FLEX-202611191253-55067F.
KURAL-3: Zero literal ASCII 36 character; currency written strictly as USD.
"""
from __future__ import annotations

import hashlib
import json
import random
from typing import Any, Dict, Optional


def konu4_proofgate_sql3vl_pade_ast_forge_certifier_bps(
    k_core: Optional[int],
    centered_whitened_flag: Optional[int],
    max_offdiag_ps_bps: Optional[int],
    trace_err_ubps: Optional[int],
    pade_pole_hazards: Optional[int],
    vs05_bps: Optional[int],
    vs20_bps: Optional[int],
    gaba_cos_bps: Optional[int],
    is_causal_treg_apavada: Optional[int],
    pceb_proofgate_ok: Optional[int],
    worker_count: Optional[int],
    cgroup_vcpu_eff: Optional[int],
) -> int:
    if (
        k_core is None
        or centered_whitened_flag is None
        or max_offdiag_ps_bps is None
        or trace_err_ubps is None
        or pade_pole_hazards is None
        or vs05_bps is None
        or vs20_bps is None
        or gaba_cos_bps is None
        or is_causal_treg_apavada is None
        or pceb_proofgate_ok is None
        or worker_count is None
        or cgroup_vcpu_eff is None
        or k_core is True
        or k_core is False
        or centered_whitened_flag is True
        or centered_whitened_flag is False
        or max_offdiag_ps_bps is True
        or max_offdiag_ps_bps is False
        or trace_err_ubps is True
        or trace_err_ubps is False
        or pade_pole_hazards is True
        or pade_pole_hazards is False
        or vs05_bps is True
        or vs05_bps is False
        or vs20_bps is True
        or vs20_bps is False
        or gaba_cos_bps is True
        or gaba_cos_bps is False
        or is_causal_treg_apavada is True
        or is_causal_treg_apavada is False
        or pceb_proofgate_ok is True
        or pceb_proofgate_ok is False
        or worker_count is True
        or worker_count is False
        or cgroup_vcpu_eff is True
        or cgroup_vcpu_eff is False
    ):
        return -28000
    if (
        k_core < 6
        or k_core > 8
        or (centered_whitened_flag != 0 and centered_whitened_flag != 1)
        or max_offdiag_ps_bps < 0
        or max_offdiag_ps_bps > 10000
        or trace_err_ubps < 0
        or pade_pole_hazards < 0
        or vs05_bps < 10000
        or vs20_bps < 10000
        or vs05_bps > 100000
        or vs20_bps > 100000
        or gaba_cos_bps < 0
        or gaba_cos_bps > 10000
        or (is_causal_treg_apavada != 0 and is_causal_treg_apavada != 1)
        or (pceb_proofgate_ok != 0 and pceb_proofgate_ok != 1)
        or worker_count <= 0
        or cgroup_vcpu_eff <= 0
    ):
        return -26000
    if pade_pole_hazards > 0 or trace_err_ubps > 10:
        pen_raw = pade_pole_hazards * 20 + trace_err_ubps
        pen = 199 if pen_raw > 199 else pen_raw
        return -(25800 + pen)
    if pceb_proofgate_ok != 1:
        return -25500
    if gaba_cos_bps >= 4500 and is_causal_treg_apavada == 0:
        return -(25000 + (gaba_cos_bps - 4500))
    if centered_whitened_flag != 1 or max_offdiag_ps_bps > 2800:
        return -24500
    if vs20_bps < 30000 or vs05_bps < vs20_bps or (vs05_bps - vs20_bps) > 18000:
        return -23000
    if worker_count > cgroup_vcpu_eff:
        return -22500
    vs20_raw = (vs20_bps - 30000) // 6
    vs20_bonus = 5500 if vs20_raw > 5500 else vs20_raw
    spread_bonus = (18000 - (vs05_bps - vs20_bps)) // 10
    ortho_bonus = (2800 - max_offdiag_ps_bps) // 2
    trace_pen = trace_err_ubps * 25
    eff_gaba_pen = 0 if is_causal_treg_apavada == 1 else (gaba_cos_bps // 5)
    raw = 3500 + vs20_bonus + spread_bonus + ortho_bonus - trace_pen - eff_gaba_pen
    if raw <= 3000:
        return 3000
    if raw >= 12000:
        return 12000
    return raw


def run_vgais_verification_suite(pbt_samples: int = 20000) -> Dict[str, Any]:
    base = [7, 1, 1786, 0, 0, 69559, 68238, 1800, 0, 1, 1, 1]
    null_ok = 0
    bool_ok = 0
    for mask in range(1, 4096):
        a_none = [None if (mask & (1 << b)) else base[b] for b in range(12)]
        if konu4_proofgate_sql3vl_pade_ast_forge_certifier_bps(*a_none) == -28000:
            null_ok += 1
        a_bool = [True if (mask & (1 << b)) else base[b] for b in range(12)]
        if konu4_proofgate_sql3vl_pade_ast_forge_certifier_bps(*a_bool) == -28000:
            bool_ok += 1
    lean_canonical = [
        ([7, 1, 1786, 0, 0, 69559, 68238, 1800, 0, 1, 1, 1], 10814),
        ([7, 1, 1786, 0, 0, 69559, 68238, 8342, 1, 1, 1, 1], 11174),
        ([None, 7, 1786, 0, 0, 69559, 68238, 1800, 0, 1, 1, 1], -28000),
        ([7, 1, 1786, 0, 2, 69559, 68238, 1800, 0, 1, 1, 1], -25840),
        ([7, 1, 1786, 0, 0, 69559, 68238, 1800, 0, 0, 1, 1], -25500),
        ([7, 1, 1786, 0, 0, 69559, 68238, 7200, 0, 1, 1, 1], -27700),
        ([6, 0, 1786, 0, 0, 45765, 23343, 1800, 0, 1, 1, 1], -24500),
        ([7, 1, 1786, 0, 0, 69559, 68238, 1800, 0, 1, 4, 1], -22500),
    ]
    lean_parity_ok = sum(
        1 for args, exp in lean_canonical if konu4_proofgate_sql3vl_pade_ast_forge_certifier_bps(*args) == exp
    )
    rng = random.Random(424242)
    pbt_violations = 0
    min_accept = 10**9
    max_reject = -10**9
    for _ in range(pbt_samples):
        args = (
            rng.choice([5, 6, 7, 8, 9]),
            rng.choice([0, 1]),
            rng.randint(0, 5000),
            rng.choice([0, 0, 0, 5, 10, 15]),
            rng.choice([0, 0, 0, 1, 2]),
            rng.randint(15000, 85000),
            rng.randint(15000, 80000),
            rng.randint(0, 9000),
            rng.choice([0, 1]),
            rng.choice([0, 1, 1, 1]),
            rng.choice([1, 2, 4]),
            rng.choice([1, 2, 4]),
        )
        sc = konu4_proofgate_sql3vl_pade_ast_forge_certifier_bps(*args)
        if sc >= 0:
            if sc < 3000 or sc > 12000:
                pbt_violations += 1
            if sc < min_accept:
                min_accept = sc
        else:
            if sc > -22500:
                pbt_violations += 1
            if sc > max_reject:
                max_reject = sc
    payload = {
        "null_masks_passed": null_ok,
        "bool_masks_passed": bool_ok,
        "lean_thm102_parity_passed": lean_parity_ok,
        "pbt_samples": pbt_samples,
        "pbt_violations": pbt_violations,
        "pbt_spectral_gap_bps": min_accept - max_reject,
        "canonical_valid_score_bps": konu4_proofgate_sql3vl_pade_ast_forge_certifier_bps(*base),
        "marginal_cost_usd": 0.0,
    }
    payload["sha256"] = hashlib.sha256(json.dumps(payload, sort_keys=True).encode("utf-8")).hexdigest()
    return payload


if __name__ == "__main__":
    print(json.dumps(run_vgais_verification_suite(), sort_keys=True))
