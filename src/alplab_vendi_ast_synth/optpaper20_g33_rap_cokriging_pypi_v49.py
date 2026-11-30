#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.9.0 bridge to ProofGate Gate 3.3 OptPaper-20, RAP & ProbFaS Co-Kriging qVS_2."""
from __future__ import annotations

import pathlib
import sys

_HERE = pathlib.Path(__file__).resolve()
for _anc in [_HERE.parent, *_HERE.parents]:
    if (_anc / "proofgate" / "compass_g33_optpaper20_rap_cokriging_pypi_gate.py").exists():
        if str(_anc) not in sys.path:
            sys.path.insert(0, str(_anc))
        break

from proofgate.compass_g33_optpaper20_rap_cokriging_pypi_gate import (  # noqa: E402,F401
    GATE_SOURCE_G33,
    LIVE_ALPESS_VERON_CONSENSUS_SLICE_LEAN,
    MODULE_VERSION_G33,
    NEW_OPERATORS_4_G33_V49,
    OPERATOR_CORPUS_54_G33_V49,
    OPTPAPER_20_BENCHMARK_CASES,
    PROOFGATE_G33_VERSION,
    Gate33Finding,
    Gate33Report,
    ProbFaSCoKrigingVendiSelectorV49,
    ProofGateG33OptPaper20HardenedAuditor,
    RouteabilityAuditProtocolV49,
    assert_kural3_zero_chr36_g33,
    build_and_verify_pep427_wheel_smoke_v49,
    compute_54op_qvs_dual_vendi_spectrum_g33,
    konu4_g33_optpaper20_rap_cokriging_pypi_v49_gate_bps,
    main_cli_v49,
    run_full_g33_optpaper20_rap_cokriging_pypi_verification,
    run_optpaper20_g32_vs_g33_field_scan,
    run_rap_and_probfas_cokriging_benchmark_v49,
    strip_lean_comments_and_mask_literals_v33,
    verify_pure_ast_and_zero_dunder_gate_g33,
)

if __name__ == "__main__":
    raise SystemExit(main_cli_v49())
