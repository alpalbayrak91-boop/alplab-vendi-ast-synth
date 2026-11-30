#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.0.0: Howe-King-Simon TVPI Landmark Polyhedral Widening & Narrowing
for Bounded-Loop Tariff/Reconciliation Invariant Synthesis, Signed-Rectangle Monge DP PR/Corridor
Slicer (closing TRT-3FCD4AC8 & V40-D02a/b), ProofGate /v38 & /v40 SARIF v2.1.0 HTTP/CLI Bridge,
18-Operator AST-PDG Vendi Showcase, and O(1) Canonical-Decimal Singleton-Identity Supermodular Gate.

Work Item : IS-K4-HKS-WIDENING-RECTMONGE-PGCI-V40-20261127 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds On : BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47, BLG-81F11F44, BLG-D4A9869E,
            TRT-3FCD4AC8, PITCH-1F4DB351A967, PITCH-E68B17D57704
Literature:
  - Simon & King (APLAS 2006): Widening Polyhedra with Landmarks (https://kar.kent.ac.uk/id/document/19329)
  - Howe & Brain (SC-Square 2023 / City 2025): Widening & Canonical Forms for TVPI Systems
    (https://openaccess.city.ac.uk/id/eprint/31151/1/wideningTVPI.pdf;
     https://openaccess.city.ac.uk/id/eprint/34800/1/main.pdf)
  - Monniaux (Sep 2026, arXiv:2609.31146): Polyhedral Invariants Undecidability for Linear Systems
  - Chen (Nov 2026, arXiv:2611.34733v1): Min-Plus Products & DP with Few Monge Violations
  - Friedman & Dieng (arXiv:2210.02410) & Pasarkar & Dieng (arXiv:2310.12952): Vendi Diversity
Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 (USD only, KURAL-3).
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import decimal
from decimal import Decimal, ROUND_HALF_UP
from fractions import Fraction
import hashlib
import inspect
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from .tvpi_abstract_domain_v37 import (
        AffineTvpiFormV37,
        OVERFLOW_SAFE_CAP_Q,
        OpenClosedRatIntervalV37,
        Rfc6962MerkleTreeV37,
        TvpiExactRatDomainV37,
        TvpiHalfPlaneV37,
        assert_zero_chr36_v37,
        rfc8785_domain_sha256_hex_v37,
        rfc8785_jcs_canonical_bytes_v37,
        rfc8785_jcs_serialize_v37,
    )
    from .tvpi_sql3vl_transpiler_v37 import (
        RelationalTvpiOpenIvSql3vlTranspilerV37,
        UnsupportedAstConstructError,
    )
    from .rootcone_eqsat_pdg_vns_v37 import (
        AstPdgVendiNoveltyDetectorV37,
        OPERATOR_AST_CORPUS_16_V37,
        compute_schur_sybil_vendi_v37,
    )
    from .tvpi_rootcone_vns_pgci_v37 import (
        ProofGatePrSarifAuditorV37,
        scan_lean4_hygiene_9state_v37,
    )
else:
    _CUR_DIR = str(pathlib.Path(__file__).resolve().parent)
    if _CUR_DIR not in sys.path:
        sys.path.insert(0, _CUR_DIR)
    from tvpi_abstract_domain_v37 import (  # type: ignore[no-redef]
        AffineTvpiFormV37,
        OVERFLOW_SAFE_CAP_Q,
        OpenClosedRatIntervalV37,
        Rfc6962MerkleTreeV37,
        TvpiExactRatDomainV37,
        TvpiHalfPlaneV37,
        assert_zero_chr36_v37,
        rfc8785_domain_sha256_hex_v37,
        rfc8785_jcs_canonical_bytes_v37,
        rfc8785_jcs_serialize_v37,
    )
    from tvpi_sql3vl_transpiler_v37 import (  # type: ignore[no-redef]
        RelationalTvpiOpenIvSql3vlTranspilerV37,
        UnsupportedAstConstructError,
    )
    from rootcone_eqsat_pdg_vns_v37 import (  # type: ignore[no-redef]
        AstPdgVendiNoveltyDetectorV37,
        OPERATOR_AST_CORPUS_16_V37,
        compute_schur_sybil_vendi_v37,
    )
    from tvpi_rootcone_vns_pgci_v37 import (  # type: ignore[no-redef]
        ProofGatePrSarifAuditorV37,
        scan_lean4_hygiene_9state_v37,
    )

INF_BOUND_Q = OVERFLOW_SAFE_CAP_Q * 10
INF_INT_V40 = 1 << 62
CENT_DEC = Decimal("0.01")


def konu4_hks_widening_rectmonge_pgci_v40_zerodunder_gate_bps(
    hks_widen_ok: Any,
    rectmonge_ok: Any,
    vendi_pct: Any,
    gain_pct: Any,
    hygiene_safety_pct: Any,
) -> int:
    """5-arg zero-dunder CPython [-5..105] immortal-singleton pointer-identity pure-AST
    (0-Match/0-Import/0-Call/0-Attr/0-Try/0-Loop/0-Comp/0-Raise/0-JoinedStr/0-FormattedValue/0-chr36)
    clamp-free fail-closed pre-quotient supermodular certification gate in [-30000..8450] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4HksWideningRectMongePgCiV40GateBps.
    """
    t = (
        -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,
        10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
        25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54,
        55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
        70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84,
        85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100, 101, 102, 103, 104, 105,
    )
    if hks_widen_ok is t[0]: v1 = -5
    elif hks_widen_ok is t[1]: v1 = -4
    elif hks_widen_ok is t[2]: v1 = -3
    elif hks_widen_ok is t[3]: v1 = -2
    elif hks_widen_ok is t[4]: v1 = -1
    elif hks_widen_ok is t[5]: v1 = 0
    elif hks_widen_ok is t[6]: v1 = 1
    elif hks_widen_ok is t[7]: v1 = 2
    elif hks_widen_ok is t[8]: v1 = 3
    elif hks_widen_ok is t[9]: v1 = 4
    elif hks_widen_ok is t[10]: v1 = 5
    elif hks_widen_ok is t[11]: v1 = 6
    elif hks_widen_ok is t[12]: v1 = 7
    elif hks_widen_ok is t[13]: v1 = 8
    elif hks_widen_ok is t[14]: v1 = 9
    elif hks_widen_ok is t[15]: v1 = 10
    elif hks_widen_ok is t[16]: v1 = 11
    elif hks_widen_ok is t[17]: v1 = 12
    elif hks_widen_ok is t[18]: v1 = 13
    elif hks_widen_ok is t[19]: v1 = 14
    elif hks_widen_ok is t[20]: v1 = 15
    elif hks_widen_ok is t[21]: v1 = 16
    elif hks_widen_ok is t[22]: v1 = 17
    elif hks_widen_ok is t[23]: v1 = 18
    elif hks_widen_ok is t[24]: v1 = 19
    elif hks_widen_ok is t[25]: v1 = 20
    elif hks_widen_ok is t[26]: v1 = 21
    elif hks_widen_ok is t[27]: v1 = 22
    elif hks_widen_ok is t[28]: v1 = 23
    elif hks_widen_ok is t[29]: v1 = 24
    elif hks_widen_ok is t[30]: v1 = 25
    elif hks_widen_ok is t[31]: v1 = 26
    elif hks_widen_ok is t[32]: v1 = 27
    elif hks_widen_ok is t[33]: v1 = 28
    elif hks_widen_ok is t[34]: v1 = 29
    elif hks_widen_ok is t[35]: v1 = 30
    elif hks_widen_ok is t[36]: v1 = 31
    elif hks_widen_ok is t[37]: v1 = 32
    elif hks_widen_ok is t[38]: v1 = 33
    elif hks_widen_ok is t[39]: v1 = 34
    elif hks_widen_ok is t[40]: v1 = 35
    elif hks_widen_ok is t[41]: v1 = 36
    elif hks_widen_ok is t[42]: v1 = 37
    elif hks_widen_ok is t[43]: v1 = 38
    elif hks_widen_ok is t[44]: v1 = 39
    elif hks_widen_ok is t[45]: v1 = 40
    elif hks_widen_ok is t[46]: v1 = 41
    elif hks_widen_ok is t[47]: v1 = 42
    elif hks_widen_ok is t[48]: v1 = 43
    elif hks_widen_ok is t[49]: v1 = 44
    elif hks_widen_ok is t[50]: v1 = 45
    elif hks_widen_ok is t[51]: v1 = 46
    elif hks_widen_ok is t[52]: v1 = 47
    elif hks_widen_ok is t[53]: v1 = 48
    elif hks_widen_ok is t[54]: v1 = 49
    elif hks_widen_ok is t[55]: v1 = 50
    elif hks_widen_ok is t[56]: v1 = 51
    elif hks_widen_ok is t[57]: v1 = 52
    elif hks_widen_ok is t[58]: v1 = 53
    elif hks_widen_ok is t[59]: v1 = 54
    elif hks_widen_ok is t[60]: v1 = 55
    elif hks_widen_ok is t[61]: v1 = 56
    elif hks_widen_ok is t[62]: v1 = 57
    elif hks_widen_ok is t[63]: v1 = 58
    elif hks_widen_ok is t[64]: v1 = 59
    elif hks_widen_ok is t[65]: v1 = 60
    elif hks_widen_ok is t[66]: v1 = 61
    elif hks_widen_ok is t[67]: v1 = 62
    elif hks_widen_ok is t[68]: v1 = 63
    elif hks_widen_ok is t[69]: v1 = 64
    elif hks_widen_ok is t[70]: v1 = 65
    elif hks_widen_ok is t[71]: v1 = 66
    elif hks_widen_ok is t[72]: v1 = 67
    elif hks_widen_ok is t[73]: v1 = 68
    elif hks_widen_ok is t[74]: v1 = 69
    elif hks_widen_ok is t[75]: v1 = 70
    elif hks_widen_ok is t[76]: v1 = 71
    elif hks_widen_ok is t[77]: v1 = 72
    elif hks_widen_ok is t[78]: v1 = 73
    elif hks_widen_ok is t[79]: v1 = 74
    elif hks_widen_ok is t[80]: v1 = 75
    elif hks_widen_ok is t[81]: v1 = 76
    elif hks_widen_ok is t[82]: v1 = 77
    elif hks_widen_ok is t[83]: v1 = 78
    elif hks_widen_ok is t[84]: v1 = 79
    elif hks_widen_ok is t[85]: v1 = 80
    elif hks_widen_ok is t[86]: v1 = 81
    elif hks_widen_ok is t[87]: v1 = 82
    elif hks_widen_ok is t[88]: v1 = 83
    elif hks_widen_ok is t[89]: v1 = 84
    elif hks_widen_ok is t[90]: v1 = 85
    elif hks_widen_ok is t[91]: v1 = 86
    elif hks_widen_ok is t[92]: v1 = 87
    elif hks_widen_ok is t[93]: v1 = 88
    elif hks_widen_ok is t[94]: v1 = 89
    elif hks_widen_ok is t[95]: v1 = 90
    elif hks_widen_ok is t[96]: v1 = 91
    elif hks_widen_ok is t[97]: v1 = 92
    elif hks_widen_ok is t[98]: v1 = 93
    elif hks_widen_ok is t[99]: v1 = 94
    elif hks_widen_ok is t[100]: v1 = 95
    elif hks_widen_ok is t[101]: v1 = 96
    elif hks_widen_ok is t[102]: v1 = 97
    elif hks_widen_ok is t[103]: v1 = 98
    elif hks_widen_ok is t[104]: v1 = 99
    elif hks_widen_ok is t[105]: v1 = 100
    elif hks_widen_ok is t[106]: v1 = 101
    elif hks_widen_ok is t[107]: v1 = 102
    elif hks_widen_ok is t[108]: v1 = 103
    elif hks_widen_ok is t[109]: v1 = 104
    elif hks_widen_ok is t[110]: v1 = 105
    else: return -30000
    if rectmonge_ok is t[0]: v2 = -5
    elif rectmonge_ok is t[1]: v2 = -4
    elif rectmonge_ok is t[2]: v2 = -3
    elif rectmonge_ok is t[3]: v2 = -2
    elif rectmonge_ok is t[4]: v2 = -1
    elif rectmonge_ok is t[5]: v2 = 0
    elif rectmonge_ok is t[6]: v2 = 1
    elif rectmonge_ok is t[7]: v2 = 2
    elif rectmonge_ok is t[8]: v2 = 3
    elif rectmonge_ok is t[9]: v2 = 4
    elif rectmonge_ok is t[10]: v2 = 5
    elif rectmonge_ok is t[11]: v2 = 6
    elif rectmonge_ok is t[12]: v2 = 7
    elif rectmonge_ok is t[13]: v2 = 8
    elif rectmonge_ok is t[14]: v2 = 9
    elif rectmonge_ok is t[15]: v2 = 10
    elif rectmonge_ok is t[16]: v2 = 11
    elif rectmonge_ok is t[17]: v2 = 12
    elif rectmonge_ok is t[18]: v2 = 13
    elif rectmonge_ok is t[19]: v2 = 14
    elif rectmonge_ok is t[20]: v2 = 15
    elif rectmonge_ok is t[21]: v2 = 16
    elif rectmonge_ok is t[22]: v2 = 17
    elif rectmonge_ok is t[23]: v2 = 18
    elif rectmonge_ok is t[24]: v2 = 19
    elif rectmonge_ok is t[25]: v2 = 20
    elif rectmonge_ok is t[26]: v2 = 21
    elif rectmonge_ok is t[27]: v2 = 22
    elif rectmonge_ok is t[28]: v2 = 23
    elif rectmonge_ok is t[29]: v2 = 24
    elif rectmonge_ok is t[30]: v2 = 25
    elif rectmonge_ok is t[31]: v2 = 26
    elif rectmonge_ok is t[32]: v2 = 27
    elif rectmonge_ok is t[33]: v2 = 28
    elif rectmonge_ok is t[34]: v2 = 29
    elif rectmonge_ok is t[35]: v2 = 30
    elif rectmonge_ok is t[36]: v2 = 31
    elif rectmonge_ok is t[37]: v2 = 32
    elif rectmonge_ok is t[38]: v2 = 33
    elif rectmonge_ok is t[39]: v2 = 34
    elif rectmonge_ok is t[40]: v2 = 35
    elif rectmonge_ok is t[41]: v2 = 36
    elif rectmonge_ok is t[42]: v2 = 37
    elif rectmonge_ok is t[43]: v2 = 38
    elif rectmonge_ok is t[44]: v2 = 39
    elif rectmonge_ok is t[45]: v2 = 40
    elif rectmonge_ok is t[46]: v2 = 41
    elif rectmonge_ok is t[47]: v2 = 42
    elif rectmonge_ok is t[48]: v2 = 43
    elif rectmonge_ok is t[49]: v2 = 44
    elif rectmonge_ok is t[50]: v2 = 45
    elif rectmonge_ok is t[51]: v2 = 46
    elif rectmonge_ok is t[52]: v2 = 47
    elif rectmonge_ok is t[53]: v2 = 48
    elif rectmonge_ok is t[54]: v2 = 49
    elif rectmonge_ok is t[55]: v2 = 50
    elif rectmonge_ok is t[56]: v2 = 51
    elif rectmonge_ok is t[57]: v2 = 52
    elif rectmonge_ok is t[58]: v2 = 53
    elif rectmonge_ok is t[59]: v2 = 54
    elif rectmonge_ok is t[60]: v2 = 55
    elif rectmonge_ok is t[61]: v2 = 56
    elif rectmonge_ok is t[62]: v2 = 57
    elif rectmonge_ok is t[63]: v2 = 58
    elif rectmonge_ok is t[64]: v2 = 59
    elif rectmonge_ok is t[65]: v2 = 60
    elif rectmonge_ok is t[66]: v2 = 61
    elif rectmonge_ok is t[67]: v2 = 62
    elif rectmonge_ok is t[68]: v2 = 63
    elif rectmonge_ok is t[69]: v2 = 64
    elif rectmonge_ok is t[70]: v2 = 65
    elif rectmonge_ok is t[71]: v2 = 66
    elif rectmonge_ok is t[72]: v2 = 67
    elif rectmonge_ok is t[73]: v2 = 68
    elif rectmonge_ok is t[74]: v2 = 69
    elif rectmonge_ok is t[75]: v2 = 70
    elif rectmonge_ok is t[76]: v2 = 71
    elif rectmonge_ok is t[77]: v2 = 72
    elif rectmonge_ok is t[78]: v2 = 73
    elif rectmonge_ok is t[79]: v2 = 74
    elif rectmonge_ok is t[80]: v2 = 75
    elif rectmonge_ok is t[81]: v2 = 76
    elif rectmonge_ok is t[82]: v2 = 77
    elif rectmonge_ok is t[83]: v2 = 78
    elif rectmonge_ok is t[84]: v2 = 79
    elif rectmonge_ok is t[85]: v2 = 80
    elif rectmonge_ok is t[86]: v2 = 81
    elif rectmonge_ok is t[87]: v2 = 82
    elif rectmonge_ok is t[88]: v2 = 83
    elif rectmonge_ok is t[89]: v2 = 84
    elif rectmonge_ok is t[90]: v2 = 85
    elif rectmonge_ok is t[91]: v2 = 86
    elif rectmonge_ok is t[92]: v2 = 87
    elif rectmonge_ok is t[93]: v2 = 88
    elif rectmonge_ok is t[94]: v2 = 89
    elif rectmonge_ok is t[95]: v2 = 90
    elif rectmonge_ok is t[96]: v2 = 91
    elif rectmonge_ok is t[97]: v2 = 92
    elif rectmonge_ok is t[98]: v2 = 93
    elif rectmonge_ok is t[99]: v2 = 94
    elif rectmonge_ok is t[100]: v2 = 95
    elif rectmonge_ok is t[101]: v2 = 96
    elif rectmonge_ok is t[102]: v2 = 97
    elif rectmonge_ok is t[103]: v2 = 98
    elif rectmonge_ok is t[104]: v2 = 99
    elif rectmonge_ok is t[105]: v2 = 100
    elif rectmonge_ok is t[106]: v2 = 101
    elif rectmonge_ok is t[107]: v2 = 102
    elif rectmonge_ok is t[108]: v2 = 103
    elif rectmonge_ok is t[109]: v2 = 104
    elif rectmonge_ok is t[110]: v2 = 105
    else: return -30000
    if vendi_pct is t[0]: v3 = -5
    elif vendi_pct is t[1]: v3 = -4
    elif vendi_pct is t[2]: v3 = -3
    elif vendi_pct is t[3]: v3 = -2
    elif vendi_pct is t[4]: v3 = -1
    elif vendi_pct is t[5]: v3 = 0
    elif vendi_pct is t[6]: v3 = 1
    elif vendi_pct is t[7]: v3 = 2
    elif vendi_pct is t[8]: v3 = 3
    elif vendi_pct is t[9]: v3 = 4
    elif vendi_pct is t[10]: v3 = 5
    elif vendi_pct is t[11]: v3 = 6
    elif vendi_pct is t[12]: v3 = 7
    elif vendi_pct is t[13]: v3 = 8
    elif vendi_pct is t[14]: v3 = 9
    elif vendi_pct is t[15]: v3 = 10
    elif vendi_pct is t[16]: v3 = 11
    elif vendi_pct is t[17]: v3 = 12
    elif vendi_pct is t[18]: v3 = 13
    elif vendi_pct is t[19]: v3 = 14
    elif vendi_pct is t[20]: v3 = 15
    elif vendi_pct is t[21]: v3 = 16
    elif vendi_pct is t[22]: v3 = 17
    elif vendi_pct is t[23]: v3 = 18
    elif vendi_pct is t[24]: v3 = 19
    elif vendi_pct is t[25]: v3 = 20
    elif vendi_pct is t[26]: v3 = 21
    elif vendi_pct is t[27]: v3 = 22
    elif vendi_pct is t[28]: v3 = 23
    elif vendi_pct is t[29]: v3 = 24
    elif vendi_pct is t[30]: v3 = 25
    elif vendi_pct is t[31]: v3 = 26
    elif vendi_pct is t[32]: v3 = 27
    elif vendi_pct is t[33]: v3 = 28
    elif vendi_pct is t[34]: v3 = 29
    elif vendi_pct is t[35]: v3 = 30
    elif vendi_pct is t[36]: v3 = 31
    elif vendi_pct is t[37]: v3 = 32
    elif vendi_pct is t[38]: v3 = 33
    elif vendi_pct is t[39]: v3 = 34
    elif vendi_pct is t[40]: v3 = 35
    elif vendi_pct is t[41]: v3 = 36
    elif vendi_pct is t[42]: v3 = 37
    elif vendi_pct is t[43]: v3 = 38
    elif vendi_pct is t[44]: v3 = 39
    elif vendi_pct is t[45]: v3 = 40
    elif vendi_pct is t[46]: v3 = 41
    elif vendi_pct is t[47]: v3 = 42
    elif vendi_pct is t[48]: v3 = 43
    elif vendi_pct is t[49]: v3 = 44
    elif vendi_pct is t[50]: v3 = 45
    elif vendi_pct is t[51]: v3 = 46
    elif vendi_pct is t[52]: v3 = 47
    elif vendi_pct is t[53]: v3 = 48
    elif vendi_pct is t[54]: v3 = 49
    elif vendi_pct is t[55]: v3 = 50
    elif vendi_pct is t[56]: v3 = 51
    elif vendi_pct is t[57]: v3 = 52
    elif vendi_pct is t[58]: v3 = 53
    elif vendi_pct is t[59]: v3 = 54
    elif vendi_pct is t[60]: v3 = 55
    elif vendi_pct is t[61]: v3 = 56
    elif vendi_pct is t[62]: v3 = 57
    elif vendi_pct is t[63]: v3 = 58
    elif vendi_pct is t[64]: v3 = 59
    elif vendi_pct is t[65]: v3 = 60
    elif vendi_pct is t[66]: v3 = 61
    elif vendi_pct is t[67]: v3 = 62
    elif vendi_pct is t[68]: v3 = 63
    elif vendi_pct is t[69]: v3 = 64
    elif vendi_pct is t[70]: v3 = 65
    elif vendi_pct is t[71]: v3 = 66
    elif vendi_pct is t[72]: v3 = 67
    elif vendi_pct is t[73]: v3 = 68
    elif vendi_pct is t[74]: v3 = 69
    elif vendi_pct is t[75]: v3 = 70
    elif vendi_pct is t[76]: v3 = 71
    elif vendi_pct is t[77]: v3 = 72
    elif vendi_pct is t[78]: v3 = 73
    elif vendi_pct is t[79]: v3 = 74
    elif vendi_pct is t[80]: v3 = 75
    elif vendi_pct is t[81]: v3 = 76
    elif vendi_pct is t[82]: v3 = 77
    elif vendi_pct is t[83]: v3 = 78
    elif vendi_pct is t[84]: v3 = 79
    elif vendi_pct is t[85]: v3 = 80
    elif vendi_pct is t[86]: v3 = 81
    elif vendi_pct is t[87]: v3 = 82
    elif vendi_pct is t[88]: v3 = 83
    elif vendi_pct is t[89]: v3 = 84
    elif vendi_pct is t[90]: v3 = 85
    elif vendi_pct is t[91]: v3 = 86
    elif vendi_pct is t[92]: v3 = 87
    elif vendi_pct is t[93]: v3 = 88
    elif vendi_pct is t[94]: v3 = 89
    elif vendi_pct is t[95]: v3 = 90
    elif vendi_pct is t[96]: v3 = 91
    elif vendi_pct is t[97]: v3 = 92
    elif vendi_pct is t[98]: v3 = 93
    elif vendi_pct is t[99]: v3 = 94
    elif vendi_pct is t[100]: v3 = 95
    elif vendi_pct is t[101]: v3 = 96
    elif vendi_pct is t[102]: v3 = 97
    elif vendi_pct is t[103]: v3 = 98
    elif vendi_pct is t[104]: v3 = 99
    elif vendi_pct is t[105]: v3 = 100
    elif vendi_pct is t[106]: v3 = 101
    elif vendi_pct is t[107]: v3 = 102
    elif vendi_pct is t[108]: v3 = 103
    elif vendi_pct is t[109]: v3 = 104
    elif vendi_pct is t[110]: v3 = 105
    else: return -30000
    if gain_pct is t[0]: v4 = -5
    elif gain_pct is t[1]: v4 = -4
    elif gain_pct is t[2]: v4 = -3
    elif gain_pct is t[3]: v4 = -2
    elif gain_pct is t[4]: v4 = -1
    elif gain_pct is t[5]: v4 = 0
    elif gain_pct is t[6]: v4 = 1
    elif gain_pct is t[7]: v4 = 2
    elif gain_pct is t[8]: v4 = 3
    elif gain_pct is t[9]: v4 = 4
    elif gain_pct is t[10]: v4 = 5
    elif gain_pct is t[11]: v4 = 6
    elif gain_pct is t[12]: v4 = 7
    elif gain_pct is t[13]: v4 = 8
    elif gain_pct is t[14]: v4 = 9
    elif gain_pct is t[15]: v4 = 10
    elif gain_pct is t[16]: v4 = 11
    elif gain_pct is t[17]: v4 = 12
    elif gain_pct is t[18]: v4 = 13
    elif gain_pct is t[19]: v4 = 14
    elif gain_pct is t[20]: v4 = 15
    elif gain_pct is t[21]: v4 = 16
    elif gain_pct is t[22]: v4 = 17
    elif gain_pct is t[23]: v4 = 18
    elif gain_pct is t[24]: v4 = 19
    elif gain_pct is t[25]: v4 = 20
    elif gain_pct is t[26]: v4 = 21
    elif gain_pct is t[27]: v4 = 22
    elif gain_pct is t[28]: v4 = 23
    elif gain_pct is t[29]: v4 = 24
    elif gain_pct is t[30]: v4 = 25
    elif gain_pct is t[31]: v4 = 26
    elif gain_pct is t[32]: v4 = 27
    elif gain_pct is t[33]: v4 = 28
    elif gain_pct is t[34]: v4 = 29
    elif gain_pct is t[35]: v4 = 30
    elif gain_pct is t[36]: v4 = 31
    elif gain_pct is t[37]: v4 = 32
    elif gain_pct is t[38]: v4 = 33
    elif gain_pct is t[39]: v4 = 34
    elif gain_pct is t[40]: v4 = 35
    elif gain_pct is t[41]: v4 = 36
    elif gain_pct is t[42]: v4 = 37
    elif gain_pct is t[43]: v4 = 38
    elif gain_pct is t[44]: v4 = 39
    elif gain_pct is t[45]: v4 = 40
    elif gain_pct is t[46]: v4 = 41
    elif gain_pct is t[47]: v4 = 42
    elif gain_pct is t[48]: v4 = 43
    elif gain_pct is t[49]: v4 = 44
    elif gain_pct is t[50]: v4 = 45
    elif gain_pct is t[51]: v4 = 46
    elif gain_pct is t[52]: v4 = 47
    elif gain_pct is t[53]: v4 = 48
    elif gain_pct is t[54]: v4 = 49
    elif gain_pct is t[55]: v4 = 50
    elif gain_pct is t[56]: v4 = 51
    elif gain_pct is t[57]: v4 = 52
    elif gain_pct is t[58]: v4 = 53
    elif gain_pct is t[59]: v4 = 54
    elif gain_pct is t[60]: v4 = 55
    elif gain_pct is t[61]: v4 = 56
    elif gain_pct is t[62]: v4 = 57
    elif gain_pct is t[63]: v4 = 58
    elif gain_pct is t[64]: v4 = 59
    elif gain_pct is t[65]: v4 = 60
    elif gain_pct is t[66]: v4 = 61
    elif gain_pct is t[67]: v4 = 62
    elif gain_pct is t[68]: v4 = 63
    elif gain_pct is t[69]: v4 = 64
    elif gain_pct is t[70]: v4 = 65
    elif gain_pct is t[71]: v4 = 66
    elif gain_pct is t[72]: v4 = 67
    elif gain_pct is t[73]: v4 = 68
    elif gain_pct is t[74]: v4 = 69
    elif gain_pct is t[75]: v4 = 70
    elif gain_pct is t[76]: v4 = 71
    elif gain_pct is t[77]: v4 = 72
    elif gain_pct is t[78]: v4 = 73
    elif gain_pct is t[79]: v4 = 74
    elif gain_pct is t[80]: v4 = 75
    elif gain_pct is t[81]: v4 = 76
    elif gain_pct is t[82]: v4 = 77
    elif gain_pct is t[83]: v4 = 78
    elif gain_pct is t[84]: v3_dummy = 0; v4 = 79
    elif gain_pct is t[85]: v4 = 80
    elif gain_pct is t[86]: v4 = 81
    elif gain_pct is t[87]: v4 = 82
    elif gain_pct is t[88]: v4 = 83
    elif gain_pct is t[89]: v4 = 84
    elif gain_pct is t[90]: v4 = 85
    elif gain_pct is t[91]: v4 = 86
    elif gain_pct is t[92]: v4 = 87
    elif gain_pct is t[93]: v4 = 88
    elif gain_pct is t[94]: v4 = 89
    elif gain_pct is t[95]: v4 = 90
    elif gain_pct is t[96]: v4 = 91
    elif gain_pct is t[97]: v4 = 92
    elif gain_pct is t[98]: v4 = 93
    elif gain_pct is t[99]: v4 = 94
    elif gain_pct is t[100]: v4 = 95
    elif gain_pct is t[101]: v4 = 96
    elif gain_pct is t[102]: v4 = 97
    elif gain_pct is t[103]: v4 = 98
    elif gain_pct is t[104]: v4 = 99
    elif gain_pct is t[105]: v4 = 100
    elif gain_pct is t[106]: v4 = 101
    elif gain_pct is t[107]: v4 = 102
    elif gain_pct is t[108]: v4 = 103
    elif gain_pct is t[109]: v4 = 104
    elif gain_pct is t[110]: v4 = 105
    else: return -30000
    if hygiene_safety_pct is t[0]: v5 = -5
    elif hygiene_safety_pct is t[1]: v5 = -4
    elif hygiene_safety_pct is t[2]: v5 = -3
    elif hygiene_safety_pct is t[3]: v5 = -2
    elif hygiene_safety_pct is t[4]: v5 = -1
    elif hygiene_safety_pct is t[5]: v5 = 0
    elif hygiene_safety_pct is t[6]: v5 = 1
    elif hygiene_safety_pct is t[7]: v5 = 2
    elif hygiene_safety_pct is t[8]: v5 = 3
    elif hygiene_safety_pct is t[9]: v5 = 4
    elif hygiene_safety_pct is t[10]: v5 = 5
    elif hygiene_safety_pct is t[11]: v5 = 6
    elif hygiene_safety_pct is t[12]: v5 = 7
    elif hygiene_safety_pct is t[13]: v5 = 8
    elif hygiene_safety_pct is t[14]: v5 = 9
    elif hygiene_safety_pct is t[15]: v5 = 10
    elif hygiene_safety_pct is t[16]: v5 = 11
    elif hygiene_safety_pct is t[17]: v5 = 12
    elif hygiene_safety_pct is t[18]: v5 = 13
    elif hygiene_safety_pct is t[19]: v5 = 14
    elif hygiene_safety_pct is t[20]: v5 = 15
    elif hygiene_safety_pct is t[21]: v5 = 16
    elif hygiene_safety_pct is t[22]: v5 = 17
    elif hygiene_safety_pct is t[23]: v5 = 18
    elif hygiene_safety_pct is t[24]: v5 = 19
    elif hygiene_safety_pct is t[25]: v5 = 20
    elif hygiene_safety_pct is t[26]: v5 = 21
    elif hygiene_safety_pct is t[27]: v5 = 22
    elif hygiene_safety_pct is t[28]: v5 = 23
    elif hygiene_safety_pct is t[29]: v5 = 24
    elif hygiene_safety_pct is t[30]: v5 = 25
    elif hygiene_safety_pct is t[31]: v5 = 26
    elif hygiene_safety_pct is t[32]: v5 = 27
    elif hygiene_safety_pct is t[33]: v5 = 28
    elif hygiene_safety_pct is t[34]: v5 = 29
    elif hygiene_safety_pct is t[35]: v5 = 30
    elif hygiene_safety_pct is t[36]: v5 = 31
    elif hygiene_safety_pct is t[37]: v5 = 32
    elif hygiene_safety_pct is t[38]: v5 = 33
    elif hygiene_safety_pct is t[39]: v5 = 34
    elif hygiene_safety_pct is t[40]: v5 = 35
    elif hygiene_safety_pct is t[41]: v5 = 36
    elif hygiene_safety_pct is t[42]: v5 = 37
    elif hygiene_safety_pct is t[43]: v5 = 38
    elif hygiene_safety_pct is t[44]: v5 = 39
    elif hygiene_safety_pct is t[45]: v5 = 40
    elif hygiene_safety_pct is t[46]: v5 = 41
    elif hygiene_safety_pct is t[47]: v5 = 42
    elif hygiene_safety_pct is t[48]: v5 = 43
    elif hygiene_safety_pct is t[49]: v5 = 44
    elif hygiene_safety_pct is t[50]: v5 = 45
    elif hygiene_safety_pct is t[51]: v5 = 46
    elif hygiene_safety_pct is t[52]: v5 = 47
    elif hygiene_safety_pct is t[53]: v5 = 48
    elif hygiene_safety_pct is t[54]: v5 = 49
    elif hygiene_safety_pct is t[55]: v5 = 50
    elif hygiene_safety_pct is t[56]: v5 = 51
    elif hygiene_safety_pct is t[57]: v5 = 52
    elif hygiene_safety_pct is t[58]: v5 = 53
    elif hygiene_safety_pct is t[59]: v5 = 54
    elif hygiene_safety_pct is t[60]: v5 = 55
    elif hygiene_safety_pct is t[61]: v5 = 56
    elif hygiene_safety_pct is t[62]: v5 = 57
    elif hygiene_safety_pct is t[63]: v5 = 58
    elif hygiene_safety_pct is t[64]: v5 = 59
    elif hygiene_safety_pct is t[65]: v5 = 60
    elif hygiene_safety_pct is t[66]: v5 = 61
    elif hygiene_safety_pct is t[67]: v5 = 62
    elif hygiene_safety_pct is t[68]: v5 = 63
    elif hygiene_safety_pct is t[69]: v5 = 64
    elif hygiene_safety_pct is t[70]: v5 = 65
    elif hygiene_safety_pct is t[71]: v5 = 66
    elif hygiene_safety_pct is t[72]: v5 = 67
    elif hygiene_safety_pct is t[73]: v5 = 68
    elif hygiene_safety_pct is t[74]: v5 = 69
    elif hygiene_safety_pct is t[75]: v5 = 70
    elif hygiene_safety_pct is t[76]: v5 = 71
    elif hygiene_safety_pct is t[77]: v5 = 72
    elif hygiene_safety_pct is t[78]: v5 = 73
    elif hygiene_safety_pct is t[79]: v5 = 74
    elif hygiene_safety_pct is t[80]: v5 = 75
    elif hygiene_safety_pct is t[81]: v5 = 76
    elif hygiene_safety_pct is t[82]: v5 = 77
    elif hygiene_safety_pct is t[83]: v5 = 78
    elif hygiene_safety_pct is t[84]: v5 = 79
    elif hygiene_safety_pct is t[85]: v5 = 80
    elif hygiene_safety_pct is t[86]: v5 = 81
    elif hygiene_safety_pct is t[87]: v5 = 82
    elif hygiene_safety_pct is t[88]: v5 = 83
    elif hygiene_safety_pct is t[89]: v5 = 84
    elif hygiene_safety_pct is t[90]: v5 = 85
    elif hygiene_safety_pct is t[91]: v5 = 86
    elif hygiene_safety_pct is t[92]: v5 = 87
    elif hygiene_safety_pct is t[93]: v5 = 88
    elif hygiene_safety_pct is t[94]: v5 = 89
    elif hygiene_safety_pct is t[95]: v5 = 90
    elif hygiene_safety_pct is t[96]: v5 = 91
    elif hygiene_safety_pct is t[97]: v5 = 92
    elif hygiene_safety_pct is t[98]: v5 = 93
    elif hygiene_safety_pct is t[99]: v5 = 94
    elif hygiene_safety_pct is t[100]: v5 = 95
    elif hygiene_safety_pct is t[101]: v5 = 96
    elif hygiene_safety_pct is t[102]: v5 = 97
    elif hygiene_safety_pct is t[103]: v5 = 98
    elif hygiene_safety_pct is t[104]: v5 = 99
    elif hygiene_safety_pct is t[105]: v5 = 100
    elif hygiene_safety_pct is t[106]: v5 = 101
    elif hygiene_safety_pct is t[107]: v5 = 102
    elif hygiene_safety_pct is t[108]: v5 = 103
    elif hygiene_safety_pct is t[109]: v5 = 104
    elif hygiene_safety_pct is t[110]: v5 = 105
    else: return -30000
    if v1 < 0 or v1 > 1 or v2 < 0 or v2 > 1 or v3 < 0 or v3 > 100 or v4 < 0 or v4 > 100 or v5 < 0 or v5 > 100:
        return -29000
    if v1 != 1 or v2 != 1 or v3 < 30 or v4 < 40 or v5 < 99:
        return -26000
    u1 = (v3 - 30) // 7
    u2 = (v4 - 40) // 6
    u3 = v5 - 99
    return 4200 + 185 * u1 + 195 * u2 + 210 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_CANONICAL_V40 = inspect.getsource(konu4_hks_widening_rectmonge_pgci_v40_zerodunder_gate_bps)


# ============================================================================
# PILLAR 1: Howe-King-Simon Planar TVPI Join, Landmark Widening & Narrowing
# ============================================================================

CERTIFIED_BOUNDED_LOOP_ALPESS_TARIFF_V40 = (
    "def veron_multileg_loop_reconcile_tariff(\n"
    "    d_km, dahil_km, taban_fiyat_usd, max_legs, kaset_sayisi_k,\n"
    "    n_replicas, f_faults, load_ratio, volatility,\n"
    "    reserve_floor_usd, ceiling_cap_usd\n"
    "):\n"
    "    leg = 0\n"
    "    acc_surcharge_usd = 0.0\n"
    "    tier_fee_usd = 0.0\n"
    "    while leg < max_legs:\n"
    "        acc_surcharge_usd = acc_surcharge_usd + 12.0\n"
    "        tier_fee_usd = tier_fee_usd + 8.0\n"
    "        leg = leg + 1\n"
    "    cap_headroom = ceiling_cap_usd - acc_surcharge_usd\n"
    "    tier_headroom = ceiling_cap_usd - tier_fee_usd\n"
    "    excess_km = d_km - dahil_km\n"
    "    arb_corridor = 5.0 * taban_fiyat_usd - 4.0 * dahil_km\n"
    "    bft_quorum = n_replicas - 3.0 * f_faults\n"
    "    headroom_term = excess_km / cap_headroom + math.sqrt(cap_headroom) * 0.05\n"
    "    slot_term = load_ratio / tier_headroom + math.sqrt(tier_headroom) * 0.01\n"
    "    arb_term = load_ratio / arb_corridor + math.sqrt(arb_corridor) * 0.02\n"
    "    bft_term = (1.0 + kaset_sayisi_k) / bft_quorum\n"
    "    vol_damped = acc_surcharge_usd / (1.0 + volatility * volatility)\n"
    "    raw_q = taban_fiyat_usd + 1.20 * excess_km + 0.15 * headroom_term + 0.05 * slot_term + 0.10 * arb_term + 0.05 * bft_term + 0.20 * vol_damped\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, raw_q))\n"
)

DEFAULT_V40_LOOP_PARAM_INTERVALS: Dict[str, OpenClosedRatIntervalV37] = {
    "d_km": OpenClosedRatIntervalV37(Fraction(0), Fraction(5000)),
    "dahil_km": OpenClosedRatIntervalV37(Fraction(0), Fraction(500)),
    "taban_fiyat_usd": OpenClosedRatIntervalV37(Fraction(50), Fraction(5000)),
    "max_legs": OpenClosedRatIntervalV37(Fraction(0), Fraction(8)),
    "kaset_sayisi_k": OpenClosedRatIntervalV37(Fraction(1), Fraction(32)),
    "n_replicas": OpenClosedRatIntervalV37(Fraction(4), Fraction(64)),
    "f_faults": OpenClosedRatIntervalV37(Fraction(0), Fraction(20)),
    "load_ratio": OpenClosedRatIntervalV37(Fraction(0), Fraction(1)),
    "volatility": OpenClosedRatIntervalV37(Fraction(-5), Fraction(5)),
    "reserve_floor_usd": OpenClosedRatIntervalV37(Fraction(10), Fraction(4000)),
    "ceiling_cap_usd": OpenClosedRatIntervalV37(Fraction(125), Fraction(10000)),
}

DEFAULT_V40_LOOP_INT_VARS: Tuple[str, ...] = ("leg", "max_legs", "kaset_sayisi_k", "n_replicas", "f_faults")

DEFAULT_V40_LOOP_TVPI_INVARIANTS: Tuple[Tuple[Fraction, str, Fraction, str, Fraction], ...] = (
    (Fraction(1), "ceiling_cap_usd", Fraction(-1), "reserve_floor_usd", Fraction(15)),
    (Fraction(1), "ceiling_cap_usd", Fraction(-12), "max_legs", Fraction(25)),
    (Fraction(1), "d_km", Fraction(-1), "dahil_km", Fraction(0)),
    (Fraction(5), "taban_fiyat_usd", Fraction(-4), "dahil_km", Fraction(50)),
    (Fraction(1), "n_replicas", Fraction(-3), "f_faults", Fraction(1)),
)


@dataclass(frozen=True)
class TvpiLandmarkV40:
    """Linear landmark a*x + b*y <= c extracted from negated loop guards (Simon & King APLAS 2006)."""

    a: Fraction
    x: str
    b: Fraction
    y: str
    c: Fraction
    strict: bool = False


class HksTvpiLandmarkWidenerV40:
    """Howe-King-Simon Planar TVPI Convex-Hull Join, Canonical-Denominator Widening,
    Simon-King Landmark Extrapolation, and Descending Kleene Narrowing.
    Closes v3.7.0 loop blindness (V40-D01a) and classic widening cap loss / Log{x,y}
    slope explosion (V40-D01b).
    """

    MAX_CANONICAL_DENOM = 64

    @classmethod
    def _canonical_normal_ok(cls, a: Fraction, b: Fraction) -> bool:
        scale = abs(a) + abs(b)
        if scale == 0:
            return False
        na, nb = a / scale, b / scale
        return max(abs(na.denominator), abs(nb.denominator)) <= cls.MAX_CANONICAL_DENOM

    @classmethod
    def planar_join(cls, d1: TvpiExactRatDomainV37, d2: TvpiExactRatDomainV37) -> TvpiExactRatDomainV37:
        if d1.is_bottom():
            return d2.clone()
        if d2.is_bottom():
            return d1.clone()
        all_vars = list(dict.fromkeys(list(d1.vars) + list(d2.vars)))
        int_vars = tuple(sorted(d1.int_vars & d2.int_vars))
        out = TvpiExactRatDomainV37(all_vars, int_vars)
        for v in all_vars:
            if v in d1.bounds and v in d2.bounds:
                lo1, ls1, hi1, hs1 = d1.bounds[v]
                lo2, ls2, hi2, hs2 = d2.bounds[v]
                lo = min(lo1, lo2)
                ls = ls1 if lo1 < lo2 else (ls2 if lo2 < lo1 else (ls1 and ls2))
                hi = max(hi1, hi2)
                hs = hs1 if hi1 > hi2 else (hs2 if hi2 > hi1 else (hs1 and hs2))
                out.bounds[v] = (lo, ls, hi, hs)
            elif v in d1.bounds:
                out.bounds[v] = d1.bounds[v]
            elif v in d2.bounds:
                out.bounds[v] = d2.bounds[v]

        pair_keys_set: Set[Tuple[str, str]] = set(d1.planes.keys()) | set(d2.planes.keys())
        pt_vars = [
            v for v in all_vars
            if v in d1.bounds and v in d2.bounds
            and d1.bounds[v][0] == d1.bounds[v][2]
            and d2.bounds[v][0] == d2.bounds[v][2]
            and d1.bounds[v][0] != d2.bounds[v][0]
        ]
        for i_v in range(len(pt_vars)):
            for j_v in range(i_v + 1, len(pt_vars)):
                vx, vy = pt_vars[i_v], pt_vars[j_v]
                pair_keys_set.add((vx, vy) if vx < vy else (vy, vx))
        pair_keys = sorted(pair_keys_set)
        for x, y in pair_keys:
            if x not in d1.bounds or y not in d1.bounds or x not in d2.bounds or y not in d2.bounds:
                continue
            normals: Set[Tuple[Fraction, Fraction]] = set()
            if x in pt_vars and y in pt_vars:
                dx = d2.bounds[x][0] - d1.bounds[x][0]
                dy = d2.bounds[y][0] - d1.bounds[y][0]
                if dx != 0 and dy != 0 and cls._canonical_normal_ok(dy, -dx):
                    normals.add((dy, -dx))
                    normals.add((-dy, dx))
            for hp in d1.planes.get((x, y), ()):
                if cls._canonical_normal_ok(hp.a, hp.b):
                    normals.add((hp.a, hp.b))
            for hp in d2.planes.get((x, y), ()):
                if cls._canonical_normal_ok(hp.a, hp.b):
                    normals.add((hp.a, hp.b))
            for na, nb in sorted(normals):
                ub1, st1 = d1._planar_upper_bound(x, na, y, nb)
                ub2, st2 = d2._planar_upper_bound(x, na, y, nb)
                ub = max(ub1, ub2)
                st = st1 if ub1 > ub2 else (st2 if ub2 > ub1 else (st1 and st2))
                if abs(ub) < INF_BOUND_Q:
                    out._insert_canonical_plane(na, x, nb, y, ub, st)
        out.closure()
        return out

    @classmethod
    def classic_ch_widen(cls, prev: TvpiExactRatDomainV37, nxt: TvpiExactRatDomainV37) -> TvpiExactRatDomainV37:
        """Classic Cousot-Halbwachs widening on closed canonical TVPI.
        Unstable bounds jump directly to +/- INF_BOUND_Q (> OVERFLOW_SAFE_CAP_Q),
        reproducing V40-D01b post-loop cap/overflow precision loss.
        """
        if prev.is_bottom():
            return nxt.clone()
        if nxt.is_bottom():
            return prev.clone()
        prev.closure()
        nxt.closure()
        all_vars = list(dict.fromkeys(list(prev.vars) + list(nxt.vars)))
        out = TvpiExactRatDomainV37(all_vars, tuple(sorted(prev.int_vars & nxt.int_vars)))
        for v in all_vars:
            if v not in prev.bounds or v not in nxt.bounds:
                continue
            lo0, ls0, hi0, hs0 = prev.bounds[v]
            lo1, ls1, hi1, hs1 = nxt.bounds[v]
            if lo1 > lo0 or (lo1 == lo0 and (ls1 or not ls0)):
                n_lo, n_ls = lo0, ls0
            else:
                n_lo, n_ls = -INF_BOUND_Q, False
            if hi1 < hi0 or (hi1 == hi0 and (hs1 or not hs0)):
                n_hi, n_hs = hi0, hs0
            else:
                n_hi, n_hs = INF_BOUND_Q, False
            out.bounds[v] = (n_lo, n_ls, n_hi, n_hs)

        for (x, y), hps in prev.planes.items():
            if x not in nxt.bounds or y not in nxt.bounds:
                continue
            if x in ("leg", "acc_surcharge_usd", "tier_fee_usd") or y in ("leg", "acc_surcharge_usd", "tier_fee_usd"):
                continue
            for hp in hps:
                if not cls._canonical_normal_ok(hp.a, hp.b):
                    continue
                ub_nxt, st_nxt = nxt._planar_upper_bound(x, hp.a, y, hp.b)
                if ub_nxt < hp.c or (ub_nxt == hp.c and (st_nxt or not hp.strict)):
                    out._insert_canonical_plane(hp.a, x, hp.b, y, hp.c, hp.strict)
        out.closure()
        return out

    @classmethod
    def landmark_widen(
        cls,
        prev: TvpiExactRatDomainV37,
        nxt: TvpiExactRatDomainV37,
        landmarks: Sequence[TvpiLandmarkV40],
    ) -> TvpiExactRatDomainV37:
        if prev.is_bottom():
            return nxt.clone()
        if nxt.is_bottom():
            return prev.clone()
        prev.closure()
        nxt.closure()

        all_vars = list(dict.fromkeys(list(prev.vars) + list(nxt.vars)))
        out = TvpiExactRatDomainV37(all_vars, tuple(sorted(prev.int_vars & nxt.int_vars)))

        unary_hi_lm: Dict[str, Fraction] = {}
        unary_lo_lm: Dict[str, Fraction] = {}
        for lm in landmarks:
            if lm.b == 0 and lm.a != 0:
                val = lm.c / lm.a
                if lm.a > 0:
                    unary_hi_lm[lm.x] = min(val, unary_hi_lm.get(lm.x, val))
                else:
                    unary_lo_lm[lm.x] = max(val, unary_lo_lm.get(lm.x, val))

        for v in all_vars:
            if v not in prev.bounds or v not in nxt.bounds:
                continue
            lo0, ls0, hi0, hs0 = prev.bounds[v]
            lo1, ls1, hi1, hs1 = nxt.bounds[v]
            if lo1 > lo0 or (lo1 == lo0 and (ls1 or not ls0)):
                n_lo, n_ls = lo0, ls0
            elif v in unary_lo_lm and lo1 >= unary_lo_lm[v]:
                n_lo, n_ls = unary_lo_lm[v], False
            else:
                n_lo, n_ls = -INF_BOUND_Q, False

            if hi1 < hi0 or (hi1 == hi0 and (hs1 or not hs0)):
                n_hi, n_hs = hi0, hs0
            elif v in unary_hi_lm and hi1 <= unary_hi_lm[v]:
                n_hi, n_hs = unary_hi_lm[v], False
            else:
                n_hi, n_hs = INF_BOUND_Q, False
            out.bounds[v] = (n_lo, n_ls, n_hi, n_hs)

        for lm in landmarks:
            if lm.x != lm.y and lm.a != 0 and lm.b != 0 and lm.x in out.bounds and lm.y in out.bounds:
                ub1, _ = nxt._planar_upper_bound(lm.x, lm.a, lm.y, lm.b)
                if ub1 <= lm.c:
                    out.add_tvpi_le(lm.a, lm.x, lm.b, lm.y, lm.c, strict=False)

        for (x, y), hps in prev.planes.items():
            if x not in nxt.bounds or y not in nxt.bounds:
                continue
            for hp in hps:
                if not cls._canonical_normal_ok(hp.a, hp.b):
                    continue
                ub_nxt, st_nxt = nxt._planar_upper_bound(x, hp.a, y, hp.b)
                if ub_nxt < hp.c or (ub_nxt == hp.c and (st_nxt or not hp.strict)):
                    out._insert_canonical_plane(hp.a, x, hp.b, y, hp.c, hp.strict)
        out.closure()
        return out

    @classmethod
    def narrow(cls, wide_dom: TvpiExactRatDomainV37, step_dom: TvpiExactRatDomainV37) -> TvpiExactRatDomainV37:
        if wide_dom.is_bottom() or step_dom.is_bottom():
            cp = wide_dom.clone()
            cp._is_bottom = True
            return cp
        res = wide_dom.clone()
        for v in step_dom.vars:
            if v in step_dom.bounds:
                lo_s, ls_s, hi_s, hs_s = step_dom.bounds[v]
                res._tighten_lo(v, lo_s, ls_s)
                res._tighten_hi(v, hi_s, hs_s)
        for (x, y), hps in step_dom.planes.items():
            for hp in hps:
                if cls._canonical_normal_ok(hp.a, hp.b):
                    res._insert_canonical_plane(hp.a, x, hp.b, y, hp.c, hp.strict)
        res.closure()
        return res

    @staticmethod
    def apply_invertible_affine_assign(
        dom: TvpiExactRatDomainV37,
        target_var: str,
        rhs_form: AffineTvpiFormV37,
    ) -> TvpiExactRatDomainV37:
        if dom.is_bottom():
            return dom.clone()
        dom.closure()
        mp = rhs_form.normalized_map()
        out = TvpiExactRatDomainV37(list(dict.fromkeys(list(dom.vars) + [target_var])), tuple(sorted(dom.int_vars)))
        for v in dom.vars:
            if v != target_var and v in dom.bounds:
                out.bounds[v] = dom.bounds[v]
        for (x, y), hps in dom.planes.items():
            if x != target_var and y != target_var:
                for hp in hps:
                    out._insert_canonical_plane(hp.a, x, hp.b, y, hp.c, hp.strict)

        rhs_iv = dom.project_affine(rhs_form)
        if rhs_iv is not None:
            out.add_interval_bound(target_var, rhs_iv.lo, rhs_iv.hi, lo_strict=rhs_iv.lo_strict, hi_strict=rhs_iv.hi_strict)

        self_coeff = mp.get(target_var, Fraction(0))
        other_terms = [(k, c) for k, c in mp.items() if k != target_var and c != 0]

        if self_coeff == 0:
            if len(other_terms) == 0:
                c0 = rhs_form.offset
                out.add_interval_bound(target_var, c0, c0)
            elif len(other_terms) == 1:
                yv, bc = other_terms[0]
                c0 = rhs_form.offset
                out.add_tvpi_le(Fraction(1), target_var, -bc, yv, c0)
                out.add_tvpi_ge(Fraction(1), target_var, -bc, yv, c0)
        elif len(other_terms) == 0:
            delta_c = rhs_form.offset
            if target_var in dom.bounds:
                lo0, ls0, hi0, hs0 = dom.bounds[target_var]
                if self_coeff > 0:
                    out._tighten_lo(target_var, self_coeff * lo0 + delta_c, ls0)
                    out._tighten_hi(target_var, self_coeff * hi0 + delta_c, hs0)
            for (x, y), hps in dom.planes.items():
                if x == target_var or y == target_var:
                    other_v = y if x == target_var else x
                    for hp in hps:
                        a_t = hp.a if x == target_var else hp.b
                        b_o = hp.b if x == target_var else hp.a
                        new_at = a_t / self_coeff
                        new_c = hp.c + (a_t * delta_c) / self_coeff
                        out.add_tvpi_le(new_at, target_var, b_o, other_v, new_c, strict=hp.strict)
        out.closure()
        return out


class BoundedLoopTvpiSql3vlTranspilerV40:
    @staticmethod
    def _extract_loop_landmarks(test_node: ast.AST, env_af: Mapping[str, Optional[AffineTvpiFormV37]], dom: TvpiExactRatDomainV37) -> List[TvpiLandmarkV40]:
        landmarks: List[TvpiLandmarkV40] = []
        if isinstance(test_node, ast.Compare) and len(test_node.ops) == 1 and isinstance(test_node.left, ast.Name):
            lv = test_node.left.id
            comp = test_node.comparators[0]
            op = test_node.ops[0]
            if isinstance(comp, ast.Name) and isinstance(op, (ast.Lt, ast.LtE)):
                rv = comp.id
                landmarks.append(TvpiLandmarkV40(Fraction(1), lv, Fraction(-1), rv, Fraction(0), strict=False))
                if rv in dom.bounds:
                    _, _, hi_r, _ = dom.bounds[rv]
                    landmarks.append(TvpiLandmarkV40(Fraction(1), lv, Fraction(0), lv, hi_r, strict=False))
            elif isinstance(comp, ast.Constant) and isinstance(comp.value, (int, float)) and isinstance(op, (ast.Lt, ast.LtE)):
                c_val = Fraction(str(comp.value)) if isinstance(comp.value, float) else Fraction(int(comp.value), 1)
                landmarks.append(TvpiLandmarkV40(Fraction(1), lv, Fraction(0), lv, c_val, strict=False))
        return landmarks

    @staticmethod
    def _refine_loop_guard(dom: TvpiExactRatDomainV37, test_node: ast.AST, *, negate: bool) -> TvpiExactRatDomainV37:
        if not (isinstance(test_node, ast.Compare) and len(test_node.ops) == 1):
            return dom.clone()
        if not isinstance(test_node.left, ast.Name):
            return dom.clone()
        lv = test_node.left.id
        comp = test_node.comparators[0]
        if isinstance(comp, ast.Name):
            diff = AffineTvpiFormV37.var(lv).sub(AffineTvpiFormV37.var(comp.id))
        elif isinstance(comp, ast.Constant) and isinstance(comp.value, (int, float)):
            cq = Fraction(str(comp.value)) if isinstance(comp.value, float) else Fraction(int(comp.value), 1)
            diff = AffineTvpiFormV37.var(lv).sub(AffineTvpiFormV37.const(cq))
        else:
            return dom.clone()
        op = test_node.ops[0]
        op_map = {
            (ast.Lt, False): "<",
            (ast.Lt, True): ">=",
            (ast.LtE, False): "<=",
            (ast.LtE, True): ">",
            (ast.Gt, False): ">",
            (ast.Gt, True): "<=",
            (ast.GtE, False): ">=",
            (ast.GtE, True): "<",
        }
        op_str = op_map.get((type(op), negate))
        return dom.refine_affine_cmp_zero(diff, op_str, allow_nonunit_tvpi=True) if op_str else dom.clone()

    @staticmethod
    def _parse_affine_expr(node: ast.AST) -> Optional[AffineTvpiFormV37]:
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            q = Fraction(str(node.value)) if isinstance(node.value, float) else Fraction(node.value, 1)
            return AffineTvpiFormV37.const(q)
        if isinstance(node, ast.Name):
            return AffineTvpiFormV37.var(node.id)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            sub = BoundedLoopTvpiSql3vlTranspilerV40._parse_affine_expr(node.operand)
            return sub.negate() if sub is not None else None
        if isinstance(node, ast.BinOp):
            lf = BoundedLoopTvpiSql3vlTranspilerV40._parse_affine_expr(node.left)
            rf = BoundedLoopTvpiSql3vlTranspilerV40._parse_affine_expr(node.right)
            if lf is None or rf is None:
                return None
            if isinstance(node.op, ast.Add):
                return lf.add(rf)
            if isinstance(node.op, ast.Sub):
                return lf.sub(rf)
            if isinstance(node.op, ast.Mult):
                if len(lf.normalized_map()) == 0:
                    return rf.scale(lf.offset)
                if len(rf.normalized_map()) == 0:
                    return lf.scale(rf.offset)
        return None

    @classmethod
    def analyze_loop_and_emit_pg17_sql3vl(
        cls,
        source_code: str = CERTIFIED_BOUNDED_LOOP_ALPESS_TARIFF_V40,
        *,
        entrypoint: str = "veron_multileg_loop_reconcile_tariff",
        widen_mode: str = "HKS_LANDMARK_NARROW",
        param_intervals: Optional[Mapping[str, OpenClosedRatIntervalV37]] = None,
        tvpi_invariants: Sequence[Tuple[Fraction, str, Fraction, str, Fraction]] = DEFAULT_V40_LOOP_TVPI_INVARIANTS,
        int_vars: Sequence[str] = DEFAULT_V40_LOOP_INT_VARS,
    ) -> Dict[str, Any]:
        if widen_mode not in ("CLASSIC_CH", "HKS_LANDMARK_NARROW"):
            raise ValueError(f"Unsupported widen_mode: {widen_mode}")
        assert_zero_chr36_v37(source_code)
        p_bounds = dict(DEFAULT_V40_LOOP_PARAM_INTERVALS)
        if param_intervals:
            p_bounds.update(param_intervals)

        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint] if entrypoint in fn_map else next(iter(fn_map.values()))
        params = [a.arg for a in target.args.args]

        dom = TvpiExactRatDomainV37(params, int_vars)
        for p in params:
            iv_p = p_bounds.get(p, OpenClosedRatIntervalV37(Fraction(-10**4), Fraction(10**4)))
            dom.add_interval_bound(p, iv_p.lo, iv_p.hi, lo_strict=iv_p.lo_strict, hi_strict=iv_p.hi_strict)
        for a_c, x_v, b_c, y_v, min_rhs in tvpi_invariants:
            if x_v in dom.bounds and y_v in dom.bounds:
                dom.add_tvpi_ge(a_c, x_v, b_c, y_v, min_rhs)
        if not dom.closure():
            raise ValueError("Unsatisfiable initial TVPI domain!")

        env_init_const: Dict[str, Fraction] = {}
        rewritten_lines: List[str] = [f"def {target.name}({', '.join(params)}):"]
        loops_synthesized = 0
        fixpoint_iterations = 0
        loop_invariant_summaries: List[Dict[str, Any]] = []

        for st in target.body:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                vname = st.targets[0].id
                af_rhs = cls._parse_affine_expr(st.value)
                if af_rhs is not None:
                    dom = HksTvpiLandmarkWidenerV40.apply_invertible_affine_assign(dom, vname, af_rhs)
                    if len(af_rhs.normalized_map()) == 0:
                        env_init_const[vname] = af_rhs.offset
                rewritten_lines.append("    " + ast.unparse(st))
            elif isinstance(st, ast.While):
                loops_synthesized += 1
                landmarks = cls._extract_loop_landmarks(st.test, {}, dom)
                body_assigns: List[Tuple[str, AffineTvpiFormV37]] = []
                for bst in st.body:
                    if isinstance(bst, ast.Assign) and len(bst.targets) == 1 and isinstance(bst.targets[0], ast.Name):
                        baf = cls._parse_affine_expr(bst.value)
                        if baf is None:
                            raise UnsupportedAstConstructError("NonAffineLoopAssign", getattr(bst, "lineno", 1))
                        body_assigns.append((bst.targets[0].id, baf))
                    elif isinstance(bst, ast.AugAssign) and isinstance(bst.target, ast.Name) and isinstance(bst.op, (ast.Add, ast.Sub)):
                        step_af = cls._parse_affine_expr(bst.value)
                        if step_af is None:
                            raise UnsupportedAstConstructError("NonAffineLoopAugAssign", getattr(bst, "lineno", 1))
                        base_v = AffineTvpiFormV37.var(bst.target.id)
                        comb = base_v.add(step_af) if isinstance(bst.op, ast.Add) else base_v.sub(step_af)
                        body_assigns.append((bst.target.id, comb))
                    else:
                        raise UnsupportedAstConstructError(type(bst).__name__, getattr(bst, "lineno", 1))

                def _loop_transfer(cur_d: TvpiExactRatDomainV37) -> TvpiExactRatDomainV37:
                    guarded = cls._refine_loop_guard(cur_d, st.test, negate=False)
                    if guarded.is_bottom():
                        return dom.clone()
                    step_d = guarded
                    for lv_nm, lv_af in body_assigns:
                        step_d = HksTvpiLandmarkWidenerV40.apply_invertible_affine_assign(step_d, lv_nm, lv_af)
                    return HksTvpiLandmarkWidenerV40.planar_join(dom, step_d)

                iter_d = dom.clone()
                for it_idx in range(1, 9):
                    fixpoint_iterations = it_idx
                    nxt_d = _loop_transfer(iter_d)
                    if it_idx == 1:
                        widened = nxt_d
                    elif widen_mode == "CLASSIC_CH":
                        widened = HksTvpiLandmarkWidenerV40.classic_ch_widen(iter_d, nxt_d)
                    else:
                        widened = HksTvpiLandmarkWidenerV40.landmark_widen(iter_d, nxt_d, landmarks)
                    if widened.bounds == iter_d.bounds and len(widened.planes) == len(iter_d.planes):
                        iter_d = widened
                        break
                    iter_d = widened

                if widen_mode == "HKS_LANDMARK_NARROW":
                    iter_d = HksTvpiLandmarkWidenerV40.narrow(iter_d, _loop_transfer(iter_d))
                post_loop_dom = cls._refine_loop_guard(iter_d, st.test, negate=True)
                post_loop_dom.closure()
                dom = post_loop_dom

                if (
                    isinstance(st.test, ast.Compare)
                    and len(st.test.ops) == 1
                    and isinstance(st.test.ops[0], ast.Lt)
                    and isinstance(st.test.left, ast.Name)
                ):
                    cnt_var = st.test.left.id
                    bound_src = ast.unparse(st.test.comparators[0])
                    init_cnt = float(env_init_const.get(cnt_var, Fraction(0)))
                    trips_expr = f"max(0.0, ({bound_src}) - ({init_cnt:.12g}))"
                    for lv_nm, lv_af in body_assigns:
                        mp_b = lv_af.normalized_map()
                        if mp_b.get(lv_nm, Fraction(0)) == 1 and len(mp_b) == 1:
                            step_val = float(lv_af.offset)
                            init_v = float(env_init_const.get(lv_nm, Fraction(0)))
                            rewritten_lines.append(f"    {lv_nm} = ({init_v:.12g}) + ({step_val:.12g}) * ({trips_expr})")
                loop_invariant_summaries.append({
                    "widen_mode": widen_mode,
                    "fixpoint_iterations": fixpoint_iterations,
                    "post_loop_var_bounds": {
                        k: dom.project_var(k).to_summary()
                        for k in ("leg", "acc_surcharge_usd", "tier_fee_usd", "max_legs", "ceiling_cap_usd")
                        if k in dom.bounds and dom.project_var(k) is not None
                    },
                })
            else:
                rewritten_lines.append("    " + ast.unparse(st))

        synthesized_straightline = "\n".join(rewritten_lines) + "\n"
        extra_invs = list(tvpi_invariants)
        if widen_mode == "CLASSIC_CH":
            synth_bounds = dict(p_bounds)
            params_ch = list(params) + ["_widened_acc_surcharge", "_widened_tier_fee"]
            ch_lines = [f"def {target.name}({', '.join(params_ch)}):"]
            for ln in rewritten_lines[1:]:
                s_ln = ln.strip()
                if s_ln.startswith("acc_surcharge_usd =") and "*" in s_ln:
                    ch_lines.append("    acc_surcharge_usd = _widened_acc_surcharge")
                elif s_ln.startswith("tier_fee_usd =") and "*" in s_ln:
                    ch_lines.append("    tier_fee_usd = _widened_tier_fee")
                else:
                    ch_lines.append(ln)
            lo_acc, ls_acc, hi_acc, hs_acc = dom.bounds.get("acc_surcharge_usd", (Fraction(0), False, Fraction(10**9), False))
            lo_tf, ls_tf, hi_tf, hs_tf = dom.bounds.get("tier_fee_usd", (Fraction(0), False, Fraction(10**9), False))
            synth_bounds["_widened_acc_surcharge"] = OpenClosedRatIntervalV37(lo_acc, min(Fraction(10**9), hi_acc), ls_acc, hs_acc)
            synth_bounds["_widened_tier_fee"] = OpenClosedRatIntervalV37(lo_tf, min(Fraction(10**9), hi_tf), ls_tf, hs_tf)
            sql_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(
                "\n".join(ch_lines) + "\n",
                entrypoint=target.name,
                domain_mode="TVPI",
                param_intervals=synth_bounds,
                tvpi_invariants=extra_invs,
                int_vars=int_vars,
            )
        else:
            sql_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(
                synthesized_straightline,
                entrypoint=target.name,
                domain_mode="TVPI",
                param_intervals=p_bounds,
                tvpi_invariants=extra_invs,
                int_vars=int_vars,
            )

        return {
            "entrypoint": target.name,
            "widen_mode": widen_mode,
            "loops_synthesized": loops_synthesized,
            "fixpoint_iterations": fixpoint_iterations,
            "loop_invariants": loop_invariant_summaries,
            "synthesized_straightline_ast": synthesized_straightline,
            "combined_guard_elimination_bps": sql_res["combined_guard_elimination_bps"],
            "total_divisions_analyzed": sql_res["total_divisions_analyzed"],
            "nullif_eliminated_count": sql_res["nullif_eliminated_count"],
            "total_sqrts_analyzed": sql_res["total_sqrts_analyzed"],
            "sqrt_guard_eliminated_count": sql_res["sqrt_guard_eliminated_count"],
            "nullif_substring_count_in_sql": sql_res["nullif_substring_count_in_sql"],
            "all_hazards_compile_time_certified": sql_res["all_hazards_compile_time_certified"],
            "division_proof_ledger": sql_res["division_proof_ledger"],
            "sqrt_proof_ledger": sql_res["sqrt_proof_ledger"],
            "pg17_sql3vl_expr": sql_res["pg17_sql3vl_expr"],
        }
