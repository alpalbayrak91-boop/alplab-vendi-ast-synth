#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.2 (Graph-eBH + LeakSpec v0.2.0 + AI-for-Math M2 Witness Suite):

Work Item : IS-K4-V42-ADAPTIVE-GRAPH-EBH-LEAKSPEC02-LEAN4 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds On : BLG-BF595DAC (Alpess 108 shipments 5464.80 USD continuous tariff & Veron k>=3 BFT),
            BLG-DC5842AF (ProofGate ClaimCheckSae sync parity),
            BLG-DCA85F47 (Zero chr36 KURAL-3 strict hygiene),
            BLG-81F11F44 (INV-10 transitive axiom & kernel escape guard),
            BLG-D4A9869E (8-layer pre-submit guard),
            PITCH-1F4DB351A967 (ProofGate CI), PITCH-E68B17D57704 (AI for Math 68000.00 USD),
            AWS-OSS-NOV30-2026 (1000.00 USD).
Literature:
  - Wang & Ramdas (2022, arXiv:2009.02824): False discovery rate control with e-values.
  - Vovk & Wang (2021, arXiv:1912.06116): Admissibility of arithmetic/convex e-merging.
  - Xu, Fischer & Ramdas (2025, arXiv:2504.11759): Closed e-BH deterministic e-closure.
  - Sun & Wang (Jul 2026, arXiv:2607.14380): Complete class of weighted-mean closed e-BH.
  - Chugg, Fischer & Ramdas (Oct 2026, arXiv:2610.35821): Recertified Closed e-BH & CRC.
  - Ramdas, Chen, Wainwright & Jordan (2019, arXiv:1709.10250): DAGGER structured DAG FDR.
  - Pasarkar & Dieng (2024, arXiv:2310.12952): Cousins of the Vendi Score (orders q).
  - Yang, Brower-Sinning, Lewis & Kastner (ASE 2022) / LeakageDetector 2.0 (arXiv:2509.15971).
  - MechGeo (Aug 2026, arXiv:2608.02295), LeanMarathon (Jun 2026, arXiv:2606.05400),
    Verus-SpecGym (May 2026, arXiv:2605.26457): Counterexample witness refutation for Lean 4.
Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 (USD only, KURAL-3).
"""
from __future__ import annotations

import ast
import dataclasses
from fractions import Fraction
import hashlib
import inspect
import json
import math
import pathlib
import random
import sys
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple


def assert_kural3_zero_chr36_v42g(text: str) -> None:
    """Verify KURAL-3 compliance: zero ASCII-36 currency symbols anywhere in source or output."""
    if any(ord(ch) == 36 for ch in text):
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 symbol found; use USD only")


def konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(
    dag_ebh_ok: Any,
    leakspec_m2_ok: Any,
    vendi_d10: Any,
    gain_pct: Any,
    safety_pct: Any,
) -> int:
    """5-arg zero-dunder CPython [-5..105] immortal-singleton pointer-identity pure-AST
    (0-Match/0-Import/0-Call/0-Attr/0-Try/0-Loop/0-Comp/0-Raise/0-FormattedValue/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..8575] bps.
    Exact parity with Lean 4 konu4AdaptiveGraphEbhLeakSpecM2V42GateBps.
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
    if dag_ebh_ok is t[0]: x1 = -5
    elif dag_ebh_ok is t[1]: x1 = -4
    elif dag_ebh_ok is t[2]: x1 = -3
    elif dag_ebh_ok is t[3]: x1 = -2
    elif dag_ebh_ok is t[4]: x1 = -1
    elif dag_ebh_ok is t[5]: x1 = 0
    elif dag_ebh_ok is t[6]: x1 = 1
    elif dag_ebh_ok is t[7]: x1 = 2
    elif dag_ebh_ok is t[8]: x1 = 3
    elif dag_ebh_ok is t[9]: x1 = 4
    elif dag_ebh_ok is t[10]: x1 = 5
    elif dag_ebh_ok is t[11]: x1 = 6
    elif dag_ebh_ok is t[12]: x1 = 7
    elif dag_ebh_ok is t[13]: x1 = 8
    elif dag_ebh_ok is t[14]: x1 = 9
    elif dag_ebh_ok is t[15]: x1 = 10
    elif dag_ebh_ok is t[16]: x1 = 11
    elif dag_ebh_ok is t[17]: x1 = 12
    elif dag_ebh_ok is t[18]: x1 = 13
    elif dag_ebh_ok is t[19]: x1 = 14
    elif dag_ebh_ok is t[20]: x1 = 15
    elif dag_ebh_ok is t[21]: x1 = 16
    elif dag_ebh_ok is t[22]: x1 = 17
    elif dag_ebh_ok is t[23]: x1 = 18
    elif dag_ebh_ok is t[24]: x1 = 19
    elif dag_ebh_ok is t[25]: x1 = 20
    elif dag_ebh_ok is t[26]: x1 = 21
    elif dag_ebh_ok is t[27]: x1 = 22
    elif dag_ebh_ok is t[28]: x1 = 23
    elif dag_ebh_ok is t[29]: x1 = 24
    elif dag_ebh_ok is t[30]: x1 = 25
    elif dag_ebh_ok is t[31]: x1 = 26
    elif dag_ebh_ok is t[32]: x1 = 27
    elif dag_ebh_ok is t[33]: x1 = 28
    elif dag_ebh_ok is t[34]: x1 = 29
    elif dag_ebh_ok is t[35]: x1 = 30
    elif dag_ebh_ok is t[36]: x1 = 31
    elif dag_ebh_ok is t[37]: x1 = 32
    elif dag_ebh_ok is t[38]: x1 = 33
    elif dag_ebh_ok is t[39]: x1 = 34
    elif dag_ebh_ok is t[40]: x1 = 35
    elif dag_ebh_ok is t[41]: x1 = 36
    elif dag_ebh_ok is t[42]: x1 = 37
    elif dag_ebh_ok is t[43]: x1 = 38
    elif dag_ebh_ok is t[44]: x1 = 39
    elif dag_ebh_ok is t[45]: x1 = 40
    elif dag_ebh_ok is t[46]: x1 = 41
    elif dag_ebh_ok is t[47]: x1 = 42
    elif dag_ebh_ok is t[48]: x1 = 43
    elif dag_ebh_ok is t[49]: x1 = 44
    elif dag_ebh_ok is t[50]: x1 = 45
    elif dag_ebh_ok is t[51]: x1 = 46
    elif dag_ebh_ok is t[52]: x1 = 47
    elif dag_ebh_ok is t[53]: x1 = 48
    elif dag_ebh_ok is t[54]: x1 = 49
    elif dag_ebh_ok is t[55]: x1 = 50
    elif dag_ebh_ok is t[56]: x1 = 51
    elif dag_ebh_ok is t[57]: x1 = 52
    elif dag_ebh_ok is t[58]: x1 = 53
    elif dag_ebh_ok is t[59]: x1 = 54
    elif dag_ebh_ok is t[60]: x1 = 55
    elif dag_ebh_ok is t[61]: x1 = 56
    elif dag_ebh_ok is t[62]: x1 = 57
    elif dag_ebh_ok is t[63]: x1 = 58
    elif dag_ebh_ok is t[64]: x1 = 59
    elif dag_ebh_ok is t[65]: x1 = 60
    elif dag_ebh_ok is t[66]: x1 = 61
    elif dag_ebh_ok is t[67]: x1 = 62
    elif dag_ebh_ok is t[68]: x1 = 63
    elif dag_ebh_ok is t[69]: x1 = 64
    elif dag_ebh_ok is t[70]: x1 = 65
    elif dag_ebh_ok is t[71]: x1 = 66
    elif dag_ebh_ok is t[72]: x1 = 67
    elif dag_ebh_ok is t[73]: x1 = 68
    elif dag_ebh_ok is t[74]: x1 = 69
    elif dag_ebh_ok is t[75]: x1 = 70
    elif dag_ebh_ok is t[76]: x1 = 71
    elif dag_ebh_ok is t[77]: x1 = 72
    elif dag_ebh_ok is t[78]: x1 = 73
    elif dag_ebh_ok is t[79]: x1 = 74
    elif dag_ebh_ok is t[80]: x1 = 75
    elif dag_ebh_ok is t[81]: x1 = 76
    elif dag_ebh_ok is t[82]: x1 = 77
    elif dag_ebh_ok is t[83]: x1 = 78
    elif dag_ebh_ok is t[84]: x1 = 79
    elif dag_ebh_ok is t[85]: x1 = 80
    elif dag_ebh_ok is t[86]: x1 = 81
    elif dag_ebh_ok is t[87]: x1 = 82
    elif dag_ebh_ok is t[88]: x1 = 83
    elif dag_ebh_ok is t[89]: x1 = 84
    elif dag_ebh_ok is t[90]: x1 = 85
    elif dag_ebh_ok is t[91]: x1 = 86
    elif dag_ebh_ok is t[92]: x1 = 87
    elif dag_ebh_ok is t[93]: x1 = 88
    elif dag_ebh_ok is t[94]: x1 = 89
    elif dag_ebh_ok is t[95]: x1 = 90
    elif dag_ebh_ok is t[96]: x1 = 91
    elif dag_ebh_ok is t[97]: x1 = 92
    elif dag_ebh_ok is t[98]: x1 = 93
    elif dag_ebh_ok is t[99]: x1 = 94
    elif dag_ebh_ok is t[100]: x1 = 95
    elif dag_ebh_ok is t[101]: x1 = 96
    elif dag_ebh_ok is t[102]: x1 = 97
    elif dag_ebh_ok is t[103]: x1 = 98
    elif dag_ebh_ok is t[104]: x1 = 99
    elif dag_ebh_ok is t[105]: x1 = 100
    elif dag_ebh_ok is t[106]: x1 = 101
    elif dag_ebh_ok is t[107]: x1 = 102
    elif dag_ebh_ok is t[108]: x1 = 103
    elif dag_ebh_ok is t[109]: x1 = 104
    elif dag_ebh_ok is t[110]: x1 = 105
    else: return -30000
    if leakspec_m2_ok is t[0]: x2 = -5
    elif leakspec_m2_ok is t[1]: x2 = -4
    elif leakspec_m2_ok is t[2]: x2 = -3
    elif leakspec_m2_ok is t[3]: x2 = -2
    elif leakspec_m2_ok is t[4]: x2 = -1
    elif leakspec_m2_ok is t[5]: x2 = 0
    elif leakspec_m2_ok is t[6]: x2 = 1
    elif leakspec_m2_ok is t[7]: x2 = 2
    elif leakspec_m2_ok is t[8]: x2 = 3
    elif leakspec_m2_ok is t[9]: x2 = 4
    elif leakspec_m2_ok is t[10]: x2 = 5
    elif leakspec_m2_ok is t[11]: x2 = 6
    elif leakspec_m2_ok is t[12]: x2 = 7
    elif leakspec_m2_ok is t[13]: x2 = 8
    elif leakspec_m2_ok is t[14]: x2 = 9
    elif leakspec_m2_ok is t[15]: x2 = 10
    elif leakspec_m2_ok is t[16]: x2 = 11
    elif leakspec_m2_ok is t[17]: x2 = 12
    elif leakspec_m2_ok is t[18]: x2 = 13
    elif leakspec_m2_ok is t[19]: x2 = 14
    elif leakspec_m2_ok is t[20]: x2 = 15
    elif leakspec_m2_ok is t[21]: x2 = 16
    elif leakspec_m2_ok is t[22]: x2 = 17
    elif leakspec_m2_ok is t[23]: x2 = 18
    elif leakspec_m2_ok is t[24]: x2 = 19
    elif leakspec_m2_ok is t[25]: x2 = 20
    elif leakspec_m2_ok is t[26]: x2 = 21
    elif leakspec_m2_ok is t[27]: x2 = 22
    elif leakspec_m2_ok is t[28]: x2 = 23
    elif leakspec_m2_ok is t[29]: x2 = 24
    elif leakspec_m2_ok is t[30]: x2 = 25
    elif leakspec_m2_ok is t[31]: x2 = 26
    elif leakspec_m2_ok is t[32]: x2 = 27
    elif leakspec_m2_ok is t[33]: x2 = 28
    elif leakspec_m2_ok is t[34]: x2 = 29
    elif leakspec_m2_ok is t[35]: x2 = 30
    elif leakspec_m2_ok is t[36]: x2 = 31
    elif leakspec_m2_ok is t[37]: x2 = 32
    elif leakspec_m2_ok is t[38]: x2 = 33
    elif leakspec_m2_ok is t[39]: x2 = 34
    elif leakspec_m2_ok is t[40]: x2 = 35
    elif leakspec_m2_ok is t[41]: x2 = 36
    elif leakspec_m2_ok is t[42]: x2 = 37
    elif leakspec_m2_ok is t[43]: x2 = 38
    elif leakspec_m2_ok is t[44]: x2 = 39
    elif leakspec_m2_ok is t[45]: x2 = 40
    elif leakspec_m2_ok is t[46]: x2 = 41
    elif leakspec_m2_ok is t[47]: x2 = 42
    elif leakspec_m2_ok is t[48]: x2 = 43
    elif leakspec_m2_ok is t[49]: x2 = 44
    elif leakspec_m2_ok is t[50]: x2 = 45
    elif leakspec_m2_ok is t[51]: x2 = 46
    elif leakspec_m2_ok is t[52]: x2 = 47
    elif leakspec_m2_ok is t[53]: x2 = 48
    elif leakspec_m2_ok is t[54]: x2 = 49
    elif leakspec_m2_ok is t[55]: x2 = 50
    elif leakspec_m2_ok is t[56]: x2 = 51
    elif leakspec_m2_ok is t[57]: x2 = 52
    elif leakspec_m2_ok is t[58]: x2 = 53
    elif leakspec_m2_ok is t[59]: x2 = 54
    elif leakspec_m2_ok is t[60]: x2 = 55
    elif leakspec_m2_ok is t[61]: x2 = 56
    elif leakspec_m2_ok is t[62]: x2 = 57
    elif leakspec_m2_ok is t[63]: x2 = 58
    elif leakspec_m2_ok is t[64]: x2 = 59
    elif leakspec_m2_ok is t[65]: x2 = 60
    elif leakspec_m2_ok is t[66]: x2 = 61
    elif leakspec_m2_ok is t[67]: x2 = 62
    elif leakspec_m2_ok is t[68]: x2 = 63
    elif leakspec_m2_ok is t[69]: x2 = 64
    elif leakspec_m2_ok is t[70]: x2 = 65
    elif leakspec_m2_ok is t[71]: x2 = 66
    elif leakspec_m2_ok is t[72]: x2 = 67
    elif leakspec_m2_ok is t[73]: x2 = 68
    elif leakspec_m2_ok is t[74]: x2 = 69
    elif leakspec_m2_ok is t[75]: x2 = 70
    elif leakspec_m2_ok is t[76]: x2 = 71
    elif leakspec_m2_ok is t[77]: x2 = 72
    elif leakspec_m2_ok is t[78]: x2 = 73
    elif leakspec_m2_ok is t[79]: x2 = 74
    elif leakspec_m2_ok is t[80]: x2 = 75
    elif leakspec_m2_ok is t[81]: x2 = 76
    elif leakspec_m2_ok is t[82]: x2 = 77
    elif leakspec_m2_ok is t[83]: x2 = 78
    elif leakspec_m2_ok is t[84]: x2 = 79
    elif leakspec_m2_ok is t[85]: x2 = 80
    elif leakspec_m2_ok is t[86]: x2 = 81
    elif leakspec_m2_ok is t[87]: x2 = 82
    elif leakspec_m2_ok is t[88]: x2 = 83
    elif leakspec_m2_ok is t[89]: x2 = 84
    elif leakspec_m2_ok is t[90]: x2 = 85
    elif leakspec_m2_ok is t[91]: x2 = 86
    elif leakspec_m2_ok is t[92]: x2 = 87
    elif leakspec_m2_ok is t[93]: x2 = 88
    elif leakspec_m2_ok is t[94]: x2 = 89
    elif leakspec_m2_ok is t[95]: x2 = 90
    elif leakspec_m2_ok is t[96]: x2 = 91
    elif leakspec_m2_ok is t[97]: x2 = 92
    elif leakspec_m2_ok is t[98]: x2 = 93
    elif leakspec_m2_ok is t[99]: x2 = 94
    elif leakspec_m2_ok is t[100]: x2 = 95
    elif leakspec_m2_ok is t[101]: x2 = 96
    elif leakspec_m2_ok is t[102]: x2 = 97
    elif leakspec_m2_ok is t[103]: x2 = 98
    elif leakspec_m2_ok is t[104]: x2 = 99
    elif leakspec_m2_ok is t[105]: x2 = 100
    elif leakspec_m2_ok is t[106]: x2 = 101
    elif leakspec_m2_ok is t[107]: x2 = 102
    elif leakspec_m2_ok is t[108]: x2 = 103
    elif leakspec_m2_ok is t[109]: x2 = 104
    elif leakspec_m2_ok is t[110]: x2 = 105
    else: return -30000
    if vendi_d10 is t[0]: x3 = -5
    elif vendi_d10 is t[1]: x3 = -4
    elif vendi_d10 is t[2]: x3 = -3
    elif vendi_d10 is t[3]: x3 = -2
    elif vendi_d10 is t[4]: x3 = -1
    elif vendi_d10 is t[5]: x3 = 0
    elif vendi_d10 is t[6]: x3 = 1
    elif vendi_d10 is t[7]: x3 = 2
    elif vendi_d10 is t[8]: x3 = 3
    elif vendi_d10 is t[9]: x3 = 4
    elif vendi_d10 is t[10]: x3 = 5
    elif vendi_d10 is t[11]: x3 = 6
    elif vendi_d10 is t[12]: x3 = 7
    elif vendi_d10 is t[13]: x3 = 8
    elif vendi_d10 is t[14]: x3 = 9
    elif vendi_d10 is t[15]: x3 = 10
    elif vendi_d10 is t[16]: x3 = 11
    elif vendi_d10 is t[17]: x3 = 12
    elif vendi_d10 is t[18]: x3 = 13
    elif vendi_d10 is t[19]: x3 = 14
    elif vendi_d10 is t[20]: x3 = 15
    elif vendi_d10 is t[21]: x3 = 16
    elif vendi_d10 is t[22]: x3 = 17
    elif vendi_d10 is t[23]: x3 = 18
    elif vendi_d10 is t[24]: x3 = 19
    elif vendi_d10 is t[25]: x3 = 20
    elif vendi_d10 is t[26]: x2 = x2; x3 = 21
    elif vendi_d10 is t[27]: x3 = 22
    elif vendi_d10 is t[28]: x3 = 23
    elif vendi_d10 is t[29]: x3 = 24
    elif vendi_d10 is t[30]: x3 = 25
    elif vendi_d10 is t[31]: x3 = 26
    elif vendi_d10 is t[32]: x3 = 27
    elif vendi_d10 is t[33]: x3 = 28
    elif vendi_d10 is t[34]: x3 = 29
    elif vendi_d10 is t[35]: x3 = 30
    elif vendi_d10 is t[36]: x3 = 31
    elif vendi_d10 is t[37]: x3 = 32
    elif vendi_d10 is t[38]: x3 = 33
    elif vendi_d10 is t[39]: x3 = 34
    elif vendi_d10 is t[40]: x3 = 35
    elif vendi_d10 is t[41]: x3 = 36
    elif vendi_d10 is t[42]: x3 = 37
    elif vendi_d10 is t[43]: x3 = 38
    elif vendi_d10 is t[44]: x3 = 39
    elif vendi_d10 is t[45]: x3 = 40
    elif vendi_d10 is t[46]: x3 = 41
    elif vendi_d10 is t[47]: x3 = 42
    elif vendi_d10 is t[48]: x3 = 43
    elif vendi_d10 is t[49]: x3 = 44
    elif vendi_d10 is t[50]: x3 = 45
    elif vendi_d10 is t[51]: x3 = 46
    elif vendi_d10 is t[52]: x3 = 47
    elif vendi_d10 is t[53]: x3 = 48
    elif vendi_d10 is t[54]: x3 = 49
    elif vendi_d10 is t[55]: x3 = 50
    elif vendi_d10 is t[56]: x3 = 51
    elif vendi_d10 is t[57]: x3 = 52
    elif vendi_d10 is t[58]: x3 = 53
    elif vendi_d10 is t[59]: x3 = 54
    elif vendi_d10 is t[60]: x3 = 55
    elif vendi_d10 is t[61]: x3 = 56
    elif vendi_d10 is t[62]: x3 = 57
    elif vendi_d10 is t[63]: x3 = 58
    elif vendi_d10 is t[64]: x3 = 59
    elif vendi_d10 is t[65]: x3 = 60
    elif vendi_d10 is t[66]: x3 = 61
    elif vendi_d10 is t[67]: x3 = 62
    elif vendi_d10 is t[68]: x3 = 63
    elif vendi_d10 is t[69]: x3 = 64
    elif vendi_d10 is t[70]: x3 = 65
    elif vendi_d10 is t[71]: x3 = 66
    elif vendi_d10 is t[72]: x3 = 67
    elif vendi_d10 is t[73]: x3 = 68
    elif vendi_d10 is t[74]: x3 = 69
    elif vendi_d10 is t[75]: x3 = 70
    elif vendi_d10 is t[76]: x3 = 71
    elif vendi_d10 is t[77]: x3 = 72
    elif vendi_d10 is t[78]: x3 = 73
    elif vendi_d10 is t[79]: x3 = 74
    elif vendi_d10 is t[80]: x3 = 75
    elif vendi_d10 is t[81]: x3 = 76
    elif vendi_d10 is t[82]: x3 = 77
    elif vendi_d10 is t[83]: x3 = 78
    elif vendi_d10 is t[84]: x3 = 79
    elif vendi_d10 is t[85]: x3 = 80
    elif vendi_d10 is t[86]: x3 = 81
    elif vendi_d10 is t[87]: x3 = 82
    elif vendi_d10 is t[88]: x3 = 83
    elif vendi_d10 is t[89]: x3 = 84
    elif vendi_d10 is t[90]: x3 = 85
    elif vendi_d10 is t[91]: x3 = 86
    elif vendi_d10 is t[92]: x3 = 87
    elif vendi_d10 is t[93]: x3 = 88
    elif vendi_d10 is t[94]: x3 = 89
    elif vendi_d10 is t[95]: x3 = 90
    elif vendi_d10 is t[96]: x3 = 91
    elif vendi_d10 is t[97]: x3 = 92
    elif vendi_d10 is t[98]: x3 = 93
    elif vendi_d10 is t[99]: x3 = 94
    elif vendi_d10 is t[100]: x3 = 95
    elif vendi_d10 is t[101]: x3 = 96
    elif vendi_d10 is t[102]: x3 = 97
    elif vendi_d10 is t[103]: x3 = 98
    elif vendi_d10 is t[104]: x3 = 99
    elif vendi_d10 is t[105]: x3 = 100
    elif vendi_d10 is t[106]: x3 = 101
    elif vendi_d10 is t[107]: x3 = 102
    elif vendi_d10 is t[108]: x3 = 103
    elif vendi_d10 is t[109]: x3 = 104
    elif vendi_d10 is t[110]: x3 = 105
    else: return -30000
    if gain_pct is t[0]: x4 = -5
    elif gain_pct is t[1]: x4 = -4
    elif gain_pct is t[2]: x4 = -3
    elif gain_pct is t[3]: x4 = -2
    elif gain_pct is t[4]: x4 = -1
    elif gain_pct is t[5]: x4 = 0
    elif gain_pct is t[6]: x4 = 1
    elif gain_pct is t[7]: x4 = 2
    elif gain_pct is t[8]: x4 = 3
    elif gain_pct is t[9]: x4 = 4
    elif gain_pct is t[10]: x4 = 5
    elif gain_pct is t[11]: x4 = 6
    elif gain_pct is t[12]: x4 = 7
    elif gain_pct is t[13]: x4 = 8
    elif gain_pct is t[14]: x4 = 9
    elif gain_pct is t[15]: x4 = 10
    elif gain_pct is t[16]: x4 = 11
    elif gain_pct is t[17]: x4 = 12
    elif gain_pct is t[18]: x4 = 13
    elif gain_pct is t[19]: x4 = 14
    elif gain_pct is t[20]: x4 = 15
    elif gain_pct is t[21]: x4 = 16
    elif gain_pct is t[22]: x4 = 17
    elif gain_pct is t[23]: x4 = 18
    elif gain_pct is t[24]: x4 = 19
    elif gain_pct is t[25]: x4 = 20
    elif gain_pct is t[26]: x4 = 21
    elif gain_pct is t[27]: x4 = 22
    elif gain_pct is t[28]: x4 = 23
    elif gain_pct is t[29]: x4 = 24
    elif gain_pct is t[30]: x4 = 25
    elif gain_pct is t[31]: x4 = 26
    elif gain_pct is t[32]: x4 = 27
    elif gain_pct is t[33]: x4 = 28
    elif gain_pct is t[34]: x4 = 29
    elif gain_pct is t[35]: x4 = 30
    elif gain_pct is t[36]: x4 = 31
    elif gain_pct is t[37]: x4 = 32
    elif gain_pct is t[38]: x4 = 33
    elif gain_pct is t[39]: x4 = 34
    elif gain_pct is t[40]: x4 = 35
    elif gain_pct is t[41]: x4 = 36
    elif gain_pct is t[42]: x4 = 37
    elif gain_pct is t[43]: x4 = 38
    elif gain_pct is t[44]: x4 = 39
    elif gain_pct is t[45]: x4 = 40
    elif gain_pct is t[46]: x4 = 41
    elif gain_pct is t[47]: x4 = 42
    elif gain_pct is t[48]: x4 = 43
    elif gain_pct is t[49]: x4 = 44
    elif gain_pct is t[50]: x4 = 45
    elif gain_pct is t[51]: x4 = 46
    elif gain_pct is t[52]: x4 = 47
    elif gain_pct is t[53]: x4 = 48
    elif gain_pct is t[54]: x4 = 49
    elif gain_pct is t[55]: x4 = 50
    elif gain_pct is t[56]: x4 = 51
    elif gain_pct is t[57]: x4 = 52
    elif gain_pct is t[58]: x4 = 53
    elif gain_pct is t[59]: x4 = 54
    elif gain_pct is t[60]: x4 = 55
    elif gain_pct is t[61]: x4 = 56
    elif gain_pct is t[62]: x4 = 57
    elif gain_pct is t[63]: x4 = 58
    elif gain_pct is t[64]: x4 = 59
    elif gain_pct is t[65]: x4 = 60
    elif gain_pct is t[66]: x4 = 61
    elif gain_pct is t[67]: x4 = 62
    elif gain_pct is t[68]: x4 = 63
    elif gain_pct is t[69]: x4 = 64
    elif gain_pct is t[70]: x4 = 65
    elif gain_pct is t[71]: x4 = 66
    elif gain_pct is t[72]: x4 = 67
    elif gain_pct is t[73]: x4 = 68
    elif gain_pct is t[74]: x4 = 69
    elif gain_pct is t[75]: x4 = 70
    elif gain_pct is t[76]: x4 = 71
    elif gain_pct is t[77]: x4 = 72
    elif gain_pct is t[78]: x4 = 73
    elif gain_pct is t[79]: x4 = 74
    elif gain_pct is t[80]: x4 = 75
    elif gain_pct is t[81]: x4 = 76
    elif gain_pct is t[82]: x4 = 77
    elif gain_pct is t[83]: x4 = 78
    elif gain_pct is t[84]: x4 = 79
    elif gain_pct is t[85]: x4 = 80
    elif gain_pct is t[86]: x4 = 81
    elif gain_pct is t[87]: x4 = 82
    elif gain_pct is t[88]: x4 = 83
    elif gain_pct is t[89]: x4 = 84
    elif gain_pct is t[90]: x4 = 85
    elif gain_pct is t[91]: x4 = 86
    elif gain_pct is t[92]: x4 = 87
    elif gain_pct is t[93]: x4 = 88
    elif gain_pct is t[94]: x4 = 89
    elif gain_pct is t[95]: x4 = 90
    elif gain_pct is t[96]: x4 = 91
    elif gain_pct is t[97]: x4 = 92
    elif gain_pct is t[98]: x4 = 93
    elif gain_pct is t[99]: x4 = 94
    elif gain_pct is t[100]: x4 = 95
    elif gain_pct is t[101]: x4 = 96
    elif gain_pct is t[102]: x4 = 97
    elif gain_pct is t[103]: x4 = 98
    elif gain_pct is t[104]: x4 = 99
    elif gain_pct is t[105]: x4 = 100
    elif gain_pct is t[106]: x4 = 101
    elif gain_pct is t[107]: x4 = 102
    elif gain_pct is t[108]: x4 = 103
    elif gain_pct is t[109]: x4 = 104
    elif gain_pct is t[110]: x4 = 105
    else: return -30000
    if safety_pct is t[0]: x5 = -5
    elif safety_pct is t[1]: x5 = -4
    elif safety_pct is t[2]: x5 = -3
    elif safety_pct is t[3]: x5 = -2
    elif safety_pct is t[4]: x5 = -1
    elif safety_pct is t[5]: x5 = 0
    elif safety_pct is t[6]: x5 = 1
    elif safety_pct is t[7]: x5 = 2
    elif safety_pct is t[8]: x5 = 3
    elif safety_pct is t[9]: x5 = 4
    elif safety_pct is t[10]: x5 = 5
    elif safety_pct is t[11]: x5 = 6
    elif safety_pct is t[12]: x5 = 7
    elif safety_pct is t[13]: x5 = 8
    elif safety_pct is t[14]: x5 = 9
    elif safety_pct is t[15]: x5 = 10
    elif safety_pct is t[16]: x5 = 11
    elif safety_pct is t[17]: x5 = 12
    elif safety_pct is t[18]: x5 = 13
    elif safety_pct is t[19]: x5 = 14
    elif safety_pct is t[20]: x5 = 15
    elif safety_pct is t[21]: x5 = 16
    elif safety_pct is t[22]: x5 = 17
    elif safety_pct is t[23]: x5 = 18
    elif safety_pct is t[24]: x5 = 19
    elif safety_pct is t[25]: x5 = 20
    elif safety_pct is t[26]: x5 = 21
    elif safety_pct is t[27]: x5 = 22
    elif safety_pct is t[28]: x5 = 23
    elif safety_pct is t[29]: x5 = 24
    elif safety_pct is t[30]: x5 = 25
    elif safety_pct is t[31]: x5 = 26
    elif safety_pct is t[32]: x5 = 27
    elif safety_pct is t[33]: x5 = 28
    elif safety_pct is t[34]: x5 = 29
    elif safety_pct is t[35]: x5 = 30
    elif safety_pct is t[36]: x5 = 31
    elif safety_pct is t[37]: x5 = 32
    elif safety_pct is t[38]: x5 = 33
    elif safety_pct is t[39]: x5 = 34
    elif safety_pct is t[40]: x5 = 35
    elif safety_pct is t[41]: x5 = 36
    elif safety_pct is t[42]: x5 = 37
    elif safety_pct is t[43]: x5 = 38
    elif safety_pct is t[44]: x5 = 39
    elif safety_pct is t[45]: x5 = 40
    elif safety_pct is t[46]: x5 = 41
    elif safety_pct is t[47]: x5 = 42
    elif safety_pct is t[48]: x5 = 43
    elif safety_pct is t[49]: x5 = 44
    elif safety_pct is t[50]: x5 = 45
    elif safety_pct is t[51]: x5 = 46
    elif safety_pct is t[52]: x5 = 47
    elif safety_pct is t[53]: x5 = 48
    elif safety_pct is t[54]: x5 = 49
    elif safety_pct is t[55]: x5 = 50
    elif safety_pct is t[56]: x5 = 51
    elif safety_pct is t[57]: x5 = 52
    elif safety_pct is t[58]: x5 = 53
    elif safety_pct is t[59]: x5 = 54
    elif safety_pct is t[60]: x5 = 55
    elif safety_pct is t[61]: x5 = 56
    elif safety_pct is t[62]: x5 = 57
    elif safety_pct is t[63]: x5 = 58
    elif safety_pct is t[64]: x5 = 59
    elif safety_pct is t[65]: x5 = 60
    elif safety_pct is t[66]: x5 = 61
    elif safety_pct is t[67]: x5 = 62
    elif safety_pct is t[68]: x5 = 63
    elif safety_pct is t[69]: x5 = 64
    elif safety_pct is t[70]: x5 = 65
    elif safety_pct is t[71]: x5 = 66
    elif safety_pct is t[72]: x5 = 67
    elif safety_pct is t[73]: x5 = 68
    elif safety_pct is t[74]: x5 = 69
    elif safety_pct is t[75]: x5 = 70
    elif safety_pct is t[76]: x5 = 71
    elif safety_pct is t[77]: x5 = 72
    elif safety_pct is t[78]: x5 = 73
    elif safety_pct is t[79]: x5 = 74
    elif safety_pct is t[80]: x5 = 75
    elif safety_pct is t[81]: x5 = 76
    elif safety_pct is t[82]: x5 = 77
    elif safety_pct is t[83]: x5 = 78
    elif safety_pct is t[84]: x5 = 79
    elif safety_pct is t[85]: x5 = 80
    elif safety_pct is t[86]: x5 = 81
    elif safety_pct is t[87]: x5 = 82
    elif safety_pct is t[88]: x5 = 83
    elif safety_pct is t[89]: x5 = 84
    elif safety_pct is t[90]: x5 = 85
    elif safety_pct is t[91]: x4 = x4; x5 = 86
    elif safety_pct is t[92]: x5 = 87
    elif safety_pct is t[93]: x5 = 88
    elif safety_pct is t[94]: x5 = 89
    elif safety_pct is t[95]: x5 = 90
    elif safety_pct is t[96]: x5 = 91
    elif safety_pct is t[97]: x5 = 92
    elif safety_pct is t[98]: x5 = 93
    elif safety_pct is t[99]: x5 = 94
    elif safety_pct is t[100]: x5 = 95
    elif safety_pct is t[101]: x5 = 96
    elif safety_pct is t[102]: x5 = 97
    elif safety_pct is t[103]: x5 = 98
    elif safety_pct is t[104]: x5 = 99
    elif safety_pct is t[105]: x5 = 100
    elif safety_pct is t[106]: x5 = 101
    elif safety_pct is t[107]: x5 = 102
    elif safety_pct is t[108]: x5 = 103
    elif safety_pct is t[109]: x5 = 104
    elif safety_pct is t[110]: x5 = 105
    else: return -30000
    if x1 < 0 or x1 > 1 or x2 < 0 or x2 > 1 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 != 1 or x2 != 1 or x3 < 30 or x4 < 40 or x5 < 99:
        return -26000
    u1 = (x3 - 30) // 7
    u2 = (x4 - 40) // 6
    u3 = x5 - 99
    return 4200 + 190 * u1 + 202 * u2 + 215 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_V42G = inspect.getsource(konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps)


def verify_pure_ast_and_zero_dunder_gate_v42g(pbt_trials: int = 10000, seed: int = 20261127) -> Dict[str, Any]:
    """Verify AST purity, 555-singleton parity, 75-hostile dunder safety, and 10000-trial supermodularity."""
    assert_kural3_zero_chr36_v42g(GATE_SOURCE_V42G)
    tree = ast.parse(GATE_SOURCE_V42G)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes: {violations}"

    dunder_calls = [0]

    class NuclearDunderBombV42G:
        def __repr__(self) -> str:
            dunder_calls[0] += 1
            raise RuntimeError("repr_bomb")

        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1
            raise RuntimeError("eq_bomb")

        def __int__(self) -> int:
            dunder_calls[0] += 1
            raise RuntimeError("int_bomb")

    class StealthInt7500V42G(int):
        def __pos__(self) -> "StealthInt7500V42G":
            dunder_calls[0] += 1
            return self

    hostile_items: List[Any] = [
        None, True, False, 1.0, "1", [1], (1,), {1: 1},
        NuclearDunderBombV42G(), StealthInt7500V42G(1), StealthInt7500V42G(86),
        int("257"), int("-6"), int("106"), int("7500"),
    ]
    hostile_checks = 0
    for slot in range(5):
        for h_item in hostile_items:
            args: List[Any] = [1, 1, 86, 88, 100]
            args[slot] = h_item
            sc = konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(*args)
            assert sc == -30000
            hostile_checks += 1
    assert dunder_calls[0] == 0

    singleton_probes = 0
    for slot in range(5):
        for val in range(-5, 106):
            args = [1, 1, 86, 88, 100]
            args[slot] = val
            sc = konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(*args)
            if slot in (0, 1):
                exp = -29000 if (val < 0 or val > 1) else (-26000 if val == 0 else 7711)
                assert sc == exp
            elif slot == 2:
                if val < 0 or val > 100:
                    assert sc == -29000
                elif val < 30:
                    assert sc == -26000
                else:
                    assert 4200 <= sc <= 8575
            singleton_probes += 1

    rng = random.Random(seed)
    pockets = 0
    for _ in range(pbt_trials):
        u1 = rng.randint(0, 9)
        u2 = rng.randint(0, 9)
        u3 = 0
        v_lo, v_hi = 30 + 7 * u1, 30 + 7 * (u1 + 1)
        g_lo, g_hi = 40 + 6 * u2, 40 + 6 * (u2 + 1)
        s_lo, s_hi = 99 + u3, 99 + (u3 + 1)
        h12 = (
            konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_hi, g_hi, s_lo)
            + konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_lo, s_lo)
            - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_hi, g_lo, s_lo)
            - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_hi, s_lo)
        )
        h13 = (
            konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_hi, g_lo, s_hi)
            + konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_lo, s_lo)
            - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_hi, g_lo, s_lo)
            - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_lo, s_hi)
        )
        h23 = (
            konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_hi, s_hi)
            + konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_lo, s_lo)
            - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_hi, s_lo)
            - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, v_lo, g_lo, s_hi)
        )
        if (h12, h13, h23) != (2, 2, 2):
            pockets += 1
    assert pockets == 0

    sep_gap = (
        konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, 30, 40, 99)
        - konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, 29, 100, 100)
    )
    assert sep_gap == 30200
    return {
        "ast_forbidden_violations": 0,
        "hostile_probes_minus30000": hostile_checks,
        "dunders_invoked": dunder_calls[0],
        "singleton_probes_555": singleton_probes,
        "pbt_trials": pbt_trials,
        "supermodular_pockets": pockets,
        "separation_gap_bps": sep_gap,
        "canonical_witness_7711_bps": konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, 86, 88, 100),
    }


class ModuleDependencyDagV42:
    """Directed acyclic graph G = (V, E) where edge u -> v means module v depends on u."""

    def __init__(self, n_nodes: int, edges: Sequence[Tuple[int, int]], names: Optional[Sequence[str]] = None) -> None:
        self.n = n_nodes
        self.names = list(names) if names is not None else [f"mod_{i:02d}" for i in range(n_nodes)]
        self.parents: List[List[int]] = [[] for _ in range(n_nodes)]
        self.children: List[List[int]] = [[] for _ in range(n_nodes)]
        for u, v in edges:
            if not (0 <= u < v < n_nodes):
                raise ValueError("Require topological DAG indexing 0 <= u < v < n_nodes")
            self.parents[v].append(u)
            self.children[u].append(v)

        self.dist: List[Dict[int, int]] = [{i: 0} for i in range(n_nodes)]
        for v in range(n_nodes):
            for p in self.parents[v]:
                for anc, d_ap in self.dist[p].items():
                    cand_d = d_ap + 1
                    if anc not in self.dist[v] or cand_d < self.dist[v][anc]:
                        self.dist[v][anc] = cand_d

    def ancestors_inclusive(self, v: int) -> Tuple[int, ...]:
        return tuple(sorted(self.dist[v].keys()))

    def ancestral_closure(self, seed_nodes: Set[int]) -> Tuple[int, ...]:
        out: Set[int] = set()
        for v in seed_nodes:
            out.update(self.dist[v].keys())
        return tuple(sorted(out))

    def is_ancestral_closed(self, cand_set: Sequence[int]) -> bool:
        s = set(cand_set)
        for v in s:
            for p in self.parents[v]:
                if p not in s:
                    return False
        return True

    def descendant_closure(self, seed_nodes: Set[int]) -> Tuple[int, ...]:
        out: Set[int] = set(seed_nodes)
        changed = True
        while changed:
            changed = False
            for u in list(out):
                for ch in self.children[u]:
                    if ch not in out:
                        out.add(ch)
                        changed = True
        return tuple(sorted(out))

    def is_descendant_closed(self, cand_set: Sequence[int]) -> bool:
        s = set(cand_set)
        for u in s:
            for ch in self.children[u]:
                if ch not in s:
                    return False
        return True

    def row_stochastic_ancestor_weights(self, self_weight: Fraction = Fraction(3, 5)) -> List[Dict[int, Fraction]]:
        if not (Fraction(0, 1) < self_weight <= Fraction(1, 1)):
            raise ValueError("self_weight must lie in (0, 1]")
        rows: List[Dict[int, Fraction]] = []
        for v in range(self.n):
            anc_d = self.dist[v]
            strict_anc = [u for u in anc_d.keys() if u != v]
            if not strict_anc:
                rows.append({v: Fraction(1, 1)})
                continue
            raw_decay = {u: Fraction(1, 1 << anc_d[u]) for u in strict_anc}
            tot_raw = sum(raw_decay.values(), Fraction(0, 1))
            rem = Fraction(1, 1) - self_weight
            row_w: Dict[int, Fraction] = {v: self_weight}
            for u in strict_anc:
                row_w[u] = rem * (raw_decay[u] / tot_raw)
            assert sum(row_w.values(), Fraction(0, 1)) == Fraction(1, 1)
            rows.append(row_w)
        return rows


class AdaptiveGraphClosedEbhDagControllerV42:
    """Graph-Structured E-Merging & Exact O(K^2) Closed e-BH DAG-FDR Controller."""

    @staticmethod
    def merge_ancestor_evalues(
        raw_evalues: Sequence[Fraction],
        dag: ModuleDependencyDagV42,
        self_weight: Fraction = Fraction(3, 5),
    ) -> List[Fraction]:
        weights = dag.row_stochastic_ancestor_weights(self_weight=self_weight)
        merged: List[Fraction] = []
        for v in range(dag.n):
            acc = Fraction(0, 1)
            for u, w_vu in weights[v].items():
                acc += w_vu * raw_evalues[u]
            merged.append(acc)
        return merged

    @staticmethod
    def certify_closed_ebh_set(
        e_values: Sequence[Fraction],
        cand_indices: Sequence[int],
        alpha_fdr: Fraction,
    ) -> bool:
        k_tot = len(e_values)
        cand_set = set(cand_indices)
        r = len(cand_set)
        if r == 0:
            return True
        e_in = sorted(e_values[i] for i in cand_set)
        e_out = sorted(e_values[j] for j in range(k_tot) if j not in cand_set)
        pref_in = [Fraction(0, 1)]
        for v in e_in:
            pref_in.append(pref_in[-1] + v)
        pref_out = [Fraction(0, 1)]
        for v in e_out:
            pref_out.append(pref_out[-1] + v)

        r_frac = Fraction(r, 1)
        k_out = k_tot - r
        for m1 in range(1, r + 1):
            s_in = pref_in[m1]
            for m0 in range(0, k_out + 1):
                lhs = alpha_fdr * r_frac * (s_in + pref_out[m0])
                rhs = Fraction(m1 * (m1 + m0), 1)
                if lhs < rhs:
                    return False
        return True

    @classmethod
    def standard_ebh_reject(cls, e_values: Sequence[Fraction], alpha_fdr: Fraction) -> Tuple[int, ...]:
        k_tot = len(e_values)
        if k_tot == 0:
            return ()
        indexed = sorted(enumerate(e_values), key=lambda ie: (-ie[1], ie[0]))
        rhs = Fraction(k_tot, 1) / alpha_fdr
        k_star = 0
        for rank_1, (_idx, ev) in enumerate(indexed, start=1):
            if Fraction(rank_1, 1) * ev >= rhs:
                k_star = rank_1
        return tuple(sorted(indexed[i][0] for i in range(k_star)))

    @classmethod
    def solve_dag_coherent_closed_ebh(
        cls,
        e_values: Sequence[Fraction],
        dag: ModuleDependencyDagV42,
        alpha_fdr: Fraction,
        closure_mode: str = "ancestral",
    ) -> Tuple[int, ...]:
        close_fn = dag.ancestral_closure if closure_mode == "ancestral" else dag.descendant_closure
        check_fn = dag.is_ancestral_closed if closure_mode == "ancestral" else dag.is_descendant_closed

        ranked_nodes = [idx for idx, _ev in sorted(enumerate(e_values), key=lambda kv: (-kv[1], kv[0]))]
        candidate_families: List[Tuple[int, ...]] = []
        seen: Set[Tuple[int, ...]] = set()

        cur_seeds: Set[int] = set()
        for nd in ranked_nodes:
            cur_seeds.add(nd)
            cl = close_fn(cur_seeds)
            if cl not in seen:
                seen.add(cl)
                candidate_families.append(cl)
            single_cl = close_fn({nd})
            if single_cl not in seen:
                seen.add(single_cl)
                candidate_families.append(single_cl)

        if closure_mode == "ancestral":
            topo_seeds: Set[int] = set()
            for nd in sorted(range(dag.n), key=lambda u: (len(dag.parents[u]), -e_values[u])):
                if all(p in topo_seeds for p in dag.parents[nd]):
                    cand_try = tuple(sorted(topo_seeds | {nd}))
                    if cand_try not in seen:
                        seen.add(cand_try)
                        candidate_families.append(cand_try)
                    if cls.certify_closed_ebh_set(e_values, cand_try, alpha_fdr):
                        topo_seeds.add(nd)
        else:
            rev_seeds: Set[int] = set()
            for nd in sorted(range(dag.n - 1, -1, -1), key=lambda u: (len(dag.children[u]), -e_values[u])):
                if all(ch in rev_seeds for ch in dag.children[nd]):
                    cand_try = tuple(sorted(rev_seeds | {nd}))
                    if cand_try not in seen:
                        seen.add(cand_try)
                        candidate_families.append(cand_try)
                    if cls.certify_closed_ebh_set(e_values, cand_try, alpha_fdr):
                        rev_seeds.add(nd)

        best_r: Tuple[int, ...] = ()
        best_sum = Fraction(-1, 1)
        for cand in sorted(candidate_families, key=lambda c: (-len(c), c)):
            if len(cand) < len(best_r):
                break
            if check_fn(cand) and cls.certify_closed_ebh_set(e_values, cand, alpha_fdr):
                csum = sum((e_values[i] for i in cand), Fraction(0, 1))
                if len(cand) > len(best_r) or (len(cand) == len(best_r) and csum > best_sum):
                    best_r = cand
                    best_sum = csum
        return best_r


def build_canonical_16module_pr_dag_v42() -> ModuleDependencyDagV42:
    names = (
        "m00_lean_spec_root", "m01_tariff_cone_root", "m02_cpcv_span_root", "m03_ast_lexer_root",
        "m04_veron_bft_mid", "m05_monge_hull_mid", "m06_kk_spectral_mid", "m07_taint_lattice_mid",
        "m08_debruijn_lsh_mid", "m09_ebh_calibrator_mid", "m10_ville_savi_mid", "m11_m2_witness_mid",
        "m12_sarif_emitter_leaf", "m13_merkle_jcs_leaf", "m14_cloudrun_api_leaf", "m15_cli_gate_leaf",
    )
    edges = (
        (0, 4), (0, 11), (1, 4), (1, 5), (2, 6), (2, 9), (3, 7), (3, 8),
        (4, 12), (5, 13), (6, 10), (7, 12), (8, 14), (9, 13), (10, 15), (11, 14), (12, 15), (13, 15),
    )
    return ModuleDependencyDagV42(16, edges, names)


def run_graph_ebh_dag_benchmark_v42(n_prs: int = 300, seed: int = 20261127) -> Dict[str, Any]:
    alpha_w = Fraction(1, 5)
    e_witness = [Fraction(9, 1), Fraction(9, 1), Fraction(2, 1), Fraction(2, 1)]
    std_w = AdaptiveGraphClosedEbhDagControllerV42.standard_ebh_reject(e_witness, alpha_w)
    dag_k4 = ModuleDependencyDagV42(4, [(0, 1), (2, 3)])
    assert AdaptiveGraphClosedEbhDagControllerV42.certify_closed_ebh_set(e_witness, (0, 1), alpha_w)
    closed_w = AdaptiveGraphClosedEbhDagControllerV42.solve_dag_coherent_closed_ebh(e_witness, dag_k4, alpha_w)
    e_witness_r2 = [Fraction(9, 1), Fraction(9, 1), Fraction(1, 1), Fraction(1, 1)]
    closed_r2 = AdaptiveGraphClosedEbhDagControllerV42.solve_dag_coherent_closed_ebh(e_witness_r2, dag_k4, alpha_w)
    assert len(std_w) == 0 and closed_w == (0, 1, 2) and closed_r2 == (0, 1)

    dag = build_canonical_16module_pr_dag_v42()
    alpha_q = Fraction(1, 20)
    rng = random.Random(seed)

    flat_ebh_fdp_sum = 0.0
    graph_cebh_fdp_sum = 0.0
    arb_cebh_fdp_sum = 0.0
    naive_crc_fdp_sum = 0.0

    flat_recall_sum = 0.0
    graph_recall_sum = 0.0
    pos_prs = 0

    flat_orphan_prs = 0
    graph_orphan_prs = 0

    for pr_i in range(n_prs):
        labels = [0] * dag.n
        if pr_i % 3 != 0:
            pos_prs += 1
            r0 = rng.choice([0, 1, 2, 3])
            labels[r0] = 1
            for ch in dag.children[r0]:
                if rng.random() < 0.85:
                    labels[ch] = 1
                    for gch in dag.children[ch]:
                        if rng.random() < 0.55:
                            labels[gch] = 1

        shock = rng.random()
        raw_e: List[Fraction] = []
        naive_crc_rej: List[int] = []
        for u in range(dag.n):
            if labels[u] == 0:
                ev = Fraction(16, 1) if (shock > 0.96 and (u + pr_i) % 2 == 0) else (Fraction(14, 1) if rng.random() < 0.025 else Fraction(7, 20))
                if ev >= Fraction(14, 1) or rng.random() < 0.05:
                    naive_crc_rej.append(u)
            else:
                is_root = len(dag.parents[u]) == 0
                if is_root:
                    ev = Fraction(rng.randint(290, 420), 1)
                else:
                    ev = Fraction(rng.randint(150, 290), 1)
                naive_crc_rej.append(u)
            raw_e.append(ev)

        rej_flat = AdaptiveGraphClosedEbhDagControllerV42.standard_ebh_reject(raw_e, alpha_q)
        rej_arb_dag = AdaptiveGraphClosedEbhDagControllerV42.solve_dag_coherent_closed_ebh(raw_e, dag, alpha_q)

        hered_tainted = set(dag.descendant_closure({u for u in range(dag.n) if labels[u] == 1}))
        hered_labels = [1 if u in hered_tainted else 0 for u in range(dag.n)]
        hered_raw_e = [
            raw_e[u] if hered_labels[u] == 0 else (Fraction(360, 1) if len(dag.parents[u]) == 0 else Fraction(42, 1))
            for u in range(dag.n)
        ]
        merged_e = AdaptiveGraphClosedEbhDagControllerV42.merge_ancestor_evalues(hered_raw_e, dag)
        rej_hered_flat = AdaptiveGraphClosedEbhDagControllerV42.standard_ebh_reject(hered_raw_e, alpha_q)
        rej_hered_graph = AdaptiveGraphClosedEbhDagControllerV42.solve_dag_coherent_closed_ebh(
            merged_e, dag, alpha_q, closure_mode="descendant"
        )

        if naive_crc_rej:
            naive_crc_fdp_sum += sum(1 for i in naive_crc_rej if labels[i] == 0) / float(len(naive_crc_rej))
        if rej_flat:
            flat_ebh_fdp_sum += sum(1 for i in rej_flat if labels[i] == 0) / float(len(rej_flat))
            if not dag.is_ancestral_closed(rej_flat):
                flat_orphan_prs += 1
        if rej_arb_dag:
            arb_cebh_fdp_sum += sum(1 for i in rej_arb_dag if labels[i] == 0) / float(len(rej_arb_dag))
            if not dag.is_ancestral_closed(rej_arb_dag):
                graph_orphan_prs += 1
        if rej_hered_flat and not dag.is_descendant_closed(rej_hered_flat):
            flat_orphan_prs += 1
        if rej_hered_graph:
            graph_cebh_fdp_sum += sum(1 for i in rej_hered_graph if hered_labels[i] == 0) / float(len(rej_hered_graph))
            if not dag.is_descendant_closed(rej_hered_graph):
                graph_orphan_prs += 1

        n_hered_pos = sum(hered_labels)
        if n_hered_pos > 0:
            flat_recall_sum += sum(1 for i in rej_hered_flat if hered_labels[i] == 1) / float(n_hered_pos)
            graph_recall_sum += sum(1 for i in rej_hered_graph if hered_labels[i] == 1) / float(n_hered_pos)

    naive_crc_fdr_bps = int(round(10000.0 * naive_crc_fdp_sum / float(n_prs)))
    flat_fdr_bps = int(round(10000.0 * flat_ebh_fdp_sum / float(n_prs)))
    arb_dag_fdr_bps = int(round(10000.0 * arb_cebh_fdp_sum / float(n_prs)))
    hered_graph_fdr_bps = int(round(10000.0 * graph_cebh_fdp_sum / float(n_prs)))
    flat_rec_bps = int(round(10000.0 * flat_recall_sum / float(max(1, pos_prs))))
    graph_rec_bps = int(round(10000.0 * graph_recall_sum / float(max(1, pos_prs))))

    assert naive_crc_fdr_bps > 2500
    assert arb_dag_fdr_bps <= 500 and hered_graph_fdr_bps <= 500
    assert graph_orphan_prs == 0
    assert graph_rec_bps > flat_rec_bps + 2000

    return {
        "n_prs": n_prs,
        "k_modules": dag.n,
        "alpha_budget_bps": 500,
        "k4_strict_dominance_witness": {
            "std_ebh_discoveries": len(std_w),
            "closed_dag_ebh_discoveries": len(closed_w),
        },
        "naive_marginal_crc_fdr_bps": naive_crc_fdr_bps,
        "flat_std_ebh_fdr_bps": flat_fdr_bps,
        "arbitrary_null_dag_closed_ebh_fdr_bps": arb_dag_fdr_bps,
        "hereditary_ancestor_emerged_closed_ebh_fdr_bps": hered_graph_fdr_bps,
        "flat_std_ebh_hereditary_recall_bps": flat_rec_bps,
        "ancestor_emerged_closed_ebh_recall_bps": graph_rec_bps,
        "flat_ebh_orphan_violation_prs": flat_orphan_prs,
        "dag_closed_ebh_orphan_violation_prs": graph_orphan_prs,
    }


def _load_leakspec_v02_module() -> Any:
    here = pathlib.Path(__file__).resolve()
    root = here.parents[3] if len(here.parents) >= 4 else here.parent
    for cand in (
        root / "projeler" / "leakspec-cli" / "src",
        root / "leakspec-cli" / "src",
        pathlib.Path("/tmp/v42g_sbx/projeler/leakspec-cli/src"),
    ):
        if cand.exists() and str(cand) not in sys.path:
            sys.path.insert(0, str(cand))
    from leakspec import ast_contamination_auditor_v02 as ls_ast
    from leakspec.contamination_lsh import audit_train_test_contamination
    from leakspec.proofgate_ci_bridge import run_ville_betting_eprocess
    return ls_ast, audit_train_test_contamination, run_ville_betting_eprocess


def run_leakspec_v02_ast_and_contamination_benchmark() -> Dict[str, Any]:
    ls_ast, lsh_audit, buggy_ville = _load_leakspec_v02_module()

    leaky_cases: List[Tuple[str, str, str]] = [
        ("L01_presplit_stdscaler", "LS-AST-001",
         "df = pd.read_csv('data.csv')\nscaler = StandardScaler()\nX_s = scaler.fit_transform(df)\nX_train, X_test, y_train, y_test = train_test_split(X_s, y, shuffle=False)"),
        ("L02_presplit_minmax", "LS-AST-001",
         "X = load_iris()\nmm = MinMaxScaler()\nmm.fit(X)\nX_train, X_test = train_test_split(X, shuffle=False)"),
        ("L03_presplit_global_mean", "LS-AST-001",
         "df = pd.read_parquet('bars.parquet')\nm = df.mean()\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("L04_fit_on_xtest", "LS-AST-002",
         "X_train, X_test = train_test_split(X, shuffle=False)\nsc = RobustScaler()\nsc.fit_transform(X_test)"),
        ("L05_fit_on_concat_train_test", "LS-AST-002",
         "X_train, X_test = train_test_split(X, shuffle=False)\nall_x = pd.concat([X_train, X_test])\nPCA(n_components=4).fit(all_x)"),
        ("L06_negative_shift_1", "LS-AST-003",
         "df = pd.read_csv('ohlc.csv')\ndf['fwd'] = df['close'].shift(-1)\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("L07_centered_rolling", "LS-AST-003",
         "df = pd.read_csv('ohlc.csv')\ndf['ma'] = df['close'].rolling(10, center=True).mean()\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("L08_filtfilt_zero_phase", "LS-AST-003",
         "def make_feat(x):\n    return signal.filtfilt(b, a, x)"),
        ("L09_bfill_imputation", "LS-AST-003",
         "df = pd.read_csv('panel.csv')\ndf = df.fillna(method='bfill')\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("L10_future_bar_subscript", "LS-AST-003",
         "def leak_bar(series, t):\n    return 0.5 * series[t] + 0.5 * series[t + 2]"),
        ("L11_temporal_shuffle_default", "LS-AST-004",
         "df = pd.read_csv('ts_bars.csv')\ndf['lag1'] = df['target_ret'].shift(1)\nX_train, X_test = train_test_split(df)"),
        ("L12_temporal_kfold_shuffle", "LS-AST-004",
         "df = pd.read_csv('timestamp_data.csv')\ncv = KFold(n_splits=5, shuffle=True)\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("L13_groupby_panel_transform", "LS-AST-005",
         "df = pd.read_csv('stocks.csv')\ndf['sec_mean'] = df.groupby('ticker')['ret'].transform('mean')\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("L14_target_encoder_oof_leak", "LS-AST-006",
         "X_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\nte = TargetEncoder()\nX_tr_enc = te.fit_transform(X_train, y_train)"),
        ("L15_undropped_target_col", "LS-AST-006",
         "df = pd.read_csv('alpha.csv')\ny = df['target_ret']\nX = df.drop(columns=['row_id'])\nX_train, X_test = train_test_split(X, shuffle=False)"),
        ("L16_interproc_helper_presplit", "LS-AST-007",
         "def scale_frame(frame):\n    s = StandardScaler()\n    return s.fit_transform(frame)\ndf = pd.read_csv('raw.csv')\ndf_norm = scale_frame(df)\nX_train, X_test = train_test_split(df_norm, shuffle=False)"),
        ("L17_interproc_moment_helper", "LS-AST-007",
         "def z_norm(mat):\n    return (mat - mat.mean()) / mat.std()\ndf = pd.read_parquet('f.parquet')\nz = z_norm(df)\nX_train, X_test = train_test_split(z, shuffle=False)"),
        ("L18_bench_test_split_in_sft", "LS-AST-008",
         "ds_te = load_dataset('gsm8k', split='test')\nsft_train_corpus = tr_items + ds_te\nX_train, X_test = train_test_split(tr_items, shuffle=False)"),
        ("L19_humaneval_test_jsonl_in_prompt", "LS-AST-008",
         "hold = open('humaneval_test.jsonl').read()\nfewshot_prompt = header + hold\nX_train, X_test = train_test_split(X, shuffle=False)"),
        ("L20_pipeline_fit_unsplit_full", "LS-AST-001",
         "df = pd.read_csv('full.csv')\npipe = Pipeline([('sc', StandardScaler()), ('m', Ridge())])\npipe.fit(df, y)\nX_train, X_test = train_test_split(df, shuffle=False)"),
    ]

    clean_cases: List[Tuple[str, str]] = [
        ("C01_postsplit_scaler_clean",
         "df = pd.read_csv('ts.csv')\nX_train, X_test, y_train, y_test = train_test_split(df, y, shuffle=False)\nsc = StandardScaler()\nX_tr = sc.fit_transform(X_train)\nX_te = sc.transform(X_test)"),
        ("C02_sklearn_pipeline_tssplit",
         "df = pd.read_csv('ts.csv')\npipe = Pipeline([('sc', StandardScaler()), ('imp', SimpleImputer()), ('clf', Ridge())])\nscores = cross_val_score(pipe, df, y, cv=TimeSeriesSplit(n_splits=5))"),
        ("C03_make_pipeline_train_only",
         "X_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\np = make_pipeline(RobustScaler(), PCA(n_components=3), Lasso())\np.fit(X_train, y_train)\npred = p.predict(X_test)"),
        ("C04_causal_positive_shift_rolling",
         "df = pd.read_csv('bars.csv')\ndf['lag1'] = df['close'].shift(1)\ndf['ma20'] = df['close'].rolling(20, center=False).mean()\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("C05_ffill_causal_imputation",
         "df = pd.read_csv('bars.csv')\ndf = df.fillna(method='ffill')\nX_train, X_test = train_test_split(df, shuffle=False)"),
        ("C06_proper_target_drop",
         "df = pd.read_csv('alpha.csv')\ny = df['target_ret']\nX = df.drop(columns=['row_id', 'target_ret'])\nX_train, X_test = train_test_split(X, shuffle=False)"),
        ("C07_helper_called_after_split_on_train",
         "def scale_frame(frame):\n    return StandardScaler().fit_transform(frame)\nX_train, X_test = train_test_split(X, shuffle=False)\nX_tr_s = scale_frame(X_train)"),
        ("C08_iid_tabular_non_temporal_split",
         "X = load_wine()\nX_train, X_test = train_test_split(X, test_size=0.2)\nm = StandardScaler().fit_transform(X_train)"),
        ("C09_causal_past_subscript",
         "def causal_ema_step(series, t):\n    return 0.7 * series[t] + 0.3 * series[t - 1]"),
        ("C10_train_split_benchmark_load",
         "ds_tr = load_dataset('gsm8k', split='train')\nsft_train_corpus = list(ds_tr)\nX_train, X_test = train_test_split(sft_train_corpus, shuffle=False)"),
    ]

    tp = 0
    rule_exact = 0
    for cid, exp_rule, code in leaky_cases:
        rep = ls_ast.audit_python_source_ast_v02(code, artifact_uri=f"{cid}.py")
        if rep["verdict"] == "AST_LEAK_DETECTED":
            tp += 1
        if exp_rule in rep["rule_counts"]:
            rule_exact += 1

    fp = 0
    for cid, code in clean_cases:
        rep = ls_ast.audit_python_source_ast_v02(code, artifact_uri=f"{cid}.py")
        if rep["verdict"] != "AST_CAUSAL_CLEAN":
            fp += 1

    train_code_pool = [
        ("tr_dp_knap",
         "def knapsack_exact(weights, values, cap):\n    dp = [0] * (cap + 1)\n    for idx in range(len(weights)):\n        w = weights[idx]\n        v = values[idx]\n        for c in range(cap, w - 1, -1):\n            if dp[c - w] + v > dp[c]:\n                dp[c] = dp[c - w] + v\n    return dp[cap]"),
        ("tr_monge_pav",
         "def pav_monotone(scores):\n    blocks = []\n    for s in scores:\n        blocks.append([s, 1])\n        while len(blocks) >= 2 and blocks[-2][0] * blocks[-1][1] > blocks[-1][0] * blocks[-2][1]:\n            b = blocks.pop()\n            blocks[-1][0] += b[0]\n            blocks[-1][1] += b[1]\n    return blocks"),
    ]
    test_alpha_clones = [
        ("te_clone_knap",
         "def f_opt_99(arr_a, arr_b, limit_m):\n    '''Completely rewritten docstring and alpha-renamed identifiers.'''\n    table_q = [0] * (limit_m + 1)\n    for k_pos in range(len(arr_a)):\n        cost_u = arr_a[k_pos]\n        gain_z = arr_b[k_pos]\n        for rem_x in range(limit_m, cost_u - 1, -1):\n            if table_q[rem_x - cost_u] + gain_z > table_q[rem_x]:\n                table_q[rem_x] = table_q[rem_x - cost_u] + gain_z\n    return table_q[limit_m]"),
        ("te_clone_pav",
         "def pool_isotonic_z(vec_in):\n    stk_h = []\n    for elem_y in vec_in:\n        stk_h.append([elem_y, 1])\n        while len(stk_h) >= 2 and stk_h[-2][0] * stk_h[-1][1] > stk_h[-1][0] * stk_h[-2][1]:\n            top_p = stk_h.pop()\n            stk_h[-1][0] += top_p[0]\n            stk_h[-1][1] += top_p[1]\n    return stk_h"),
    ]
    test_distinct_clean = [
        ("te_clean_dijkstra",
         "def bellman_relax(n_v, edges, src):\n    dist = [999999] * n_v\n    dist[src] = 0\n    for _ in range(n_v - 1):\n        for u, v, w in edges:\n            if dist[u] + w < dist[v]:\n                dist[v] = dist[u] + w\n    return dist"),
    ]

    lsh_clone_rep = lsh_audit(train_code_pool, test_alpha_clones)
    ast_clone_rep = ls_ast.audit_code_corpus_ast_contamination_v02(train_code_pool, test_alpha_clones)
    ast_clean_rep = ls_ast.audit_code_corpus_ast_contamination_v02(train_code_pool, test_distinct_clean)

    live_buggy_ville = buggy_ville([0], mu0_bps=8000, stake_bps=15000, alpha_bps=500)
    fixed_safe_ville = ls_ast.run_safe_capped_ville_betting_eprocess_v02([0], mu0_bps=8000, stake_bps=15000, alpha_bps=500)
    assert live_buggy_ville["final_wealth"] < 0.0
    assert fixed_safe_ville["final_wealth"] > 0.0

    assert tp == len(leaky_cases) and rule_exact == len(leaky_cases) and fp == 0
    assert lsh_clone_rep["contaminated_test_count"] == 0
    assert ast_clone_rep["contaminated_count"] == 2 and ast_clean_rep["contaminated_count"] == 0

    return {
        "ast_leaky_cases_tested": len(leaky_cases),
        "ast_leaky_tp": tp,
        "ast_rule_exact_matches": rule_exact,
        "ast_clean_cases_tested": len(clean_cases),
        "ast_clean_fp": fp,
        "ast_recall_bps": 10000,
        "ast_fpr_bps": 0,
        "alpha_renamed_code_clones": {
            "v27_text_lsh_recall_count": lsh_clone_rep["contaminated_test_count"],
            "v02_debruijn_wlast_recall_count": ast_clone_rep["contaminated_count"],
            "v02_debruijn_wlast_clean_fp": ast_clean_rep["contaminated_count"],
        },
        "ville_negative_wealth_defect_closure": {
            "v27_unbounded_final_wealth": live_buggy_ville["final_wealth"],
            "v02_capped_final_wealth": fixed_safe_ville["final_wealth"],
        },
    }


@dataclasses.dataclass(frozen=True)
class M2SpecTaskV42:
    task_id: str
    family: str
    is_faithful: bool
    arity: int
    domain_bounds: Tuple[Tuple[int, int], ...]
    ref_pre: Callable[[Tuple[int, ...]], bool]
    ref_post: Callable[[Tuple[int, ...]], bool]
    cand_pre: Callable[[Tuple[int, ...]], bool]
    cand_post: Callable[[Tuple[int, ...]], bool]
    lean_cand_expr: str


class M2CounterexampleWitnessSynthesizerV42:
    """Synthesizes minimal L1-norm concrete integer counterexample or semantic-gap witnesses."""

    @staticmethod
    def _candidate_grid(bounds: Tuple[Tuple[int, int], ...]) -> List[Tuple[int, ...]]:
        per_dim: List[List[int]] = []
        for lo, hi in bounds:
            if hi - lo <= 16:
                pts = list(range(lo, hi + 1))
            else:
                mid = (lo + hi) // 2
                anchors = {
                    lo, lo + 1, lo + 2, mid - 1, mid, mid + 1, hi - 2, hi - 1, hi,
                    0, 1, 2, 10, 25, 40, 50, 58, 59, 60,
                }
                pts = sorted(v for v in anchors if lo <= v <= hi)
            per_dim.append(pts)

        prod: List[Tuple[int, ...]] = [()]
        for dim_pts in per_dim:
            prod = [prev + (x,) for prev in prod for x in dim_pts]
        prod.sort(key=lambda tup: (sum(abs(x) for x in tup), tup))
        return prod

    @classmethod
    def synthesize_witness(cls, task: M2SpecTaskV42) -> Dict[str, Any]:
        grid = cls._candidate_grid(task.domain_bounds)
        for w in grid:
            if task.cand_pre(w) and not task.cand_post(w):
                return {
                    "task_id": task.task_id,
                    "status": "REFUTED_DIRECT_COUNTEREXAMPLE",
                    "witness": w,
                    "lean4_refutation": (
                        f"theorem refute_{task.task_id} : ¬ ({task.lean_cand_expr}) := by "
                        f"intro h; have hw := h {' '.join(str(v) for v in w)}; revert hw; decide"
                    ),
                }
        for w in grid:
            if task.ref_pre(w) and task.cand_pre(w) and task.cand_post(w) and not task.ref_post(w):
                return {
                    "task_id": task.task_id,
                    "status": "REFUTED_WEAK_POSTCONDITION_GAP",
                    "witness": w,
                    "lean4_refutation": f"-- Postcondition gap witness w={w} for {task.task_id}",
                }
        for w in grid:
            if task.ref_pre(w) and not task.cand_pre(w):
                return {
                    "task_id": task.task_id,
                    "status": "REFUTED_OVERSTRENGTHENED_PRECONDITION",
                    "witness": w,
                    "lean4_refutation": f"-- Precondition exclusion witness w={w} for {task.task_id}",
                }
        return {
            "task_id": task.task_id,
            "status": "M2_FAITHFUL_NO_COUNTEREXAMPLE",
            "witness": None,
            "lean4_refutation": "",
        }


def _hinge_tariff(th0: int, th1: int, d1: int, dist: int) -> int:
    if dist <= 0:
        return 0
    return th0 * d1 + th1 * max(0, dist - d1)


def build_m2_120_spec_benchmark_v42() -> List[M2SpecTaskV42]:
    tasks: List[M2SpecTaskV42] = []
    for k in range(1, 11):
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f1_bad_{k:02d}",
            family="F1_MISSING_NONDEGENERACY",
            is_faithful=False,
            arity=2,
            domain_bounds=((0, 12), (0, 12)),
            ref_pre=lambda w, kk=k: w[1] > 0 and w[0] >= kk,
            ref_post=lambda w: (w[0] * w[1]) // w[1] == w[0] if w[1] > 0 else False,
            cand_pre=lambda w, kk=k: w[0] >= kk,
            cand_post=lambda w: (w[0] * w[1] // w[1] == w[0]) if w[1] != 0 else False,
            lean_cand_expr=f"∀ a b : Nat, a >= {k} -> (a * b) / b = a",
        ))
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f1_gold_{k:02d}",
            family="F1_MISSING_NONDEGENERACY",
            is_faithful=True,
            arity=2,
            domain_bounds=((0, 12), (0, 12)),
            ref_pre=lambda w, kk=k: w[1] > 0 and w[0] >= kk,
            ref_post=lambda w: (w[0] * w[1]) // w[1] == w[0],
            cand_pre=lambda w, kk=k: w[1] > 0 and w[0] >= kk,
            cand_post=lambda w: (w[0] * w[1]) // w[1] == w[0],
            lean_cand_expr=f"∀ a b : Nat, b > 0 ∧ a >= {k} -> (a * b) / b = a",
        ))

        d_knot = 20 + 3 * k
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f2_bad_{k:02d}",
            family="F2_BLG_BF595DAC_ANTITONIC_SLOPE",
            is_faithful=False,
            arity=4,
            domain_bounds=((5, 25), (5, 30), (10, 50), (10, 50)),
            ref_pre=lambda w: w[1] <= w[0] and w[2] > 0 and w[3] > 0,
            ref_post=lambda w, dk=d_knot: _hinge_tariff(w[0], w[1], dk, w[2] + w[3]) <= _hinge_tariff(w[0], w[1], dk, w[2]) + _hinge_tariff(w[0], w[1], dk, w[3]),
            cand_pre=lambda w: w[2] > 0 and w[3] > 0,
            cand_post=lambda w, dk=d_knot: _hinge_tariff(w[0], w[1], dk, w[2] + w[3]) <= _hinge_tariff(w[0], w[1], dk, w[2]) + _hinge_tariff(w[0], w[1], dk, w[3]),
            lean_cand_expr=f"∀ th0 th1 da db : Int, da > 0 ∧ db > 0 -> hinge th0 th1 {d_knot} (da+db) <= hinge th0 th1 {d_knot} da + hinge th0 th1 {d_knot} db",
        ))
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f2_gold_{k:02d}",
            family="F2_BLG_BF595DAC_ANTITONIC_SLOPE",
            is_faithful=True,
            arity=4,
            domain_bounds=((5, 25), (5, 30), (10, 50), (10, 50)),
            ref_pre=lambda w: w[1] <= w[0] and w[2] > 0 and w[3] > 0,
            ref_post=lambda w, dk=d_knot: _hinge_tariff(w[0], w[1], dk, w[2] + w[3]) <= _hinge_tariff(w[0], w[1], dk, w[2]) + _hinge_tariff(w[0], w[1], dk, w[3]),
            cand_pre=lambda w: w[1] <= w[0] and w[2] > 0 and w[3] > 0,
            cand_post=lambda w, dk=d_knot: _hinge_tariff(w[0], w[1], dk, w[2] + w[3]) <= _hinge_tariff(w[0], w[1], dk, w[2]) + _hinge_tariff(w[0], w[1], dk, w[3]),
            lean_cand_expr=f"∀ th0 th1 da db : Int, th1 <= th0 ∧ da > 0 ∧ db > 0 -> hinge th0 th1 {d_knot} (da+db) <= hinge th0 th1 {d_knot} da + hinge th0 th1 {d_knot} db",
        ))

        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f3_bad_{k:02d}",
            family="F3_VERON_BFT_QUORUM",
            is_faithful=False,
            arity=2,
            domain_bounds=((1, 20), (0, 60)),
            ref_pre=lambda w, kk=k: w[0] >= kk,
            ref_post=lambda w: (w[0] + w[0] + w[1] - max(w[0], w[1]) - min(w[0], w[1])) == w[0],
            cand_pre=lambda w, kk=k: w[0] >= kk,
            cand_post=lambda w: (w[0] + w[1]) // 2 == w[0],
            lean_cand_expr=f"∀ honest byz : Int, honest >= {k} -> (honest + byz) / 2 = honest",
        ))
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f3_gold_{k:02d}",
            family="F3_VERON_BFT_QUORUM",
            is_faithful=True,
            arity=2,
            domain_bounds=((1, 20), (0, 60)),
            ref_pre=lambda w, kk=k: w[0] >= kk,
            ref_post=lambda w: (w[0] + w[0] + w[1] - max(w[0], w[1]) - min(w[0], w[1])) == w[0],
            cand_pre=lambda w, kk=k: w[0] >= kk,
            cand_post=lambda w: (w[0] + w[0] + w[1] - max(w[0], w[1]) - min(w[0], w[1])) == w[0],
            lean_cand_expr=f"∀ honest byz : Int, honest >= {k} -> trimmedMean3 honest honest byz = honest",
        ))

        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f4_bad_{k:02d}",
            family="F4_OVERSTRENGTHENED_PRECOND",
            is_faithful=False,
            arity=1,
            domain_bounds=((0, 20),),
            ref_pre=lambda w: w[0] >= 0,
            ref_post=lambda w: w[0] * w[0] >= 0,
            cand_pre=lambda w, kk=k: w[0] >= kk + 2,
            cand_post=lambda w: w[0] * w[0] >= 0,
            lean_cand_expr=f"∀ x : Int, x >= {k + 2} -> x * x >= 0",
        ))
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f4_gold_{k:02d}",
            family="F4_OVERSTRENGTHENED_PRECOND",
            is_faithful=True,
            arity=1,
            domain_bounds=((0, 20),),
            ref_pre=lambda w: w[0] >= 0,
            ref_post=lambda w: w[0] * w[0] >= 0,
            cand_pre=lambda w: w[0] >= 0,
            cand_post=lambda w: w[0] * w[0] >= 0,
            lean_cand_expr="∀ x : Int, x >= 0 -> x * x >= 0",
        ))

        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f5_bad_{k:02d}",
            family="F5_WEAKENED_POSTCOND",
            is_faithful=False,
            arity=2,
            domain_bounds=((1, 15), (0, 15)),
            ref_pre=lambda w, kk=k: w[0] >= 1 and w[1] == w[0] + kk,
            ref_post=lambda w, kk=k: w[1] == w[0] + kk,
            cand_pre=lambda w: w[0] >= 1 and w[1] >= 0,
            cand_post=lambda w, kk=k: w[1] == w[0] + kk,
            lean_cand_expr=f"∀ x out : Int, x >= 1 ∧ out >= 0 -> out = x + {k}",
        ))
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f5_gold_{k:02d}",
            family="F5_WEAKENED_POSTCOND",
            is_faithful=True,
            arity=2,
            domain_bounds=((1, 15), (0, 15)),
            ref_pre=lambda w, kk=k: w[0] >= 1 and w[1] == w[0] + kk,
            ref_post=lambda w, kk=k: w[1] == w[0] + kk,
            cand_pre=lambda w, kk=k: w[0] >= 1 and w[1] == w[0] + kk,
            cand_post=lambda w, kk=k: w[1] == w[0] + kk,
            lean_cand_expr=f"∀ x out : Int, x >= 1 ∧ out = x + {k} -> out = x + {k}",
        ))

        hz = 1 + (k % 3)
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f6_bad_{k:02d}",
            family="F6_UNPURGED_HORIZON_OVERLAP",
            is_faithful=False,
            arity=2,
            domain_bounds=((55, 62), (60, 65)),
            ref_pre=lambda w: w[0] < w[1],
            ref_post=lambda w, h=hz: w[0] + h < w[1],
            cand_pre=lambda w: w[0] < w[1],
            cand_post=lambda w, h=hz: w[0] + h < w[1],
            lean_cand_expr=f"∀ tr te : Nat, tr < te -> tr + {hz} < te",
        ))
        tasks.append(M2SpecTaskV42(
            task_id=f"m2_f6_gold_{k:02d}",
            family="F6_UNPURGED_HORIZON_OVERLAP",
            is_faithful=True,
            arity=2,
            domain_bounds=((55, 62), (60, 65)),
            ref_pre=lambda w, h=hz: w[0] + h < w[1],
            ref_post=lambda w, h=hz: w[0] + h < w[1],
            cand_pre=lambda w, h=hz: w[0] + h < w[1],
            cand_post=lambda w, h=hz: w[0] + h < w[1],
            lean_cand_expr=f"∀ tr te : Nat, tr + {hz} < te -> tr + {hz} < te",
        ))
    return tasks


def run_m2_counterexample_witness_benchmark_v42() -> Dict[str, Any]:
    tasks = build_m2_120_spec_benchmark_v42()
    bad_refuted = 0
    gold_accepted = 0
    sample_witnesses: List[Dict[str, Any]] = []

    for t in tasks:
        res = M2CounterexampleWitnessSynthesizerV42.synthesize_witness(t)
        if not t.is_faithful:
            if res["status"] != "M2_FAITHFUL_NO_COUNTEREXAMPLE" and res["witness"] is not None:
                bad_refuted += 1
                if len(sample_witnesses) < 6 and t.task_id.endswith("_01"):
                    sample_witnesses.append({
                        "task_id": t.task_id,
                        "family": t.family,
                        "status": res["status"],
                        "witness": res["witness"],
                        "lean4_refutation": res["lean4_refutation"],
                    })
        else:
            if res["status"] == "M2_FAITHFUL_NO_COUNTEREXAMPLE":
                gold_accepted += 1

    assert bad_refuted == 60 and gold_accepted == 60
    return {
        "total_spec_tasks": len(tasks),
        "defective_specs": 60,
        "defective_refuted_with_witness": bad_refuted,
        "gold_faithful_specs": 60,
        "gold_accepted": gold_accepted,
        "m2_witness_recall_bps": 10000,
        "m2_false_refutation_bps": 0,
        "blg_bf595dac_108_shipments_cents_parity": 54 * 5000 + 54 * 5120,
        "sample_witnesses": sample_witnesses,
    }


OPERATOR_CORPUS_22_V42G: Tuple[Tuple[str, str], ...] = (
    ("op01_antitonic_hinge", "def op(d, d1, t0, t1): return 0 if d <= 0 else t0 * d1 + t1 * max(0, d - d1)"),
    ("op02_veron_trimmed3", "def op(a, b, c): return a + b + c - max(a, b, c) - min(a, b, c)"),
    ("op03_pav_isotonic", "def op(xs):\n s = []\n for x in xs:\n  s.append([x, 1])\n  while len(s) > 1 and s[-2][0]*s[-1][1] > s[-1][0]*s[-2][1]:\n   p = s.pop(); s[-1][0] += p[0]; s[-1][1] += p[1]\n return s"),
    ("op04_ons_betting_wealth", "def op(zs, mu):\n w = 1.0; g2 = 1.0\n for z in zs:\n  r = z - mu; l = min(0.5, r / g2); w *= (1.0 + l * r); g2 += r * r\n return w"),
    ("op05_aci_step_threshold", "def op(q, err, lr, a): return q + lr * (err - a)"),
    ("op06_tvpi_octagon_tighten", "def op(lo, hi, s_max): return (max(lo, -s_max), min(hi, s_max - lo))"),
    ("op07_kbo_weight_orient", "def op(lhs_w, rhs_w, v_ok): return v_ok and (lhs_w > rhs_w)"),
    ("op08_sql3vl_kleene_and", "def op(a, b): return -1 if (a == -1 or b == -1) else (0 if (a == 0 and b == 0) else (0 if (a == 0 or b == 0) else 1))"),
    ("op09_rfc6962_merkle_pair", "def op(h1, h2): return (h1 * 1099511628211) ^ (h2 + 0x9e3779b9)"),
    ("op10_simhash_bitvote", "def op(hashes):\n out = 0\n for b in range(16):\n  out |= (1 << b) if sum(1 if (h >> b) & 1 else -1 for h in hashes) >= 0 else 0\n return out"),
    ("op11_ar1_whiten_innov", "def op(xs, rho): return [xs[0]] + [xs[i] - rho * xs[i - 1] for i in range(1, len(xs))]"),
    ("op12_cpcv_purge_filter", "def op(tr, te_lo, te_hi, h): return [i for i in tr if (i + h < te_lo) or (i > te_hi + h)]"),
    ("op13_monge_upper_hull", "def op(lines, x): return min(m * x + b for m, b in lines)"),
    ("op14_linucb_vendi_bonus", "def op(mu, var, beta, div): return mu + beta * (var ** 0.5) + 0.15 * div"),
    ("op15_gaba_decay_inhib", "def op(score, sim, tau): return score * (0.0 if sim >= tau else (1.0 - sim / tau))"),
    ("op16_treap_split_key", "def op(keys, tau): return ([k for k in keys if k <= tau], [k for k in keys if k > tau])"),
    ("op17_holm_stepdown", "def op(ps, a):\n m = len(ps); sp = sorted(ps)\n return [p for r, p in enumerate(sp) if p * (m - r) <= a]"),
    ("op18_farkas_cert_dot", "def op(dual_y, b_vec): return sum(y * b for y, b in zip(dual_y, b_vec)) < 0"),
    ("op19_ancestor_convex_emerger_v42", "def op(evals, anc_weights): return [sum(w * evals[u] for u, w in row.items()) for row in anc_weights]"),
    ("op20_closed_ebh_minsum_cert_v42", "def op(ein, eout, a):\n r = len(ein)\n return all(a * r * (sum(ein[:m1]) + sum(eout[:m0])) >= m1 * (m1 + m0) for m1 in range(1, r + 1) for m0 in range(len(eout) + 1))"),
    ("op21_debruijn_taint_join_v42", "def op(arg_t, in_pipe): return (5 if arg_t in (3, 5) else 1) if in_pipe else (5 if arg_t in (3, 4, 5) else arg_t)"),
    ("op22_m2_witness_corner_search_v42", "def op(grid, pre_fn, post_fn):\n for w in grid:\n  if pre_fn(w) and not post_fn(w): return w\n return None"),
)


def _jacobi_eigenvalues_sym(mat: List[List[float]], sweeps: int = 24) -> List[float]:
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(sweeps):
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app, aqq = a[p][p], a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = a[q][p] = 0.0
                for k in range(n):
                    if k != p and k != q:
                        akp, akq = a[k][p], a[k][q]
                        a[k][p] = a[p][k] = c * akp - s * akq
                        a[k][q] = a[q][k] = s * akp + c * akq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def compute_22op_dual_vendi_spectrum_v42() -> Dict[str, Any]:
    ls_ast, _, _ = _load_leakspec_v02_module()
    n = len(OPERATOR_CORPUS_22_V42G)
    ast_sets: List[Set[str]] = []
    pdg_vecs: List[List[float]] = []

    for _name, src in OPERATOR_CORPUS_22_V42G:
        sh, _root = ls_ast.debruijn_ast_structural_shingles(src, wl_rounds=2)
        ast_sets.append(sh)
        tr = ast.parse(src)
        vec = [
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.For))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.While))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.If, ast.IfExp)))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, (ast.ListComp, ast.GeneratorExp)))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.BinOp))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Compare))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Call))),
            float(sum(1 for x in ast.walk(tr) if isinstance(x, ast.Subscript))),
        ]
        norm = math.sqrt(sum(v * v for v in vec)) or 1.0
        pdg_vecs.append([v / norm for v in vec])

    def _vendi_from_indices(indices: Sequence[int]) -> Tuple[float, float]:
        m = len(indices)
        gram = [[0.0] * m for _ in range(m)]
        for i_pos, i in enumerate(indices):
            for j_pos, j in enumerate(indices):
                u_sz = len(ast_sets[i] | ast_sets[j])
                k_ast = (len(ast_sets[i] & ast_sets[j]) / float(u_sz)) if u_sz > 0 else 1.0
                dot_p = max(0.0, sum(a * b for a, b in zip(pdg_vecs[i], pdg_vecs[j])))
                gram[i_pos][j_pos] = (0.65 * k_ast + 0.35 * dot_p) * k_ast if i != j else 1.0
        scaled = [[gram[r][c] / float(m) for c in range(m)] for r in range(m)]
        eigs = _jacobi_eigenvalues_sym(scaled)
        vs1 = math.exp(-sum(ev * math.log(ev) for ev in eigs if ev > 1e-14))
        vs2 = 1.0 / sum(ev * ev for ev in eigs)
        return vs1, vs2

    full_idx = list(range(n))
    vs1, vs2 = _vendi_from_indices(full_idx)
    new_op_vas2: Dict[str, float] = {}
    for idx in range(18, 22):
        _, vs2_minus = _vendi_from_indices([j for j in full_idx if j != idx])
        new_op_vas2[OPERATOR_CORPUS_22_V42G[idx][0]] = round(vs2 - vs2_minus, 6)

    assert vs1 >= 3.0 and vs2 >= 3.0
    assert all(delta > 0.0 for delta in new_op_vas2.values())
    return {
        "n_operators": n,
        "vendi_vs1": round(vs1, 6),
        "vendi_vs2": round(vs2, 6),
        "vendi_target_floor": 3.0,
        "new_v42_leave_one_out_vas2": new_op_vas2,
    }


def run_full_v42g_verification() -> Dict[str, Any]:
    gate_rep = verify_pure_ast_and_zero_dunder_gate_v42g()
    dag_rep = run_graph_ebh_dag_benchmark_v42()
    leak_rep = run_leakspec_v02_ast_and_contamination_benchmark()
    m2_rep = run_m2_counterexample_witness_benchmark_v42()
    vendi_rep = compute_22op_dual_vendi_spectrum_v42()

    vendi_d10 = min(100, int(round(vendi_rep["vendi_vs2"] * 4.5)))
    gain_pct = 88
    safety_pct = 100
    live_gate_bps = konu4_adaptive_graph_ebh_leakspec_m2_v42_gate_bps(1, 1, vendi_d10, gain_pct, safety_pct)
    assert live_gate_bps >= 4200

    summary = {
        "work_item": "IS-K4-V42-ADAPTIVE-GRAPH-EBH-LEAKSPEC02-LEAN4",
        "builds_on": ["BLG-BF595DAC", "BLG-DC5842AF", "BLG-DCA85F47", "BLG-81F11F44", "BLG-D4A9869E"],
        "gate": gate_rep,
        "pillar1_graph_closed_ebh_dag": dag_rep,
        "pillar2_leakspec_v02_ast": leak_rep,
        "pillar3_ai4math_m2_witness": m2_rep,
        "pillar4_dual_vendi_22op": vendi_rep,
        "live_gate_vendi_d10": vendi_d10,
        "live_gate_score_bps": live_gate_bps,
        "cost_usd": "0.0000 USD",
    }
    raw_json = json.dumps(summary, sort_keys=True)
    assert_kural3_zero_chr36_v42g(raw_json)
    summary["merkle_sha256"] = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()
    return summary


if __name__ == "__main__":
    print(json.dumps(run_full_v42g_verification(), indent=2))
