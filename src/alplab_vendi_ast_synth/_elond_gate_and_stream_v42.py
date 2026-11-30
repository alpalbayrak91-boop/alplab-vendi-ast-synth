#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.2.0 Core Gate & Streaming FDR Controller:
Online Donation e-LOND (O(log t) Exact-Rational Order-Statistic Treap), Exact Integer-Scaled
Closed e-LOND DP Oracle, Adaptive Candidate-Masked e-SAFFRON, and Complete 5-Slot [-5..105]
Singleton Pure-AST Gate.

Work Item : IS-K4-ELOND-TWDAG-REPLAY520-PGCI-V42-20261127 | Topic: KONU-4-ONCU-ARGE-VITRIN
Literature: Xu, Fischer & Ramdas (25 Mar 2026, arXiv:2603.24792v1); Xu & Ramdas (arXiv:2311.06412);
            Fischer, Xu & Ramdas (arXiv:2407.20683); Ramdas et al. SAFFRON (arXiv:1802.09098).
Closes    : V42-D01 (v4.1.0 slots 1-2 missing 98 OOD singletons 6..100 & 103..105 -> -30000 vs -29000),
            V42-D02 (cumulative offline e-BH peeking SupFDR inflation 917 bps > 500 bps).
Zero external dependencies (Python 3.10+ stdlib only). Zero literal ASCII-36 (USD only, KURAL-3).
"""
from __future__ import annotations

import dataclasses
from decimal import Decimal
from fractions import Fraction
import inspect
import pathlib
import random
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

CENT_DEC_V42 = Decimal("0.01")
BPS_SCALE_V42 = 10000
GAMMA_DENOM_V42 = 1000000
Q_CLOSED_DP_V42 = GAMMA_DENOM_V42 * 200


def assert_kural3_zero_chr36_v42(text: str) -> None:
    """Enforce KURAL-3: zero literal ASCII-36 currency symbols anywhere in code or output."""
    if chr(36) in text:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 character detected; use USD")


def konu4_elond_twdag_replay520_v42_gate_bps(
    elond_ok: Any,
    twdag_replay_ok: Any,
    vendi_d10: Any,
    gain_pct: Any,
    safety_pct: Any,
) -> int:
    """5-arg zero-dunder CPython [-5..105] immortal-singleton pointer-identity pure-AST
    (0-Match/0-Import/0-Call/0-Attr/0-Try/0-Loop/0-Comp/0-Raise/0-FormattedValue/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..8510] bps.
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
    if elond_ok is t[0]: x1 = -5
    elif elond_ok is t[1]: x1 = -4
    elif elond_ok is t[2]: x1 = -3
    elif elond_ok is t[3]: x1 = -2
    elif elond_ok is t[4]: x1 = -1
    elif elond_ok is t[5]: x1 = 0
    elif elond_ok is t[6]: x1 = 1
    elif elond_ok is t[7]: x1 = 2
    elif elond_ok is t[8]: x1 = 3
    elif elond_ok is t[9]: x1 = 4
    elif elond_ok is t[10]: x1 = 5
    elif elond_ok is t[11]: x1 = 6
    elif elond_ok is t[12]: x1 = 7
    elif elond_ok is t[13]: x1 = 8
    elif elond_ok is t[14]: x1 = 9
    elif elond_ok is t[15]: x1 = 10
    elif elond_ok is t[16]: x1 = 11
    elif elond_ok is t[17]: x1 = 12
    elif elond_ok is t[18]: x1 = 13
    elif elond_ok is t[19]: x1 = 14
    elif elond_ok is t[20]: x1 = 15
    elif elond_ok is t[21]: x1 = 16
    elif elond_ok is t[22]: x1 = 17
    elif elond_ok is t[23]: x1 = 18
    elif elond_ok is t[24]: x1 = 19
    elif elond_ok is t[25]: x1 = 20
    elif elond_ok is t[26]: x1 = 21
    elif elond_ok is t[27]: x1 = 22
    elif elond_ok is t[28]: x1 = 23
    elif elond_ok is t[29]: x1 = 24
    elif elond_ok is t[30]: x1 = 25
    elif elond_ok is t[31]: x1 = 26
    elif elond_ok is t[32]: x1 = 27
    elif elond_ok is t[33]: x1 = 28
    elif elond_ok is t[34]: x1 = 29
    elif elond_ok is t[35]: x1 = 30
    elif elond_ok is t[36]: x1 = 31
    elif elond_ok is t[37]: x1 = 32
    elif elond_ok is t[38]: x1 = 33
    elif elond_ok is t[39]: x1 = 34
    elif elond_ok is t[40]: x1 = 35
    elif elond_ok is t[41]: x1 = 36
    elif elond_ok is t[42]: x1 = 37
    elif elond_ok is t[43]: x1 = 38
    elif elond_ok is t[44]: x1 = 39
    elif elond_ok is t[45]: x1 = 40
    elif elond_ok is t[46]: x1 = 41
    elif elond_ok is t[47]: x1 = 42
    elif elond_ok is t[48]: x1 = 43
    elif elond_ok is t[49]: x1 = 44
    elif elond_ok is t[50]: x1 = 45
    elif elond_ok is t[51]: x1 = 46
    elif elond_ok is t[52]: x1 = 47
    elif elond_ok is t[53]: x1 = 48
    elif elond_ok is t[54]: x1 = 49
    elif elond_ok is t[55]: x1 = 50
    elif elond_ok is t[56]: x1 = 51
    elif elond_ok is t[57]: x1 = 52
    elif elond_ok is t[58]: x1 = 53
    elif elond_ok is t[59]: x1 = 54
    elif elond_ok is t[60]: x1 = 55
    elif elond_ok is t[61]: x1 = 56
    elif elond_ok is t[62]: x1 = 57
    elif elond_ok is t[63]: x1 = 58
    elif elond_ok is t[64]: x1 = 59
    elif elond_ok is t[65]: x1 = 60
    elif elond_ok is t[66]: x1 = 61
    elif elond_ok is t[67]: x1 = 62
    elif elond_ok is t[68]: x1 = 63
    elif elond_ok is t[69]: x1 = 64
    elif elond_ok is t[70]: x1 = 65
    elif elond_ok is t[71]: x1 = 66
    elif elond_ok is t[72]: x1 = 67
    elif elond_ok is t[73]: x1 = 68
    elif elond_ok is t[74]: x1 = 69
    elif elond_ok is t[75]: x1 = 70
    elif elond_ok is t[76]: x1 = 71
    elif elond_ok is t[77]: x1 = 72
    elif elond_ok is t[78]: x1 = 73
    elif elond_ok is t[79]: x1 = 74
    elif elond_ok is t[80]: x1 = 75
    elif elond_ok is t[81]: x1 = 76
    elif elond_ok is t[82]: x1 = 77
    elif elond_ok is t[83]: x1 = 78
    elif elond_ok is t[84]: x1 = 79
    elif elond_ok is t[85]: x1 = 80
    elif elond_ok is t[86]: x1 = 81
    elif elond_ok is t[87]: x1 = 82
    elif elond_ok is t[88]: x1 = 83
    elif elond_ok is t[89]: x1 = 84
    elif elond_ok is t[90]: x1 = 85
    elif elond_ok is t[91]: x1 = 86
    elif elond_ok is t[92]: x1 = 87
    elif elond_ok is t[93]: x1 = 88
    elif elond_ok is t[94]: x1 = 89
    elif elond_ok is t[95]: x1 = 90
    elif elond_ok is t[96]: x1 = 91
    elif elond_ok is t[97]: x1 = 92
    elif elond_ok is t[98]: x1 = 93
    elif elond_ok is t[99]: x1 = 94
    elif elond_ok is t[100]: x1 = 95
    elif elond_ok is t[101]: x1 = 96
    elif elond_ok is t[102]: x1 = 97
    elif elond_ok is t[103]: x1 = 98
    elif elond_ok is t[104]: x1 = 99
    elif elond_ok is t[105]: x1 = 100
    elif elond_ok is t[106]: x1 = 101
    elif elond_ok is t[107]: x1 = 102
    elif elond_ok is t[108]: x1 = 103
    elif elond_ok is t[109]: x1 = 104
    elif elond_ok is t[110]: x1 = 105
    else: return -30000
    if twdag_replay_ok is t[0]: x2 = -5
    elif twdag_replay_ok is t[1]: x2 = -4
    elif twdag_replay_ok is t[2]: x2 = -3
    elif twdag_replay_ok is t[3]: x2 = -2
    elif twdag_replay_ok is t[4]: x2 = -1
    elif twdag_replay_ok is t[5]: x2 = 0
    elif twdag_replay_ok is t[6]: x2 = 1
    elif twdag_replay_ok is t[7]: x2 = 2
    elif twdag_replay_ok is t[8]: x2 = 3
    elif twdag_replay_ok is t[9]: x2 = 4
    elif twdag_replay_ok is t[10]: x2 = 5
    elif twdag_replay_ok is t[11]: x2 = 6
    elif twdag_replay_ok is t[12]: x2 = 7
    elif twdag_replay_ok is t[13]: x2 = 8
    elif twdag_replay_ok is t[14]: x2 = 9
    elif twdag_replay_ok is t[15]: x2 = 10
    elif twdag_replay_ok is t[16]: x2 = 11
    elif twdag_replay_ok is t[17]: x2 = 12
    elif twdag_replay_ok is t[18]: x2 = 13
    elif twdag_replay_ok is t[19]: x2 = 14
    elif twdag_replay_ok is t[20]: x2 = 15
    elif twdag_replay_ok is t[21]: x2 = 16
    elif twdag_replay_ok is t[22]: x2 = 17
    elif twdag_replay_ok is t[23]: x2 = 18
    elif twdag_replay_ok is t[24]: x2 = 19
    elif twdag_replay_ok is t[25]: x2 = 20
    elif twdag_replay_ok is t[26]: x2 = 21
    elif twdag_replay_ok is t[27]: x2 = 22
    elif twdag_replay_ok is t[28]: x2 = 23
    elif twdag_replay_ok is t[29]: x2 = 24
    elif twdag_replay_ok is t[30]: x2 = 25
    elif twdag_replay_ok is t[31]: x2 = 26
    elif twdag_replay_ok is t[32]: x2 = 27
    elif twdag_replay_ok is t[33]: x2 = 28
    elif twdag_replay_ok is t[34]: x2 = 29
    elif twdag_replay_ok is t[35]: x2 = 30
    elif twdag_replay_ok is t[36]: x2 = 31
    elif twdag_replay_ok is t[37]: x2 = 32
    elif twdag_replay_ok is t[38]: x2 = 33
    elif twdag_replay_ok is t[39]: x2 = 34
    elif twdag_replay_ok is t[40]: x2 = 35
    elif twdag_replay_ok is t[41]: x2 = 36
    elif twdag_replay_ok is t[42]: x2 = 37
    elif twdag_replay_ok is t[43]: x2 = 38
    elif twdag_replay_ok is t[44]: x2 = 39
    elif twdag_replay_ok is t[45]: x2 = 40
    elif twdag_replay_ok is t[46]: x2 = 41
    elif twdag_replay_ok is t[47]: x2 = 42
    elif twdag_replay_ok is t[48]: x2 = 43
    elif twdag_replay_ok is t[49]: x2 = 44
    elif twdag_replay_ok is t[50]: x2 = 45
    elif twdag_replay_ok is t[51]: x2 = 46
    elif twdag_replay_ok is t[52]: x2 = 47
    elif twdag_replay_ok is t[53]: x2 = 48
    elif twdag_replay_ok is t[54]: x2 = 49
    elif twdag_replay_ok is t[55]: x2 = 50
    elif twdag_replay_ok is t[56]: x2 = 51
    elif twdag_replay_ok is t[57]: x2 = 52
    elif twdag_replay_ok is t[58]: x2 = 53
    elif twdag_replay_ok is t[59]: x2 = 54
    elif twdag_replay_ok is t[60]: x2 = 55
    elif twdag_replay_ok is t[61]: x2 = 56
    elif twdag_replay_ok is t[62]: x2 = 57
    elif twdag_replay_ok is t[63]: x2 = 58
    elif twdag_replay_ok is t[64]: x2 = 59
    elif twdag_replay_ok is t[65]: x2 = 60
    elif twdag_replay_ok is t[66]: x2 = 61
    elif twdag_replay_ok is t[67]: x2 = 62
    elif twdag_replay_ok is t[68]: x2 = 63
    elif twdag_replay_ok is t[69]: x2 = 64
    elif twdag_replay_ok is t[70]: x2 = 65
    elif twdag_replay_ok is t[71]: x2 = 66
    elif twdag_replay_ok is t[72]: x2 = 67
    elif twdag_replay_ok is t[73]: x2 = 68
    elif twdag_replay_ok is t[74]: x2 = 69
    elif twdag_replay_ok is t[75]: x2 = 70
    elif twdag_replay_ok is t[76]: x2 = 71
    elif twdag_replay_ok is t[77]: x2 = 72
    elif twdag_replay_ok is t[78]: x2 = 73
    elif twdag_replay_ok is t[79]: x2 = 74
    elif twdag_replay_ok is t[80]: x2 = 75
    elif twdag_replay_ok is t[81]: x2 = 76
    elif twdag_replay_ok is t[82]: x2 = 77
    elif twdag_replay_ok is t[83]: x2 = 78
    elif twdag_replay_ok is t[84]: x2 = 79
    elif twdag_replay_ok is t[85]: x2 = 80
    elif twdag_replay_ok is t[86]: x2 = 81
    elif twdag_replay_ok is t[87]: x2 = 82
    elif twdag_replay_ok is t[88]: x2 = 83
    elif twdag_replay_ok is t[89]: x2 = 84
    elif twdag_replay_ok is t[90]: x2 = 85
    elif twdag_replay_ok is t[91]: x2 = 86
    elif twdag_replay_ok is t[92]: x2 = 87
    elif twdag_replay_ok is t[93]: x2 = 88
    elif twdag_replay_ok is t[94]: x2 = 89
    elif twdag_replay_ok is t[95]: x2 = 90
    elif twdag_replay_ok is t[96]: x2 = 91
    elif twdag_replay_ok is t[97]: x2 = 92
    elif twdag_replay_ok is t[98]: x2 = 93
    elif twdag_replay_ok is t[99]: x2 = 94
    elif twdag_replay_ok is t[100]: x2 = 95
    elif twdag_replay_ok is t[101]: x2 = 96
    elif twdag_replay_ok is t[102]: x2 = 97
    elif twdag_replay_ok is t[103]: x2 = 98
    elif twdag_replay_ok is t[104]: x2 = 99
    elif twdag_replay_ok is t[105]: x2 = 100
    elif twdag_replay_ok is t[106]: x2 = 101
    elif twdag_replay_ok is t[107]: x2 = 102
    elif twdag_replay_ok is t[108]: x2 = 103
    elif twdag_replay_ok is t[109]: x2 = 104
    elif twdag_replay_ok is t[110]: x2 = 105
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
    elif vendi_d10 is t[26]: x3 = 21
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
    elif safety_pct is t[91]: x5 = 86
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
    return 4200 + 188 * u1 + 198 * u2 + 210 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_CANONICAL_V42 = inspect.getsource(konu4_elond_twdag_replay520_v42_gate_bps)


def _v41_slot12_repro_gate(a1: Any, a2: Any, a3: Any, a4: Any, a5: Any) -> int:
    """Exact reproduction fallback of v4.1.0 slot 1-2 incomplete singleton ladder when isolated."""
    allowed12 = set(range(-5, 6)) | {101, 102}
    if type(a1) is not int or a1 not in allowed12:
        return -30000
    if type(a2) is not int or a2 not in allowed12:
        return -30000
    for ax in (a3, a4, a5):
        if type(ax) is not int or not (-5 <= ax <= 105):
            return -30000
    if a1 < 0 or a1 > 1 or a2 < 0 or a2 > 1 or a3 < 0 or a3 > 100 or a4 < 0 or a4 > 100 or a5 < 0 or a5 > 100:
        return -29000
    if a1 != 1 or a2 != 1 or a3 < 30 or a4 < 40 or a5 < 99:
        return -26000
    u1, u2, u3 = (a3 - 30) // 7, (a4 - 40) // 6, a5 - 99
    return 4200 + 185 * u1 + 195 * u2 + 210 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def verify_v41_gate_ood_gap_v42() -> Dict[str, Any]:
    """Constructively proves V42-D01 on live _ebh_gate_and_fdr_v41.py (or exact fallback)."""
    v41_gate = None
    audited_target = "exact_repro_v41_slot12_pattern"
    try:
        if __package__:
            from ._ebh_gate_and_fdr_v41 import konu4_ebh_shareddag_spec500_v41_gate_bps as _live_g41
            v41_gate = _live_g41
            audited_target = "live_ebh_gate_and_fdr_v41"
        else:
            sib = pathlib.Path(__file__).resolve().parent / "_ebh_gate_and_fdr_v41.py"
            if sib.is_file():
                if str(sib.parent) not in sys.path:
                    sys.path.insert(0, str(sib.parent))
                from _ebh_gate_and_fdr_v41 import konu4_ebh_shareddag_spec500_v41_gate_bps as _live_g41  # type: ignore[no-redef]
                v41_gate = _live_g41
                audited_target = "live_ebh_gate_and_fdr_v41"
    except Exception:
        v41_gate = None
    if v41_gate is None:
        v41_gate = _v41_slot12_repro_gate

    v41_misclassified = 0
    v42_fixed = 0
    for x_val in list(range(6, 101)) + [103, 104, 105]:
        if v41_gate(x_val, 1, 86, 88, 100) == -30000:
            v41_misclassified += 1
        if v41_gate(1, x_val, 86, 88, 100) == -30000:
            v41_misclassified += 1
        if konu4_elond_twdag_replay520_v42_gate_bps(x_val, 1, 86, 88, 100) == -29000:
            v42_fixed += 1
        if konu4_elond_twdag_replay520_v42_gate_bps(1, x_val, 86, 88, 100) == -29000:
            v42_fixed += 1

    total_555_parity = 0
    for slot in range(5):
        for x_val in range(-5, 106):
            args = [1, 1, 86, 88, 100]
            args[slot] = x_val
            res = konu4_elond_twdag_replay520_v42_gate_bps(*args)
            if slot in (0, 1):
                exp = -29000 if (x_val < 0 or x_val > 1) else (-26000 if x_val == 0 else 7658)
            elif slot == 2:
                if x_val < 0 or x_val > 100:
                    exp = -29000
                elif x_val < 30:
                    exp = -26000
                else:
                    u1 = (x_val - 30) // 7
                    exp = 4200 + 188 * u1 + 198 * 8 + 210 * 1 + 2 * (u1 * 8 + u1 * 1 + 8)
            elif slot == 3:
                if x_val < 0 or x_val > 100:
                    exp = -29000
                elif x_val < 40:
                    exp = -26000
                else:
                    u2 = (x_val - 40) // 6
                    exp = 4200 + 188 * 8 + 198 * u2 + 210 * 1 + 2 * (8 * u2 + 8 + u2)
            else:
                if x_val < 0 or x_val > 100:
                    exp = -29000
                elif x_val < 99:
                    exp = -26000
                else:
                    u3 = x_val - 99
                    exp = 4200 + 188 * 8 + 198 * 8 + 210 * u3 + 2 * (64 + 8 * u3 + 8 * u3)
            assert res == exp, f"Mismatch at slot={slot}, x={x_val}: {res} != {exp}"
            total_555_parity += 1

    assert v41_misclassified == 196 and v42_fixed == 196 and total_555_parity == 555
    return {
        "defect_id": "V42-D01",
        "audited_target": audited_target,
        "v41_slot12_ood_misclassified_to_minus30000": v41_misclassified,
        "v42_slot12_ood_restored_to_minus29000": v42_fixed,
        "v42_full_5slot_singleton_parity_probes": total_555_parity,
    }


@dataclasses.dataclass
class _TreapNodeV42:
    key_q: Fraction
    item_id: int
    prio: int
    gamma_q: Fraction
    gamma_e_q: Fraction
    left: Optional["_TreapNodeV42"] = None
    right: Optional["_TreapNodeV42"] = None
    sub_count: int = 1
    sub_gamma: Fraction = Fraction(0, 1)
    sub_gamma_e: Fraction = Fraction(0, 1)

    def refresh(self) -> None:
        cnt = 1
        sg = self.gamma_q
        sge = self.gamma_e_q
        if self.left is not None:
            cnt += self.left.sub_count
            sg += self.left.sub_gamma
            sge += self.left.sub_gamma_e
        if self.right is not None:
            cnt += self.right.sub_count
            sg += self.right.sub_gamma
            sge += self.right.sub_gamma_e
        self.sub_count = cnt
        self.sub_gamma = sg
        self.sub_gamma_e = sge


class ExactRatDonationTreapV42:
    """Deterministic O(log |R_{t-1}|) order-statistic Treap for Donation e-LOND (arXiv:2603.24792v1 Eq. 28)."""

    def __init__(self) -> None:
        self.root: Optional[_TreapNodeV42] = None
        self.size: int = 0

    @staticmethod
    def _splitmix64(x: int) -> int:
        z = (x + 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & 0xFFFFFFFFFFFFFFFF
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & 0xFFFFFFFFFFFFFFFF
        return (z ^ (z >> 31)) & 0xFFFFFFFFFFFFFFFF

    @classmethod
    def _split_le(
        cls, node: Optional[_TreapNodeV42], tau_q: Fraction
    ) -> Tuple[Optional[_TreapNodeV42], Optional[_TreapNodeV42]]:
        if node is None:
            return None, None
        if node.key_q <= tau_q:
            rl, rr = cls._split_le(node.right, tau_q)
            node.right = rl
            node.refresh()
            return node, rr
        ll, lr = cls._split_le(node.left, tau_q)
        node.left = lr
        node.refresh()
        return ll, node

    @classmethod
    def _split_pair(
        cls, node: Optional[_TreapNodeV42], key_q: Fraction, item_id: int
    ) -> Tuple[Optional[_TreapNodeV42], Optional[_TreapNodeV42]]:
        if node is None:
            return None, None
        if (node.key_q, node.item_id) <= (key_q, item_id):
            rl, rr = cls._split_pair(node.right, key_q, item_id)
            node.right = rl
            node.refresh()
            return node, rr
        ll, lr = cls._split_pair(node.left, key_q, item_id)
        node.left = lr
        node.refresh()
        return ll, node

    @classmethod
    def _merge(cls, left: Optional[_TreapNodeV42], right: Optional[_TreapNodeV42]) -> Optional[_TreapNodeV42]:
        if left is None:
            return right
        if right is None:
            return left
        if left.prio >= right.prio:
            left.right = cls._merge(left.right, right)
            left.refresh()
            return left
        right.left = cls._merge(left, right.left)
        right.refresh()
        return right

    def insert_discovery(self, item_id: int, gamma_q: Fraction, e_q: Fraction) -> None:
        key_q = gamma_q * (e_q - Fraction(1, 1))
        nd = _TreapNodeV42(
            key_q=key_q,
            item_id=item_id,
            prio=self._splitmix64(item_id + 1),
            gamma_q=gamma_q,
            gamma_e_q=gamma_q * e_q,
            sub_count=1,
            sub_gamma=gamma_q,
            sub_gamma_e=gamma_q * e_q,
        )
        lt, gt = self._split_pair(self.root, key_q, item_id)
        self.root = self._merge(self._merge(lt, nd), gt)
        self.size += 1

    def query_rejected_wealth(self, tau_q: Fraction) -> Fraction:
        """Compute sum_{i in R_{t-1}} min(gamma_i, gamma_i * E_i - tau_q) in O(log |R_{t-1}|)."""
        if self.root is None:
            return Fraction(0, 1)
        le_tree, gt_tree = self._split_le(self.root, tau_q)
        left_term = (
            le_tree.sub_gamma_e - Fraction(le_tree.sub_count, 1) * tau_q
            if le_tree is not None
            else Fraction(0, 1)
        )
        right_term = gt_tree.sub_gamma if gt_tree is not None else Fraction(0, 1)
        self.root = self._merge(le_tree, gt_tree)
        return left_term + right_term


def gamma_telescoping_v42(t_1based: int) -> Fraction:
    """Bounded-denominator nonincreasing schedule gamma_t = floor(10^6 / (t*(t+1))) / 10^6, sum <= 1."""
    if t_1based < 1:
        raise ValueError("t_1based must be >= 1")
    num = (GAMMA_DENOM_V42 // (t_1based * (t_1based + 1))) if t_1based <= 900 else 0
    return Fraction(num, GAMMA_DENOM_V42)


class OnlineDonationELondControllerV42:
    """Streaming PR SupFDR Controller implementing Base e-LOND & O(log t) Donation e-LOND
    under arbitrary dependence (Xu, Fischer & Ramdas, arXiv:2603.24792v1, Section 2.2).
    """

    def __init__(self, delta_fdr: Fraction, *, use_donation: bool = True) -> None:
        if not (Fraction(0, 1) < delta_fdr < Fraction(1, 1)):
            raise ValueError("delta_fdr must lie in (0, 1)")
        self.delta = delta_fdr
        self.use_donation = use_donation
        self.step_t = 0
        self.discoveries: List[int] = []
        self.unrejected_wealth = Fraction(0, 1)
        self.treap = ExactRatDonationTreapV42()
        self.linear_rejected: List[Tuple[Fraction, Fraction]] = []
        self.treap_parity_checks = 0

    def step(self, e_val: Fraction, gamma_override: Optional[Fraction] = None) -> Dict[str, Any]:
        if e_val < 0:
            raise ValueError("e_val must be nonnegative")
        self.step_t += 1
        t = self.step_t
        g_t = gamma_telescoping_v42(t) if gamma_override is None else gamma_override
        r_prev = len(self.discoveries)

        if not self.use_donation:
            alpha_t = self.delta * g_t * Fraction(max(1, r_prev), 1)
            rejected = (alpha_t > 0) and (e_val * alpha_t >= Fraction(1, 1))
            w_bar = Fraction(0, 1)
        else:
            r_plus_1 = Fraction(r_prev + 1, 1)
            tau_q = Fraction(1, 1) / (self.delta * r_plus_1)
            w_rej_treap = self.treap.query_rejected_wealth(tau_q)
            w_rej_lin = sum(min(gi, gi * ei - tau_q) for gi, ei in self.linear_rejected)
            assert w_rej_treap == w_rej_lin
            self.treap_parity_checks += 1
            w_bar = w_rej_treap + self.unrejected_wealth
            cap_term = min(Fraction(1, 1), self.delta * r_plus_1 * w_bar)
            denom = Fraction(1, 1) - cap_term
            num = self.delta * g_t * r_plus_1
            if denom <= 0:
                alpha_t = Fraction(10**9, 1)
                rejected = True
            else:
                alpha_t = num / denom
                rejected = (alpha_t > 0) and (e_val * alpha_t >= Fraction(1, 1))

        if rejected:
            self.discoveries.append(t)
            if self.use_donation:
                self.treap.insert_discovery(t, g_t, e_val)
                self.linear_rejected.append((g_t, e_val))
        else:
            if self.use_donation:
                self.unrejected_wealth += g_t * min(e_val, Fraction(1, 1))

        return {
            "t": t,
            "alpha_t": alpha_t,
            "rejected": rejected,
            "num_discoveries": len(self.discoveries),
            "wealth_bar": w_bar,
        }


class ClosedELondDpOracleV42:
    """Exact O(t^2) dynamic programming oracle for Closed e-LOND (arXiv:2603.24792v1, Eq. 15-18)
    accelerated with exact common-denominator integer scaling.
    """

    def __init__(self, delta_fdr: Fraction) -> None:
        self.delta = delta_fdr
        self.e_hist: List[Fraction] = []
        self.rej_set: Set[int] = set()

    def step(self, e_val: Fraction) -> Dict[str, Any]:
        t = len(self.e_hist) + 1
        r_prev = len(self.rej_set)
        rp1_int = r_prev + 1
        r_plus_1 = Fraction(rp1_int, 1)

        use_exact_int = all(((self.delta * x * 200).denominator == 1) for x in self.e_hist)
        min_alpha: Optional[Fraction] = None

        if use_exact_int:
            dp_i: List[Optional[int]] = [0] + [None] * (t - 1)
            g_nums = [0] + [(GAMMA_DENOM_V42 // (k * (k + 1))) if k <= 900 else 0 for k in range(1, t + 1)]
            for i_idx in range(1, t):
                ei = self.e_hist[i_idx - 1]
                inr_q = Q_CLOSED_DP_V42 if (i_idx in self.rej_set) else 0
                de_200 = int(self.delta * ei * 200) * rp1_int
                for k in range(i_idx, 0, -1):
                    prev_v = dp_i[k - 1]
                    if prev_v is not None:
                        cand_v = prev_v + inr_q - g_nums[k] * de_200
                        cur_v = dp_i[k]
                        if cur_v is None or cand_v > cur_v:
                            dp_i[k] = cand_v
            for k in range(0, t):
                vk = dp_i[k]
                if vk is not None and (Q_CLOSED_DP_V42 + vk) > 0:
                    cand_alpha = self.delta * Fraction(rp1_int * g_nums[k + 1] * 200, Q_CLOSED_DP_V42 + vk)
                    if min_alpha is None or cand_alpha < min_alpha:
                        min_alpha = cand_alpha
        else:
            dp_q: List[Optional[Fraction]] = [Fraction(0, 1)] + [None] * (t - 1)
            for i_idx in range(1, t):
                ei = self.e_hist[i_idx - 1]
                in_r = Fraction(1, 1) if (i_idx in self.rej_set) else Fraction(0, 1)
                for k in range(i_idx, 0, -1):
                    prev_km1 = dp_q[k - 1]
                    if prev_km1 is not None:
                        g_k = gamma_telescoping_v42(k)
                        cand = prev_km1 + in_r - self.delta * g_k * ei * r_plus_1
                        if dp_q[k] is None or cand > dp_q[k]:
                            dp_q[k] = cand
            for k in range(0, t):
                vk_q = dp_q[k]
                if vk_q is not None and (Fraction(1, 1) + vk_q) > 0:
                    cand_alpha = (self.delta * gamma_telescoping_v42(k + 1) * r_plus_1) / (Fraction(1, 1) + vk_q)
                    if min_alpha is None or cand_alpha < min_alpha:
                        min_alpha = cand_alpha

        assert min_alpha is not None
        rejected = (min_alpha > 0) and (e_val * min_alpha >= Fraction(1, 1))
        self.e_hist.append(e_val)
        if rejected:
            self.rej_set.add(t)
        return {"t": t, "alpha_t": min_alpha, "rejected": rejected, "num_discoveries": len(self.rej_set)}


class AdaptiveCandidateESaffronControllerV42:
    """Predictable candidate-masked e-SAFFRON + Donation e-LOND controller preserving gamma index
    budget across predictable clean-metadata commits while maintaining SupFDR <= delta.
    """

    def __init__(self, delta_fdr: Fraction) -> None:
        self.inner = OnlineDonationELondControllerV42(delta_fdr, use_donation=True)
        self.active_idx = 0
        self.total_commits = 0
        self.discoveries: List[int] = []

    def step(self, e_val: Fraction, predictable_candidate: bool = True) -> Dict[str, Any]:
        self.total_commits += 1
        if not predictable_candidate:
            return {
                "commit_idx": self.total_commits,
                "active_gamma_idx": self.active_idx,
                "rejected": False,
                "num_discoveries": len(self.discoveries),
            }
        self.active_idx += 1
        g_active = gamma_telescoping_v42(self.active_idx)
        res = self.inner.step(e_val, gamma_override=g_active)
        if res["rejected"]:
            self.discoveries.append(self.total_commits)
        return {
            "commit_idx": self.total_commits,
            "active_gamma_idx": self.active_idx,
            "alpha_t": res["alpha_t"],
            "rejected": res["rejected"],
            "num_discoveries": len(self.discoveries),
        }


def _offline_ebh_reject_indices(e_values: Sequence[Fraction], alpha_fdr: Fraction) -> Tuple[int, ...]:
    k_tot = len(e_values)
    if k_tot == 0:
        return ()
    indexed = sorted(enumerate(e_values), key=lambda ie: (-ie[1], ie[0]))
    k_star = 0
    req_rhs = Fraction(k_tot, 1) / alpha_fdr
    for rank_1, (_orig_idx, ev) in enumerate(indexed, start=1):
        if Fraction(rank_1, 1) * ev >= req_rhs:
            k_star = rank_1
    if k_star == 0:
        return ()
    return tuple(sorted(indexed[i][0] for i in range(k_star)))


def run_streaming_elond_saffron_benchmark_v42(n_streams: int = 80, horizon_t: int = 60, seed: int = 20261127) -> Dict[str, Any]:
    """Verifies V42-D02 closure: exact offline e-BH peeking SupFDR inflation vs Base e-LOND,
    O(log t) Donation e-LOND, Closed e-LOND DP Oracle, and Candidate-Masked e-SAFFRON.
    """
    delta_q = Fraction(1, 20)

    t_exact = 20
    peeking_supfdr_q = Fraction(0, 1)
    elond_supfdr_q = Fraction(0, 1)
    delond_supfdr_q = Fraction(0, 1)
    for m_step in range(1, t_exact + 1):
        prob_m = delta_q / Fraction(m_step, 1)
        stream_e = [Fraction(0, 1)] * t_exact
        stream_e[m_step - 1] = Fraction(m_step, 1) / delta_q
        peek_sup = Fraction(0, 1)
        base_ctrl = OnlineDonationELondControllerV42(delta_q, use_donation=False)
        don_ctrl = OnlineDonationELondControllerV42(delta_q, use_donation=True)
        base_sup = Fraction(0, 1)
        don_sup = Fraction(0, 1)
        for step_i in range(1, t_exact + 1):
            if _offline_ebh_reject_indices(stream_e[:step_i], delta_q):
                peek_sup = Fraction(1, 1)
            if base_ctrl.step(stream_e[step_i - 1])["num_discoveries"] > 0:
                base_sup = Fraction(1, 1)
            if don_ctrl.step(stream_e[step_i - 1])["num_discoveries"] > 0:
                don_sup = Fraction(1, 1)
        peeking_supfdr_q += prob_m * peek_sup
        elond_supfdr_q += prob_m * base_sup
        delond_supfdr_q += prob_m * don_sup

    peeking_3step_q = delta_q * (Fraction(1, 1) + Fraction(1, 2) + Fraction(1, 3))
    assert peeking_3step_q == Fraction(11, 120)
    assert peeking_supfdr_q > Fraction(3, 1) * delta_q
    assert elond_supfdr_q <= delta_q and delond_supfdr_q <= delta_q

    rng = random.Random(seed)
    supfdr_base_sum = supfdr_don_sum = supfdr_closed_sum = supfdr_saffron_sum = 0.0
    rec_base_sum = rec_don_sum = rec_closed_sum = rec_saffron_sum = 0.0
    dominance_violations = 0
    treap_checks_total = 0

    for _ in range(n_streams):
        base_c = OnlineDonationELondControllerV42(delta_q, use_donation=False)
        don_c = OnlineDonationELondControllerV42(delta_q, use_donation=True)
        closed_c = ClosedELondDpOracleV42(delta_q)
        saff_c = AdaptiveCandidateESaffronControllerV42(delta_q)

        labels: List[int] = []
        sup_b = sup_d = sup_cl = sup_sf = 0.0
        latent_shock = rng.random()

        for t_idx in range(1, horizon_t + 1):
            is_clean_doc_commit = (t_idx % 3 != 1) and (rng.random() < 0.55)
            is_bug = (not is_clean_doc_commit) and (rng.random() < 0.42)
            labels.append(1 if is_bug else 0)
            latent_shock = 0.55 * latent_shock + 0.45 * rng.random()

            if is_clean_doc_commit:
                e_q = Fraction(1, 5)
                cand_flag = False
            elif not is_bug:
                e_q = Fraction(25, 2) if latent_shock > 0.96 else Fraction(1, 2)
                cand_flag = True
            else:
                boost = 700 + int(2400 * (rng.random() ** 0.5)) + 250 * (t_idx // 6)
                e_q = Fraction(boost, 1)
                cand_flag = True

            base_c.step(e_q)
            don_c.step(e_q)
            closed_c.step(e_q)
            saff_c.step(e_q, predictable_candidate=cand_flag)

            set_b = set(base_c.discoveries)
            set_d = set(don_c.discoveries)
            set_cl = set(closed_c.rej_set)
            if not (set_b.issubset(set_d) and set_d.issubset(set_cl)):
                dominance_violations += 1

            for r_set_iter, acc_name in (
                (base_c.discoveries, "b"),
                (don_c.discoveries, "d"),
                (sorted(closed_c.rej_set), "cl"),
                (saff_c.discoveries, "sf"),
            ):
                if r_set_iter:
                    fd = sum(1 for idx1 in r_set_iter if labels[idx1 - 1] == 0)
                    fdp = fd / float(len(r_set_iter))
                    if acc_name == "b":
                        sup_b = max(sup_b, fdp)
                    elif acc_name == "d":
                        sup_d = max(sup_d, fdp)
                    elif acc_name == "cl":
                        sup_cl = max(sup_cl, fdp)
                    else:
                        sup_sf = max(sup_sf, fdp)

        n_pos = max(1, sum(labels))
        supfdr_base_sum += sup_b
        supfdr_don_sum += sup_d
        supfdr_closed_sum += sup_cl
        supfdr_saffron_sum += sup_sf
        rec_base_sum += sum(1 for i1 in base_c.discoveries if labels[i1 - 1] == 1) / float(n_pos)
        rec_don_sum += sum(1 for i1 in don_c.discoveries if labels[i1 - 1] == 1) / float(n_pos)
        rec_closed_sum += sum(1 for i1 in closed_c.rej_set if labels[i1 - 1] == 1) / float(n_pos)
        rec_saffron_sum += sum(1 for i1 in saff_c.discoveries if labels[i1 - 1] == 1) / float(n_pos)
        treap_checks_total += don_c.treap_parity_checks

    sup_b_bps = int(round((supfdr_base_sum / n_streams) * 10000.0))
    sup_d_bps = int(round((supfdr_don_sum / n_streams) * 10000.0))
    sup_cl_bps = int(round((supfdr_closed_sum / n_streams) * 10000.0))
    sup_sf_bps = int(round((supfdr_saffron_sum / n_streams) * 10000.0))
    rec_b_bps = int(round((rec_base_sum / n_streams) * 10000.0))
    rec_d_bps = int(round((rec_don_sum / n_streams) * 10000.0))
    rec_cl_bps = int(round((rec_closed_sum / n_streams) * 10000.0))
    rec_sf_bps = int(round((rec_saffron_sum / n_streams) * 10000.0))

    assert dominance_violations == 0
    assert sup_b_bps <= 500 and sup_d_bps <= 500 and sup_cl_bps <= 500 and sup_sf_bps <= 500
    assert rec_b_bps < rec_d_bps <= rec_cl_bps and rec_d_bps < rec_sf_bps

    return {
        "n_streams": n_streams,
        "horizon_t": horizon_t,
        "delta_supfdr_budget_bps": 500,
        "v42_d02_offline_peeking_ebh_3step_supfdr_bps": int(round(float(peeking_3step_q) * 10000.0)),
        "v42_d02_offline_peeking_ebh_20step_supfdr_bps": int(round(float(peeking_supfdr_q) * 10000.0)),
        "v42_d02_online_donation_elond_20step_exact_supfdr_bps": int(round(float(delond_supfdr_q) * 10000.0)),
        "realized_supfdr_bps": {
            "base_elond": sup_b_bps,
            "donation_elond_ologt": sup_d_bps,
            "closed_elond_dp": sup_cl_bps,
            "candidate_esaffron": sup_sf_bps,
        },
        "realized_power_recall_bps": {
            "base_elond": rec_b_bps,
            "donation_elond_ologt": rec_d_bps,
            "closed_elond_dp": rec_cl_bps,
            "candidate_esaffron": rec_sf_bps,
        },
        "setwise_dominance_violations": dominance_violations,
        "treap_exact_rational_parity_checks": treap_checks_total,
    }
