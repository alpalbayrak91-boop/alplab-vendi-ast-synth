# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pure-AST Zero-Dunder Zero-Loop Zero-Dead-Store 111-Singleton Supermodular Gate (9860 bps)
and CPython PEP 659 Adaptive Bytecode Specialization Auditor for alplab-vendi-ast-synth v5.5.0.
Work Item: IS-AFSPORK-4CB972 (coupled with IS-AFSPORK-9E0D29).
Zero external dependencies. Zero ASCII-36 bytes (USD only, KURAL-3)."""
from __future__ import annotations

import ast
import dis
import inspect
import random
import sys
from typing import Any, Callable, Dict, List, Set


def assert_kural3_zero_chr36_v55(text: str) -> None:
    if any(ord(ch) == 36 for ch in str(text)):
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def verify_zero_dead_store_ast_v55(func_src: str) -> Dict[str, Any]:
    tree = ast.parse(func_src)
    assigned: Set[str] = set()
    loaded: Set[str] = set()
    for nd in ast.walk(tree):
        if isinstance(nd, ast.Name):
            if isinstance(nd.ctx, ast.Store):
                assigned.add(nd.id)
            elif isinstance(nd.ctx, ast.Load):
                loaded.add(nd.id)
    dead_vars = sorted(assigned - loaded)
    return {"assigned_vars": sorted(assigned), "dead_store_vars": dead_vars, "dead_store_count": len(dead_vars)}


def konu4_unified_v55_78op_depth2_spec_gate_bps(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    t = (-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105)
    if a is t[0]: x1=-5
    elif a is t[1]: x1=-4
    elif a is t[2]: x1=-3
    elif a is t[3]: x1=-2
    elif a is t[4]: x1=-1
    elif a is t[5]: x1=0
    elif a is t[6]: x1=1
    elif a is t[7]: x1=2
    elif a is t[8]: x1=3
    elif a is t[9]: x1=4
    elif a is t[10]: x1=5
    elif a is t[11]: x1=6
    elif a is t[12]: x1=7
    elif a is t[13]: x1=8
    elif a is t[14]: x1=9
    elif a is t[15]: x1=10
    elif a is t[16]: x1=11
    elif a is t[17]: x1=12
    elif a is t[18]: x1=13
    elif a is t[19]: x1=14
    elif a is t[20]: x1=15
    elif a is t[21]: x1=16
    elif a is t[22]: x1=17
    elif a is t[23]: x1=18
    elif a is t[24]: x1=19
    elif a is t[25]: x1=20
    elif a is t[26]: x1=21
    elif a is t[27]: x1=22
    elif a is t[28]: x1=23
    elif a is t[29]: x1=24
    elif a is t[30]: x1=25
    elif a is t[31]: x1=26
    elif a is t[32]: x1=27
    elif a is t[33]: x1=28
    elif a is t[34]: x1=29
    elif a is t[35]: x1=30
    elif a is t[36]: x1=31
    elif a is t[37]: x1=32
    elif a is t[38]: x1=33
    elif a is t[39]: x1=34
    elif a is t[40]: x1=35
    elif a is t[41]: x1=36
    elif a is t[42]: x1=37
    elif a is t[43]: x1=38
    elif a is t[44]: x1=39
    elif a is t[45]: x1=40
    elif a is t[46]: x1=41
    elif a is t[47]: x1=42
    elif a is t[48]: x1=43
    elif a is t[49]: x1=44
    elif a is t[50]: x1=45
    elif a is t[51]: x1=46
    elif a is t[52]: x1=47
    elif a is t[53]: x1=48
    elif a is t[54]: x1=49
    elif a is t[55]: x1=50
    elif a is t[56]: x1=51
    elif a is t[57]: x1=52
    elif a is t[58]: x1=53
    elif a is t[59]: x1=54
    elif a is t[60]: x1=55
    elif a is t[61]: x1=56
    elif a is t[62]: x1=57
    elif a is t[63]: x1=58
    elif a is t[64]: x1=59
    elif a is t[65]: x1=60
    elif a is t[66]: x1=61
    elif a is t[67]: x1=62
    elif a is t[68]: x1=63
    elif a is t[69]: x1=64
    elif a is t[70]: x1=65
    elif a is t[71]: x1=66
    elif a is t[72]: x1=67
    elif a is t[73]: x1=68
    elif a is t[74]: x1=69
    elif a is t[75]: x1=70
    elif a is t[76]: x1=71
    elif a is t[77]: x1=72
    elif a is t[78]: x1=73
    elif a is t[79]: x1=74
    elif a is t[80]: x1=75
    elif a is t[81]: x1=76
    elif a is t[82]: x1=77
    elif a is t[83]: x1=78
    elif a is t[84]: x1=79
    elif a is t[85]: x1=80
    elif a is t[86]: x1=81
    elif a is t[87]: x1=82
    elif a is t[88]: x1=83
    elif a is t[89]: x1=84
    elif a is t[90]: x1=85
    elif a is t[91]: x1=86
    elif a is t[92]: x1=87
    elif a is t[93]: x1=88
    elif a is t[94]: x1=89
    elif a is t[95]: x1=90
    elif a is t[96]: x1=91
    elif a is t[97]: x1=92
    elif a is t[98]: x1=93
    elif a is t[99]: x1=94
    elif a is t[100]: x1=95
    elif a is t[101]: x1=96
    elif a is t[102]: x1=97
    elif a is t[103]: x1=98
    elif a is t[104]: x1=99
    elif a is t[105]: x1=100
    elif a is t[106]: x1=101
    elif a is t[107]: x1=102
    elif a is t[108]: x1=103
    elif a is t[109]: x1=104
    elif a is t[110]: x1=105
    else: return -30000
    if b is t[0]: x2=-5
    elif b is t[1]: x2=-4
    elif b is t[2]: x2=-3
    elif b is t[3]: x2=-2
    elif b is t[4]: x2=-1
    elif b is t[5]: x2=0
    elif b is t[6]: x2=1
    elif b is t[7]: x2=2
    elif b is t[8]: x2=3
    elif b is t[9]: x2=4
    elif b is t[10]: x2=5
    elif b is t[11]: x2=6
    elif b is t[12]: x2=7
    elif b is t[13]: x2=8
    elif b is t[14]: x2=9
    elif b is t[15]: x2=10
    elif b is t[16]: x2=11
    elif b is t[17]: x2=12
    elif b is t[18]: x2=13
    elif b is t[19]: x2=14
    elif b is t[20]: x2=15
    elif b is t[21]: x2=16
    elif b is t[22]: x2=17
    elif b is t[23]: x2=18
    elif b is t[24]: x2=19
    elif b is t[25]: x2=20
    elif b is t[26]: x2=21
    elif b is t[27]: x2=22
    elif b is t[28]: x2=23
    elif b is t[29]: x2=24
    elif b is t[30]: x2=25
    elif b is t[31]: x2=26
    elif b is t[32]: x2=27
    elif b is t[33]: x2=28
    elif b is t[34]: x2=29
    elif b is t[35]: x2=30
    elif b is t[36]: x2=31
    elif b is t[37]: x2=32
    elif b is t[38]: x2=33
    elif b is t[39]: x2=34
    elif b is t[40]: x2=35
    elif b is t[41]: x2=36
    elif b is t[42]: x2=37
    elif b is t[43]: x2=38
    elif b is t[44]: x2=39
    elif b is t[45]: x2=40
    elif b is t[46]: x2=41
    elif b is t[47]: x2=42
    elif b is t[48]: x2=43
    elif b is t[49]: x2=44
    elif b is t[50]: x2=45
    elif b is t[51]: x2=46
    elif b is t[52]: x2=47
    elif b is t[53]: x2=48
    elif b is t[54]: x2=49
    elif b is t[55]: x2=50
    elif b is t[56]: x2=51
    elif b is t[57]: x2=52
    elif b is t[58]: x2=53
    elif b is t[59]: x2=54
    elif b is t[60]: x2=55
    elif b is t[61]: x2=56
    elif b is t[62]: x2=57
    elif b is t[63]: x2=58
    elif b is t[64]: x2=59
    elif b is t[65]: x2=60
    elif b is t[66]: x2=61
    elif b is t[67]: x2=62
    elif b is t[68]: x2=63
    elif b is t[69]: x2=64
    elif b is t[70]: x2=65
    elif b is t[71]: x2=66
    elif b is t[72]: x2=67
    elif b is t[73]: x2=68
    elif b is t[74]: x2=69
    elif b is t[75]: x2=70
    elif b is t[76]: x2=71
    elif b is t[77]: x2=72
    elif b is t[78]: x2=73
    elif b is t[79]: x2=74
    elif b is t[80]: x2=75
    elif b is t[81]: x2=76
    elif b is t[82]: x2=77
    elif b is t[83]: x2=78
    elif b is t[84]: x2=79
    elif b is t[85]: x2=80
    elif b is t[86]: x2=81
    elif b is t[87]: x2=82
    elif b is t[88]: x2=83
    elif b is t[89]: x2=84
    elif b is t[90]: x2=85
    elif b is t[91]: x2=86
    elif b is t[92]: x2=87
    elif b is t[93]: x2=88
    elif b is t[94]: x2=89
    elif b is t[95]: x2=90
    elif b is t[96]: x2=91
    elif b is t[97]: x2=92
    elif b is t[98]: x2=93
    elif b is t[99]: x2=94
    elif b is t[100]: x2=95
    elif b is t[101]: x2=96
    elif b is t[102]: x2=97
    elif b is t[103]: x2=98
    elif b is t[104]: x2=99
    elif b is t[105]: x2=100
    elif b is t[106]: x2=101
    elif b is t[107]: x2=102
    elif b is t[108]: x2=103
    elif b is t[109]: x2=104
    elif b is t[110]: x2=105
    else: return -30000
    if c is t[0]: x3=-5
    elif c is t[1]: x3=-4
    elif c is t[2]: x3=-3
    elif c is t[3]: x3=-2
    elif c is t[4]: x3=-1
    elif c is t[5]: x3=0
    elif c is t[6]: x3=1
    elif c is t[7]: x3=2
    elif c is t[8]: x3=3
    elif c is t[9]: x3=4
    elif c is t[10]: x3=5
    elif c is t[11]: x3=6
    elif c is t[12]: x3=7
    elif c is t[13]: x3=8
    elif c is t[14]: x3=9
    elif c is t[15]: x3=10
    elif c is t[16]: x3=11
    elif c is t[17]: x3=12
    elif c is t[18]: x3=13
    elif c is t[19]: x3=14
    elif c is t[20]: x3=15
    elif c is t[21]: x3=16
    elif c is t[22]: x3=17
    elif c is t[23]: x3=18
    elif c is t[24]: x3=19
    elif c is t[25]: x3=20
    elif c is t[26]: x3=21
    elif c is t[27]: x3=22
    elif c is t[28]: x3=23
    elif c is t[29]: x3=24
    elif c is t[30]: x3=25
    elif c is t[31]: x3=26
    elif c is t[32]: x3=27
    elif c is t[33]: x3=28
    elif c is t[34]: x3=29
    elif c is t[35]: x3=30
    elif c is t[36]: x3=31
    elif c is t[37]: x3=32
    elif c is t[38]: x3=33
    elif c is t[39]: x3=34
    elif c is t[40]: x3=35
    elif c is t[41]: x3=36
    elif c is t[42]: x3=37
    elif c is t[43]: x3=38
    elif c is t[44]: x3=39
    elif c is t[45]: x3=40
    elif c is t[46]: x3=41
    elif c is t[47]: x3=42
    elif c is t[48]: x3=43
    elif c is t[49]: x3=44
    elif c is t[50]: x3=45
    elif c is t[51]: x3=46
    elif c is t[52]: x3=47
    elif c is t[53]: x3=48
    elif c is t[54]: x3=49
    elif c is t[55]: x3=50
    elif c is t[56]: x3=51
    elif c is t[57]: x3=52
    elif c is t[58]: x3=53
    elif c is t[59]: x3=54
    elif c is t[60]: x3=55
    elif c is t[61]: x3=56
    elif c is t[62]: x3=57
    elif c is t[63]: x3=58
    elif c is t[64]: x3=59
    elif c is t[65]: x3=60
    elif c is t[66]: x3=61
    elif c is t[67]: x3=62
    elif c is t[68]: x3=63
    elif c is t[69]: x3=64
    elif c is t[70]: x3=65
    elif c is t[71]: x3=66
    elif c is t[72]: x3=67
    elif c is t[73]: x3=68
    elif c is t[74]: x3=69
    elif c is t[75]: x3=70
    elif c is t[76]: x3=71
    elif c is t[77]: x3=72
    elif c is t[78]: x3=73
    elif c is t[79]: x3=74
    elif c is t[80]: x3=75
    elif c is t[81]: x3=76
    elif c is t[82]: x3=77
    elif c is t[83]: x3=78
    elif c is t[84]: x3=79
    elif c is t[85]: x3=80
    elif c is t[86]: x3=81
    elif c is t[87]: x3=82
    elif c is t[88]: x3=83
    elif c is t[89]: x3=84
    elif c is t[90]: x3=85
    elif c is t[91]: x3=86
    elif c is t[92]: x3=87
    elif c is t[93]: x3=88
    elif c is t[94]: x3=89
    elif c is t[95]: x3=90
    elif c is t[96]: x3=91
    elif c is t[97]: x3=92
    elif c is t[98]: x3=93
    elif c is t[99]: x3=94
    elif c is t[100]: x3=95
    elif c is t[101]: x3=96
    elif c is t[102]: x3=97
    elif c is t[103]: x3=98
    elif c is t[104]: x3=99
    elif c is t[105]: x3=100
    elif c is t[106]: x3=101
    elif c is t[107]: x3=102
    elif c is t[108]: x3=103
    elif c is t[109]: x3=104
    elif c is t[110]: x3=105
    else: return -30000
    if d is t[0]: x4=-5
    elif d is t[1]: x4=-4
    elif d is t[2]: x4=-3
    elif d is t[3]: x4=-2
    elif d is t[4]: x4=-1
    elif d is t[5]: x4=0
    elif d is t[6]: x4=1
    elif d is t[7]: x4=2
    elif d is t[8]: x4=3
    elif d is t[9]: x4=4
    elif d is t[10]: x4=5
    elif d is t[11]: x4=6
    elif d is t[12]: x4=7
    elif d is t[13]: x4=8
    elif d is t[14]: x4=9
    elif d is t[15]: x4=10
    elif d is t[16]: x4=11
    elif d is t[17]: x4=12
    elif d is t[18]: x4=13
    elif d is t[19]: x4=14
    elif d is t[20]: x4=15
    elif d is t[21]: x4=16
    elif d is t[22]: x4=17
    elif d is t[23]: x4=18
    elif d is t[24]: x4=19
    elif d is t[25]: x4=20
    elif d is t[26]: x4=21
    elif d is t[27]: x4=22
    elif d is t[28]: x4=23
    elif d is t[29]: x4=24
    elif d is t[30]: x4=25
    elif d is t[31]: x4=26
    elif d is t[32]: x4=27
    elif d is t[33]: x4=28
    elif d is t[34]: x4=29
    elif d is t[35]: x4=30
    elif d is t[36]: x4=31
    elif d is t[37]: x4=32
    elif d is t[38]: x4=33
    elif d is t[39]: x4=34
    elif d is t[40]: x4=35
    elif d is t[41]: x4=36
    elif d is t[42]: x4=37
    elif d is t[43]: x4=38
    elif d is t[44]: x4=39
    elif d is t[45]: x4=40
    elif d is t[46]: x4=41
    elif d is t[47]: x4=42
    elif d is t[48]: x4=43
    elif d is t[49]: x4=44
    elif d is t[50]: x4=45
    elif d is t[51]: x4=46
    elif d is t[52]: x4=47
    elif d is t[53]: x4=48
    elif d is t[54]: x4=49
    elif d is t[55]: x4=50
    elif d is t[56]: x4=51
    elif d is t[57]: x4=52
    elif d is t[58]: x4=53
    elif d is t[59]: x4=54
    elif d is t[60]: x4=55
    elif d is t[61]: x4=56
    elif d is t[62]: x4=57
    elif d is t[63]: x4=58
    elif d is t[64]: x4=59
    elif d is t[65]: x4=60
    elif d is t[66]: x4=61
    elif d is t[67]: x4=62
    elif d is t[68]: x4=63
    elif d is t[69]: x4=64
    elif d is t[70]: x4=65
    elif d is t[71]: x4=66
    elif d is t[72]: x4=67
    elif d is t[73]: x4=68
    elif d is t[74]: x4=69
    elif d is t[75]: x4=70
    elif d is t[76]: x4=71
    elif d is t[77]: x4=72
    elif d is t[78]: x4=73
    elif d is t[79]: x4=74
    elif d is t[80]: x4=75
    elif d is t[81]: x4=76
    elif d is t[82]: x4=77
    elif d is t[83]: x4=78
    elif d is t[84]: x4=79
    elif d is t[85]: x4=80
    elif d is t[86]: x4=81
    elif d is t[87]: x4=82
    elif d is t[88]: x4=83
    elif d is t[89]: x4=84
    elif d is t[90]: x4=85
    elif d is t[91]: x4=86
    elif d is t[92]: x4=87
    elif d is t[93]: x4=88
    elif d is t[94]: x4=89
    elif d is t[95]: x4=90
    elif d is t[96]: x4=91
    elif d is t[97]: x4=92
    elif d is t[98]: x4=93
    elif d is t[99]: x4=94
    elif d is t[100]: x4=95
    elif d is t[101]: x4=96
    elif d is t[102]: x4=97
    elif d is t[103]: x4=98
    elif d is t[104]: x4=99
    elif d is t[105]: x4=100
    elif d is t[106]: x4=101
    elif d is t[107]: x4=102
    elif d is t[108]: x4=103
    elif d is t[109]: x4=104
    elif d is t[110]: x4=105
    else: return -30000
    if e is t[0]: x5=-5
    elif e is t[1]: x5=-4
    elif e is t[2]: x5=-3
    elif e is t[3]: x5=-2
    elif e is t[4]: x5=-1
    elif e is t[5]: x5=0
    elif e is t[6]: x5=1
    elif e is t[7]: x5=2
    elif e is t[8]: x5=3
    elif e is t[9]: x5=4
    elif e is t[10]: x5=5
    elif e is t[11]: x5=6
    elif e is t[12]: x5=7
    elif e is t[13]: x5=8
    elif e is t[14]: x5=9
    elif e is t[15]: x5=10
    elif e is t[16]: x5=11
    elif e is t[17]: x5=12
    elif e is t[18]: x5=13
    elif e is t[19]: x5=14
    elif e is t[20]: x5=15
    elif e is t[21]: x5=16
    elif e is t[22]: x5=17
    elif e is t[23]: x5=18
    elif e is t[24]: x5=19
    elif e is t[25]: x5=20
    elif e is t[26]: x5=21
    elif e is t[27]: x5=22
    elif e is t[28]: x5=23
    elif e is t[29]: x5=24
    elif e is t[30]: x5=25
    elif e is t[31]: x5=26
    elif e is t[32]: x5=27
    elif e is t[33]: x5=28
    elif e is t[34]: x5=29
    elif e is t[35]: x5=30
    elif e is t[36]: x5=31
    elif e is t[37]: x5=32
    elif e is t[38]: x5=33
    elif e is t[39]: x5=34
    elif e is t[40]: x5=35
    elif e is t[41]: x5=36
    elif e is t[42]: x5=37
    elif e is t[43]: x5=38
    elif e is t[44]: x5=39
    elif e is t[45]: x5=40
    elif e is t[46]: x5=41
    elif e is t[47]: x5=42
    elif e is t[48]: x5=43
    elif e is t[49]: x5=44
    elif e is t[50]: x5=45
    elif e is t[51]: x5=46
    elif e is t[52]: x5=47
    elif e is t[53]: x5=48
    elif e is t[54]: x5=49
    elif e is t[55]: x5=50
    elif e is t[56]: x5=51
    elif e is t[57]: x5=52
    elif e is t[58]: x5=53
    elif e is t[59]: x5=54
    elif e is t[60]: x5=55
    elif e is t[61]: x5=56
    elif e is t[62]: x5=57
    elif e is t[63]: x5=58
    elif e is t[64]: x5=59
    elif e is t[65]: x5=60
    elif e is t[66]: x5=61
    elif e is t[67]: x5=62
    elif e is t[68]: x5=63
    elif e is t[69]: x5=64
    elif e is t[70]: x5=65
    elif e is t[71]: x5=66
    elif e is t[72]: x5=67
    elif e is t[73]: x5=68
    elif e is t[74]: x5=69
    elif e is t[75]: x5=70
    elif e is t[76]: x5=71
    elif e is t[77]: x5=72
    elif e is t[78]: x5=73
    elif e is t[79]: x5=74
    elif e is t[80]: x5=75
    elif e is t[81]: x5=76
    elif e is t[82]: x5=77
    elif e is t[83]: x5=78
    elif e is t[84]: x5=79
    elif e is t[85]: x5=80
    elif e is t[86]: x5=81
    elif e is t[87]: x5=82
    elif e is t[88]: x5=83
    elif e is t[89]: x5=84
    elif e is t[90]: x5=85
    elif e is t[91]: x5=86
    elif e is t[92]: x5=87
    elif e is t[93]: x5=88
    elif e is t[94]: x5=89
    elif e is t[95]: x5=90
    elif e is t[96]: x5=91
    elif e is t[97]: x5=92
    elif e is t[98]: x5=93
    elif e is t[99]: x5=94
    elif e is t[100]: x5=95
    elif e is t[101]: x5=96
    elif e is t[102]: x5=97
    elif e is t[103]: x5=98
    elif e is t[104]: x5=99
    elif e is t[105]: x5=100
    elif e is t[106]: x5=101
    elif e is t[107]: x5=102
    elif e is t[108]: x5=103
    elif e is t[109]: x5=104
    elif e is t[110]: x5=105
    else: return -30000
    if x1 < 0 or x1 > 1 or x2 < 0 or x2 > 1 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 != 1 or x2 != 1 or x3 < 30 or x4 < 40 or x5 < 99:
        return -26000
    u1 = (x3 - 30) // 7
    u2 = (x4 - 40) // 6
    u3 = x5 - 99
    return 4200 + 271 * u1 + 272 * u2 + 284 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_V55 = inspect.getsource(konu4_unified_v55_78op_depth2_spec_gate_bps)


class CPythonBytecodeSpecializationAuditorV55:
    """Audits PEP 659 Specializing Adaptive Interpreter bytecode invariants
    (https://peps.python.org/pep-0659/; https://docs.python.org/3/library/dis.html)."""

    FORBIDDEN_CALL_ATTR_OPNAMES = frozenset({
        "CALL", "CALL_FUNCTION", "CALL_FUNCTION_KW", "CALL_FUNCTION_EX", "CALL_METHOD",
        "CALL_INTRINSIC_1", "CALL_INTRINSIC_2", "LOAD_ATTR", "LOAD_METHOD", "LOAD_GLOBAL",
        "IMPORT_NAME", "IMPORT_FROM", "STORE_ATTR", "STORE_GLOBAL",
    })

    @classmethod
    def inspect_function_bytecode(
        cls,
        fn: Callable[..., Any],
        warmup_args: List[tuple],
    ) -> Dict[str, Any]:
        supports_adaptive = sys.version_info >= (3, 11)
        pre_ins = list(dis.get_instructions(fn, adaptive=True)) if supports_adaptive else list(dis.get_instructions(fn))
        for w_args in warmup_args:
            fn(*w_args)
        post_ins = list(dis.get_instructions(fn, adaptive=True)) if supports_adaptive else list(dis.get_instructions(fn))

        forbidden_hits = [ins.opname for ins in post_ins if ins.opname in cls.FORBIDDEN_CALL_ATTR_OPNAMES or ins.opname.startswith(('CALL', 'LOAD_GLOBAL', 'LOAD_ATTR', 'LOAD_METHOD', 'STORE_ATTR', 'STORE_GLOBAL', 'IMPORT_'))]
        is_op_count = sum(1 for ins in post_ins if ins.opname == "IS_OP")
        specialized_int_ops = [
            ins.opname
            for ins in post_ins
            if any(
                tag in ins.opname
                for tag in ("_INT", "SUBSCR_TUPLE_INT", "ADD_INT", "MULTIPLY_INT", "SUBTRACT_INT")
            )
        ]
        pre_specialized = sum(
            1
            for ins in pre_ins
            if any(tag in ins.opname for tag in ("_INT", "SUBSCR_TUPLE_INT"))
        )
        return {
            "python_version": f"{sys.version_info.major}.{sys.version_info.minor}.{sys.version_info.micro}",
            "pep659_adaptive_supported": supports_adaptive,
            "total_instructions": len(post_ins),
            "is_op_identity_guards": is_op_count,
            "forbidden_call_or_attr_ops": forbidden_hits,
            "forbidden_call_or_attr_count": len(forbidden_hits),
            "pre_warmup_specialized_int_ops": pre_specialized,
            "post_warmup_specialized_int_ops": len(specialized_int_ops),
            "specialized_opcode_histogram": {
                opn: specialized_int_ops.count(opn) for opn in sorted(set(specialized_int_ops))
            },
        }


def _naive_polymorphic_gate_baseline(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    x1 = int(a)
    x2 = int(b)
    x3 = int(c)
    x4 = int(d)
    x5 = int(e)
    if x1 == 1 and x2 == 1:
        return x3 + x4 + x5
    return -30000


def verify_pure_ast_zero_dunder_and_bytecode_spec_v55(pbt_trials: int = 10000, seed: int = 20261127) -> Dict[str, Any]:
    assert_kural3_zero_chr36_v55(GATE_SOURCE_V55)
    tree = ast.parse(GATE_SOURCE_V55)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes: {violations}"
    dead_rep = verify_zero_dead_store_ast_v55(GATE_SOURCE_V55)
    assert dead_rep["dead_store_count"] == 0, f"Dead stores: {dead_rep}"

    dunder_calls = [0]

    class NuclearDunderBombV55:
        def __repr__(self) -> str:
            dunder_calls[0] += 1; raise RuntimeError("repr_bomb")
        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1; raise RuntimeError("eq_bomb")
        def __int__(self) -> int:
            dunder_calls[0] += 1; raise RuntimeError("int_bomb")

    class StealthInt9860V55(int):
        def __pos__(self) -> "StealthInt9860V55":
            dunder_calls[0] += 1; return self

    naive_crashed = False
    try:
        _naive_polymorphic_gate_baseline(NuclearDunderBombV55(), 1, 100, 98, 100)
    except RuntimeError:
        naive_crashed = True
    assert naive_crashed is True and dunder_calls[0] >= 1
    dunder_calls[0] = 0

    naive_bc = CPythonBytecodeSpecializationAuditorV55.inspect_function_bytecode(
        _naive_polymorphic_gate_baseline, [(1, 1, 100, 98, 100)] * 16
    )
    assert naive_bc["forbidden_call_or_attr_count"] >= 5

    hostile_items: List[Any] = [
        None, True, False, 1.0, "1", [1], (1,), {1: 1},
        NuclearDunderBombV55(), StealthInt9860V55(1), StealthInt9860V55(100),
        int("257"), int("-6"), int("106"), int("9860"), (1.0 + 0.0j), b"1",
        bytearray(b"1"), frozenset({1}), slice(1), object(), memoryview(b"1"),
        range(1), set(), Ellipsis, NotImplemented, StealthInt9860V55(98),
        StealthInt9860V55(0), StealthInt9860V55(-5), StealthInt9860V55(105),
        int("1000"), int("-999"), float("nan"), float("inf"), NuclearDunderBombV55(),
    ]
    assert len(hostile_items) == 35
    hostile_checks = 0
    for slot in range(5):
        for h_item in hostile_items:
            args: List[Any] = [1, 1, 100, 98, 100]
            args[slot] = h_item
            assert konu4_unified_v55_78op_depth2_spec_gate_bps(*args) == -30000
            hostile_checks += 1
    assert hostile_checks == 175 and dunder_calls[0] == 0

    warmup_64 = [(1, 1, 30 + (k % 70), 40 + (k % 60), 99 + (k % 2)) for k in range(64)]
    v55_bc = CPythonBytecodeSpecializationAuditorV55.inspect_function_bytecode(
        konu4_unified_v55_78op_depth2_spec_gate_bps, warmup_64
    )
    assert v55_bc["forbidden_call_or_attr_count"] == 0
    assert v55_bc["is_op_identity_guards"] == 555
    if v55_bc["pep659_adaptive_supported"]:
        assert v55_bc["post_warmup_specialized_int_ops"] >= 10

    singleton_probes = 0
    for slot in range(5):
        for val in range(-5, 106):
            args = [1, 1, 100, 98, 100]
            args[slot] = val
            sc = konu4_unified_v55_78op_depth2_spec_gate_bps(*args)
            if slot in (0, 1):
                exp = -29000 if (val < 0 or val > 1) else (-26000 if val == 0 else 9860)
                assert sc == exp
            elif slot == 2:
                if val < 0 or val > 100: assert sc == -29000
                elif val < 30: assert sc == -26000
                else: assert 4200 <= sc <= 10154
            singleton_probes += 1
    assert singleton_probes == 555

    rng = random.Random(seed)
    pockets = 0
    for _ in range(pbt_trials):
        u1, u2 = rng.randint(0, 9), rng.randint(0, 9)
        v_lo, v_hi = 30 + 7 * u1, 30 + 7 * (u1 + 1)
        g_lo, g_hi = 40 + 6 * u2, 40 + 6 * (u2 + 1)
        h12 = (
            konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_hi, g_hi, 99)
            + konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_lo, 99)
            - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_hi, g_lo, 99)
            - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_hi, 99)
        )
        h13 = (
            konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_hi, g_lo, 100)
            + konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_lo, 99)
            - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_hi, g_lo, 99)
            - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_lo, 100)
        )
        h23 = (
            konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_hi, 100)
            + konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_lo, 99)
            - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_hi, 99)
            - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, v_lo, g_lo, 100)
        )
        if (h12, h13, h23) != (2, 2, 2):
            pockets += 1
    assert pockets == 0

    min_pass = konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, 30, 40, 99)
    max_pass = konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, 100, 100, 100)
    live_9860 = konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, 100, 98, 100)
    sep_gap = min_pass - konu4_unified_v55_78op_depth2_spec_gate_bps(1, 1, 29, 100, 100)
    assert min_pass == 4200 and max_pass == 10154 and live_9860 == 9860 and sep_gap == 30200
    return {
        "ast_forbidden_violations": 0,
        "dead_store_count": dead_rep["dead_store_count"],
        "hostile_probes_minus30000": hostile_checks,
        "dunders_invoked": dunder_calls[0],
        "singleton_probes_555": singleton_probes,
        "pbt_trials": pbt_trials,
        "supermodular_pockets": pockets,
        "separation_gap_bps": sep_gap,
        "min_pass_bps": min_pass,
        "max_pass_bps": max_pass,
        "canonical_witness_9860_bps": live_9860,
        "pep659_bytecode_specialization_audit": v55_bc,
        "naive_polymorphic_baseline_forbidden_ops": naive_bc["forbidden_call_or_attr_count"],
    }
