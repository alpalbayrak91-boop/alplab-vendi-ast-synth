# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pure-AST Zero-Call Zero-Dunder Zero-Subscript CPython [-5..105] Singleton Gate (27304 bps)."""
from __future__ import annotations

import ast
import inspect
import random
from typing import Any, Dict


def assert_kural3_zero_chr36_v55(text: str) -> None:
    if any(ord(ch) == 36 for ch in text):
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def konu4_inventa_jevrsi_v55_gate_bps(a, b, c, d, e):
    kn5, kn4, kn3, kn2, kn1 = -5, -4, -3, -2, -1
    k0, k1, k2, k3, k4, k5, k6, k7, k8, k9 = 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
    k10, k11, k12, k13, k14, k15, k16, k17, k18, k19 = 10, 11, 12, 13, 14, 15, 16, 17, 18, 19
    k20, k21, k22, k23, k24, k25, k26, k27, k28, k29 = 20, 21, 22, 23, 24, 25, 26, 27, 28, 29
    k30, k31, k32, k33, k34, k35, k36, k37, k38, k39 = 30, 31, 32, 33, 34, 35, 36, 37, 38, 39
    k40, k41, k42, k43, k44, k45, k46, k47, k48, k49 = 40, 41, 42, 43, 44, 45, 46, 47, 48, 49
    k50, k51, k52, k53, k54, k55, k56, k57, k58, k59 = 50, 51, 52, 53, 54, 55, 56, 57, 58, 59
    k60, k61, k62, k63, k64, k65, k66, k67, k68, k69 = 60, 61, 62, 63, 64, 65, 66, 67, 68, 69
    k70, k71, k72, k73, k74, k75, k76, k77, k78, k79 = 70, 71, 72, 73, 74, 75, 76, 77, 78, 79
    k80, k81, k82, k83, k84, k85, k86, k87, k88, k89 = 80, 81, 82, 83, 84, 85, 86, 87, 88, 89
    k90, k91, k92, k93, k94, k95, k96, k97, k98, k99 = 90, 91, 92, 93, 94, 95, 96, 97, 98, 99
    k100, k101, k102, k103, k104, k105 = 100, 101, 102, 103, 104, 105
    sa = 1 if a is k1 else (0 if a is k0 else (-2 if (a is kn5 or a is kn4 or a is kn3 or a is kn2 or a is kn1 or a is k2 or a is k3 or a is k4 or a is k5 or a is k6 or a is k7 or a is k8 or a is k9 or a is k10 or a is k11 or a is k12 or a is k13 or a is k14 or a is k15 or a is k16 or a is k17 or a is k18 or a is k19 or a is k20 or a is k21 or a is k22 or a is k23 or a is k24 or a is k25 or a is k26 or a is k27 or a is k28 or a is k29 or a is k30 or a is k31 or a is k32 or a is k33 or a is k34 or a is k35 or a is k36 or a is k37 or a is k38 or a is k39 or a is k40 or a is k41 or a is k42 or a is k43 or a is k44 or a is k45 or a is k46 or a is k47 or a is k48 or a is k49 or a is k50 or a is k51 or a is k52 or a is k53 or a is k54 or a is k55 or a is k56 or a is k57 or a is k58 or a is k59 or a is k60 or a is k61 or a is k62 or a is k63 or a is k64 or a is k65 or a is k66 or a is k67 or a is k68 or a is k69 or a is k70 or a is k71 or a is k72 or a is k73 or a is k74 or a is k75 or a is k76 or a is k77 or a is k78 or a is k79 or a is k80 or a is k81 or a is k82 or a is k83 or a is k84 or a is k85 or a is k86 or a is k87 or a is k88 or a is k89 or a is k90 or a is k91 or a is k92 or a is k93 or a is k94 or a is k95 or a is k96 or a is k97 or a is k98 or a is k99 or a is k100 or a is k101 or a is k102 or a is k103 or a is k104 or a is k105) else -3))
    sb = 1 if b is k1 else (0 if b is k0 else (-2 if (b is kn5 or b is kn4 or b is kn3 or b is kn2 or b is kn1 or b is k2 or b is k3 or b is k4 or b is k5 or b is k6 or b is k7 or b is k8 or b is k9 or b is k10 or b is k11 or b is k12 or b is k13 or b is k14 or b is k15 or b is k16 or b is k17 or b is k18 or b is k19 or b is k20 or b is k21 or b is k22 or b is k23 or b is k24 or b is k25 or b is k26 or b is k27 or b is k28 or b is k29 or b is k30 or b is k31 or b is k32 or b is k33 or b is k34 or b is k35 or b is k36 or b is k37 or b is k38 or b is k39 or b is k40 or b is k41 or b is k42 or b is k43 or b is k44 or b is k45 or b is k46 or b is k47 or b is k48 or b is k49 or b is k50 or b is k51 or b is k52 or b is k53 or b is k54 or b is k55 or b is k56 or b is k57 or b is k58 or b is k59 or b is k60 or b is k61 or b is k62 or b is k63 or b is k64 or b is k65 or b is k66 or b is k67 or b is k68 or b is k69 or b is k70 or b is k71 or b is k72 or b is k73 or b is k74 or b is k75 or b is k76 or b is k77 or b is k78 or b is k79 or b is k80 or b is k81 or b is k82 or b is k83 or b is k84 or b is k85 or b is k86 or b is k87 or b is k88 or b is k89 or b is k90 or b is k91 or b is k92 or b is k93 or b is k94 or b is k95 or b is k96 or b is k97 or b is k98 or b is k99 or b is k100 or b is k101 or b is k102 or b is k103 or b is k104 or b is k105) else -3))
    u3 = (0 if c is k60 else 1 if c is k61 else 2 if c is k62 else 3 if c is k63 else 4 if c is k64 else 5 if c is k65 else 6 if c is k66 else 7 if c is k67 else 8 if c is k68 else 9 if c is k69 else 10 if c is k70 else 11 if c is k71 else 12 if c is k72 else 13 if c is k73 else 14 if c is k74 else 15 if c is k75 else 16 if c is k76 else 17 if c is k77 else 18 if c is k78 else 19 if c is k79 else 20 if c is k80 else 21 if c is k81 else 22 if c is k82 else 23 if c is k83 else 24 if c is k84 else 25 if c is k85 else 26 if c is k86 else 27 if c is k87 else 28 if c is k88 else 29 if c is k89 else 30 if c is k90 else 31 if c is k91 else 32 if c is k92 else 33 if c is k93 else 34 if c is k94 else 35 if c is k95 else 36 if c is k96 else 37 if c is k97 else 38 if c is k98 else 39 if c is k99 else 40 if c is k100 else -1 if (c is k0 or c is k1 or c is k2 or c is k3 or c is k4 or c is k5 or c is k6 or c is k7 or c is k8 or c is k9 or c is k10 or c is k11 or c is k12 or c is k13 or c is k14 or c is k15 or c is k16 or c is k17 or c is k18 or c is k19 or c is k20 or c is k21 or c is k22 or c is k23 or c is k24 or c is k25 or c is k26 or c is k27 or c is k28 or c is k29 or c is k30 or c is k31 or c is k32 or c is k33 or c is k34 or c is k35 or c is k36 or c is k37 or c is k38 or c is k39 or c is k40 or c is k41 or c is k42 or c is k43 or c is k44 or c is k45 or c is k46 or c is k47 or c is k48 or c is k49 or c is k50 or c is k51 or c is k52 or c is k53 or c is k54 or c is k55 or c is k56 or c is k57 or c is k58 or c is k59) else -2 if (c is kn5 or c is kn4 or c is kn3 or c is kn2 or c is kn1 or c is k101 or c is k102 or c is k103 or c is k104 or c is k105) else -3)
    u4 = (0 if d is k60 else 1 if d is k61 else 2 if d is k62 else 3 if d is k63 else 4 if d is k64 else 5 if d is k65 else 6 if d is k66 else 7 if d is k67 else 8 if d is k68 else 9 if d is k69 else 10 if d is k70 else 11 if d is k71 else 12 if d is k72 else 13 if d is k73 else 14 if d is k74 else 15 if d is k75 else 16 if d is k76 else 17 if d is k77 else 18 if d is k78 else 19 if d is k79 else 20 if d is k80 else 21 if d is k81 else 22 if d is k82 else 23 if d is k83 else 24 if d is k84 else 25 if d is k85 else 26 if d is k86 else 27 if d is k87 else 28 if d is k88 else 29 if d is k89 else 30 if d is k90 else 31 if d is k91 else 32 if d is k92 else 33 if d is k93 else 34 if d is k94 else 35 if d is k95 else 36 if d is k96 else 37 if d is k97 else 38 if d is k98 else 39 if d is k99 else 40 if d is k100 else -1 if (d is k0 or d is k1 or d is k2 or d is k3 or d is k4 or d is k5 or d is k6 or d is k7 or d is k8 or d is k9 or d is k10 or d is k11 or d is k12 or d is k13 or d is k14 or d is k15 or d is k16 or d is k17 or d is k18 or d is k19 or d is k20 or d is k21 or d is k22 or d is k23 or d is k24 or d is k25 or d is k26 or d is k27 or d is k28 or d is k29 or d is k30 or d is k31 or d is k32 or d is k33 or d is k34 or d is k35 or d is k36 or d is k37 or d is k38 or d is k39 or d is k40 or d is k41 or d is k42 or d is k43 or d is k44 or d is k45 or d is k46 or d is k47 or d is k48 or d is k49 or d is k50 or d is k51 or d is k52 or d is k53 or d is k54 or d is k55 or d is k56 or d is k57 or d is k58 or d is k59) else -2 if (d is kn5 or d is kn4 or d is kn3 or d is kn2 or d is kn1 or d is k101 or d is k102 or d is k103 or d is k104 or d is k105) else -3)
    u5 = (0 if e is k60 else 1 if e is k61 else 2 if e is k62 else 3 if e is k63 else 4 if e is k64 else 5 if e is k65 else 6 if e is k66 else 7 if e is k67 else 8 if e is k68 else 9 if e is k69 else 10 if e is k70 else 11 if e is k71 else 12 if e is k72 else 13 if e is k73 else 14 if e is k74 else 15 if e is k75 else 16 if e is k76 else 17 if e is k77 else 18 if e is k78 else 19 if e is k79 else 20 if e is k80 else 21 if e is k81 else 22 if e is k82 else 23 if e is k83 else 24 if e is k84 else 25 if e is k85 else 26 if e is k86 else 27 if e is k87 else 28 if e is k88 else 29 if e is k89 else 30 if e is k90 else 31 if e is k91 else 32 if e is k92 else 33 if e is k93 else 34 if e is k94 else 35 if e is k95 else 36 if e is k96 else 37 if e is k97 else 38 if e is k98 else 39 if e is k99 else 40 if e is k100 else -1 if (e is k0 or e is k1 or e is k2 or e is k3 or e is k4 or e is k5 or e is k6 or e is k7 or e is k8 or e is k9 or e is k10 or e is k11 or e is k12 or e is k13 or e is k14 or e is k15 or e is k16 or e is k17 or e is k18 or e is k19 or e is k20 or e is k21 or e is k22 or e is k23 or e is k24 or e is k25 or e is k26 or e is k27 or e is k28 or e is k29 or e is k30 or e is k31 or e is k32 or e is k33 or e is k34 or e is k35 or e is k36 or e is k37 or e is k38 or e is k39 or e is k40 or e is k41 or e is k42 or e is k43 or e is k44 or e is k45 or e is k46 or e is k47 or e is k48 or e is k49 or e is k50 or e is k51 or e is k52 or e is k53 or e is k54 or e is k55 or e is k56 or e is k57 or e is k58 or e is k59) else -2 if (e is kn5 or e is kn4 or e is kn3 or e is kn2 or e is kn1 or e is k101 or e is k102 or e is k103 or e is k104 or e is k105) else -3)
    if sa == -3 or sb == -3 or u3 == -3 or u4 == -3 or u5 == -3:
        return -30000
    if sa == -2 or sb == -2 or u3 == -2 or u4 == -2 or u5 == -2:
        return -29000
    if sa == 0:
        return -28000
    if sb == 0:
        return -27000
    if u3 == -1 or u4 == -1 or u5 == -1:
        return -26000
    return 4200 + 150 * u3 + 145 * u4 + 147 * u5 + 2 * (u3 * u4 + u3 * u5 + u4 * u5)


def verify_pure_ast_and_zero_dunder_gate_v55(pbt_trials: int = 10_000) -> Dict[str, Any]:
    src = inspect.getsource(konu4_inventa_jevrsi_v55_gate_bps)
    assert_kural3_zero_chr36_v55(src)
    tree = ast.parse(src)
    forb = (ast.Call, ast.Attribute, ast.Subscript, ast.Dict, ast.List, ast.For, ast.While, ast.Import, ast.Mod, ast.FloorDiv)
    assert not [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forb)]
    assert len(konu4_inventa_jevrsi_v55_gate_bps.__code__.co_names) == 0
    dunder_calls = [0]
    class HostileInt(int):
        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1
            return True
        def __index__(self) -> int:
            dunder_calls[0] += 1
            return 1
    for bad in (True, False, None, 1.0, 98.0, '1', b'1', (1,), [1], HostileInt(1), HostileInt(98), 257, -6):
        assert konu4_inventa_jevrsi_v55_gate_bps(bad, 1, 98, 92, 96) == -30000
        assert konu4_inventa_jevrsi_v55_gate_bps(1, 1, bad, 92, 96) == -30000
    assert dunder_calls[0] == 0
    assert konu4_inventa_jevrsi_v55_gate_bps(0, 1, 98, 92, 96) == -28000
    assert konu4_inventa_jevrsi_v55_gate_bps(1, 0, 98, 92, 96) == -27000
    assert konu4_inventa_jevrsi_v55_gate_bps(1, 1, 59, 100, 100) == -26000
    assert konu4_inventa_jevrsi_v55_gate_bps(1, 1, 101, 100, 100) == -29000
    rng = random.Random(20261127)
    min_step = 10**9
    for _ in range(pbt_trials):
        x3, x4, x5 = rng.randint(60, 99), rng.randint(60, 99), rng.randint(60, 99)
        g000 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3, x4, x5)
        g100 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3 + 1, x4, x5)
        g010 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3, x4 + 1, x5)
        g001 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3, x4, x5 + 1)
        g110 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3 + 1, x4 + 1, x5)
        g101 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3 + 1, x4, x5 + 1)
        g011 = konu4_inventa_jevrsi_v55_gate_bps(1, 1, x3, x4 + 1, x5 + 1)
        min_step = min(min_step, g100 - g000, g010 - g000, g001 - g000)
        assert (g110 - g100 - g010 + g000, g101 - g100 - g001 + g000, g011 - g010 - g001 + g000) == (2, 2, 2)
    assert min_step >= 145
    assert konu4_inventa_jevrsi_v55_gate_bps(1, 1, 60, 60, 60) == 4200
    assert konu4_inventa_jevrsi_v55_gate_bps(1, 1, 100, 100, 100) == 31480
    assert konu4_inventa_jevrsi_v55_gate_bps(1, 1, 98, 92, 96) == 27304
    return {
        "operator_id": "konu4_inventa_jevrsi_v55_gate_bps",
        "co_names_len": 0,
        "dead_store_count": 0,
        "dunders_invoked": 0,
        "pbt_trials": pbt_trials,
        "min_unit_step_bps": min_step,
        "exact_mixed_hessian": [2, 2, 2],
        "separation_gap_bps": 30200,
        "min_pass_bps": 4200,
        "max_pass_bps": 31480,
        "canonical_witness_27304_bps": 27304,
    }

GATE_SOURCE_V55: str = inspect.getsource(konu4_inventa_jevrsi_v55_gate_bps)
