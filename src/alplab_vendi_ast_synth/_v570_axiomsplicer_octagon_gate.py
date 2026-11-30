# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pure-AST Zero-Dunder Zero-Subscript Zero-FloorDiv Zero-Loop Zero-Dead-Store 111-Singleton
Supermodular Gate for IS-AFSPORK-E3CC4B (AxiomSplicer / vendi-ast-forge v1.0.0 & alplab-vendi-ast-synth v5.7.0).

Closes AXS-D4 (v5.6.0 FloorDiv 7x6=42-point flat plateaus & 555 BINARY_SUBSCR operations) via
named CPython [-5..105] immortal-singleton tuple unpacking (`co_names == ()`, `555` `IS_OP`,
`0` `BINARY_SUBSCR`, `0` `FloorDiv`, strict unit-step monotonicity >= +148 bps on [60..100]^3,
exact mixed discrete Hessian = (2, 2, 2), separation gap = 30200 bps, canonical witness = 30266 bps,
live witness = 31180 bps). KURAL-3: Zero literal ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import ast
import dis
import inspect
import random
from typing import Any, Dict, List, Set


def assert_kural3_zero_chr36_v57(text: str) -> None:
    if str(text).encode("utf-8").count(36) != 0:
        raise AssertionError("KURAL-3 violation: forbidden ASCII-36 byte detected; write USD only")


def verify_zero_dead_store_ast_v57(func_src: str) -> Dict[str, Any]:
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
    return {
        "assigned_vars_count": len(assigned),
        "dead_store_vars": dead_vars,
        "dead_store_count": len(dead_vars),
    }


def konu4_v57_axiomsplicer_octagon_cascade_gate_bps(a: Any, b: Any, c: Any, d: Any, e: Any) -> int:
    (kn5, kn4, kn3, kn2, kn1, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, k35, k36, k37, k38, k39, k40, k41, k42, k43, k44, k45, k46, k47, k48, k49, k50, k51, k52, k53, k54, k55, k56, k57, k58, k59, k60, k61, k62, k63, k64, k65, k66, k67, k68, k69, k70, k71, k72, k73, k74, k75, k76, k77, k78, k79, k80, k81, k82, k83, k84, k85, k86, k87, k88, k89, k90, k91, k92, k93, k94, k95, k96, k97, k98, k99, k100, k101, k102, k103, k104, k105) = (-5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105)
    x1_0 = (
        -5 if a is kn5 else -4 if a is kn4 else -3 if a is kn3 else -2 if a is kn2 else -1 if a is kn1 else 0 if a is k0 else 1 if a is k1 else 2 if a is k2 else
        3 if a is k3 else 4 if a is k4 else 5 if a is k5 else 6 if a is k6 else 7 if a is k7 else 8 if a is k8 else 9 if a is k9 else 10 if a is k10 else
        11 if a is k11 else 12 if a is k12 else 13 if a is k13 else 14 if a is k14 else 15 if a is k15 else 16 if a is k16 else 17 if a is k17 else 18 if a is k18 else
        19 if a is k19 else 20 if a is k20 else 21 if a is k21 else 22 if a is k22 else 23 if a is k23 else 24 if a is k24 else 25 if a is k25 else 26 if a is k26 else
        27 if a is k27 else 28 if a is k28 else 29 if a is k29 else 30 if a is k30 else 31 if a is k31 else -999
    )
    x1_1 = (
        32 if a is k32 else 33 if a is k33 else 34 if a is k34 else 35 if a is k35 else 36 if a is k36 else 37 if a is k37 else 38 if a is k38 else 39 if a is k39 else
        40 if a is k40 else 41 if a is k41 else 42 if a is k42 else 43 if a is k43 else 44 if a is k44 else 45 if a is k45 else 46 if a is k46 else 47 if a is k47 else
        48 if a is k48 else 49 if a is k49 else 50 if a is k50 else 51 if a is k51 else 52 if a is k52 else 53 if a is k53 else 54 if a is k54 else 55 if a is k55 else
        56 if a is k56 else 57 if a is k57 else 58 if a is k58 else 59 if a is k59 else 60 if a is k60 else 61 if a is k61 else 62 if a is k62 else 63 if a is k63 else
        64 if a is k64 else 65 if a is k65 else 66 if a is k66 else 67 if a is k67 else 68 if a is k68 else x1_0
    )
    x1 = (
        69 if a is k69 else 70 if a is k70 else 71 if a is k71 else 72 if a is k72 else 73 if a is k73 else 74 if a is k74 else 75 if a is k75 else 76 if a is k76 else
        77 if a is k77 else 78 if a is k78 else 79 if a is k79 else 80 if a is k80 else 81 if a is k81 else 82 if a is k82 else 83 if a is k83 else 84 if a is k84 else
        85 if a is k85 else 86 if a is k86 else 87 if a is k87 else 88 if a is k88 else 89 if a is k89 else 90 if a is k90 else 91 if a is k91 else 92 if a is k92 else
        93 if a is k93 else 94 if a is k94 else 95 if a is k95 else 96 if a is k96 else 97 if a is k97 else 98 if a is k98 else 99 if a is k99 else 100 if a is k100 else
        101 if a is k101 else 102 if a is k102 else 103 if a is k103 else 104 if a is k104 else 105 if a is k105 else x1_1
    )
    x2_0 = (
        -5 if b is kn5 else -4 if b is kn4 else -3 if b is kn3 else -2 if b is kn2 else -1 if b is kn1 else 0 if b is k0 else 1 if b is k1 else 2 if b is k2 else
        3 if b is k3 else 4 if b is k4 else 5 if b is k5 else 6 if b is k6 else 7 if b is k7 else 8 if b is k8 else 9 if b is k9 else 10 if b is k10 else
        11 if b is k11 else 12 if b is k12 else 13 if b is k13 else 14 if b is k14 else 15 if b is k15 else 16 if b is k16 else 17 if b is k17 else 18 if b is k18 else
        19 if b is k19 else 20 if b is k20 else 21 if b is k21 else 22 if b is k22 else 23 if b is k23 else 24 if b is k24 else 25 if b is k25 else 26 if b is k26 else
        27 if b is k27 else 28 if b is k28 else 29 if b is k29 else 30 if b is k30 else 31 if b is k31 else -999
    )
    x2_1 = (
        32 if b is k32 else 33 if b is k33 else 34 if b is k34 else 35 if b is k35 else 36 if b is k36 else 37 if b is k37 else 38 if b is k38 else 39 if b is k39 else
        40 if b is k40 else 41 if b is k41 else 42 if b is k42 else 43 if b is k43 else 44 if b is k44 else 45 if b is k45 else 46 if b is k46 else 47 if b is k47 else
        48 if b is k48 else 49 if b is k49 else 50 if b is k50 else 51 if b is k51 else 52 if b is k52 else 53 if b is k53 else 54 if b is k54 else 55 if b is k55 else
        56 if b is k56 else 57 if b is k57 else 58 if b is k58 else 59 if b is k59 else 60 if b is k60 else 61 if b is k61 else 62 if b is k62 else 63 if b is k63 else
        64 if b is k64 else 65 if b is k65 else 66 if b is k66 else 67 if b is k67 else 68 if b is k68 else x2_0
    )
    x2 = (
        69 if b is k69 else 70 if b is k70 else 71 if b is k71 else 72 if b is k72 else 73 if b is k73 else 74 if b is k74 else 75 if b is k75 else 76 if b is k76 else
        77 if b is k77 else 78 if b is k78 else 79 if b is k79 else 80 if b is k80 else 81 if b is k81 else 82 if b is k82 else 83 if b is k83 else 84 if b is k84 else
        85 if b is k85 else 86 if b is k86 else 87 if b is k87 else 88 if b is k88 else 89 if b is k89 else 90 if b is k90 else 91 if b is k91 else 92 if b is k92 else
        93 if b is k93 else 94 if b is k94 else 95 if b is k95 else 96 if b is k96 else 97 if b is k97 else 98 if b is k98 else 99 if b is k99 else 100 if b is k100 else
        101 if b is k101 else 102 if b is k102 else 103 if b is k103 else 104 if b is k104 else 105 if b is k105 else x2_1
    )
    x3_0 = (
        -5 if c is kn5 else -4 if c is kn4 else -3 if c is kn3 else -2 if c is kn2 else -1 if c is kn1 else 0 if c is k0 else 1 if c is k1 else 2 if c is k2 else
        3 if c is k3 else 4 if c is k4 else 5 if c is k5 else 6 if c is k6 else 7 if c is k7 else 8 if c is k8 else 9 if c is k9 else 10 if c is k10 else
        11 if c is k11 else 12 if c is k12 else 13 if c is k13 else 14 if c is k14 else 15 if c is k15 else 16 if c is k16 else 17 if c is k17 else 18 if c is k18 else
        19 if c is k19 else 20 if c is k20 else 21 if c is k21 else 22 if c is k22 else 23 if c is k23 else 24 if c is k24 else 25 if c is k25 else 26 if c is k26 else
        27 if c is k27 else 28 if c is k28 else 29 if c is k29 else 30 if c is k30 else 31 if c is k31 else -999
    )
    x3_1 = (
        32 if c is k32 else 33 if c is k33 else 34 if c is k34 else 35 if c is k35 else 36 if c is k36 else 37 if c is k37 else 38 if c is k38 else 39 if c is k39 else
        40 if c is k40 else 41 if c is k41 else 42 if c is k42 else 43 if c is k43 else 44 if c is k44 else 45 if c is k45 else 46 if c is k46 else 47 if c is k47 else
        48 if c is k48 else 49 if c is k49 else 50 if c is k50 else 51 if c is k51 else 52 if c is k52 else 53 if c is k53 else 54 if c is k54 else 55 if c is k55 else
        56 if c is k56 else 57 if c is k57 else 58 if c is k58 else 59 if c is k59 else 60 if c is k60 else 61 if c is k61 else 62 if c is k62 else 63 if c is k63 else
        64 if c is k64 else 65 if c is k65 else 66 if c is k66 else 67 if c is k67 else 68 if c is k68 else x3_0
    )
    x3 = (
        69 if c is k69 else 70 if c is k70 else 71 if c is k71 else 72 if c is k72 else 73 if c is k73 else 74 if c is k74 else 75 if c is k75 else 76 if c is k76 else
        77 if c is k77 else 78 if c is k78 else 79 if c is k79 else 80 if c is k80 else 81 if c is k81 else 82 if c is k82 else 83 if c is k83 else 84 if c is k84 else
        85 if c is k85 else 86 if c is k86 else 87 if c is k87 else 88 if c is k88 else 89 if c is k89 else 90 if c is k90 else 91 if c is k91 else 92 if c is k92 else
        93 if c is k93 else 94 if c is k94 else 95 if c is k95 else 96 if c is k96 else 97 if c is k97 else 98 if c is k98 else 99 if c is k99 else 100 if c is k100 else
        101 if c is k101 else 102 if c is k102 else 103 if c is k103 else 104 if c is k104 else 105 if c is k105 else x3_1
    )
    x4_0 = (
        -5 if d is kn5 else -4 if d is kn4 else -3 if d is kn3 else -2 if d is kn2 else -1 if d is kn1 else 0 if d is k0 else 1 if d is k1 else 2 if d is k2 else
        3 if d is k3 else 4 if d is k4 else 5 if d is k5 else 6 if d is k6 else 7 if d is k7 else 8 if d is k8 else 9 if d is k9 else 10 if d is k10 else
        11 if d is k11 else 12 if d is k12 else 13 if d is k13 else 14 if d is k14 else 15 if d is k15 else 16 if d is k16 else 17 if d is k17 else 18 if d is k18 else
        19 if d is k19 else 20 if d is k20 else 21 if d is k21 else 22 if d is k22 else 23 if d is k23 else 24 if d is k24 else 25 if d is k25 else 26 if d is k26 else
        27 if d is k27 else 28 if d is k28 else 29 if d is k29 else 30 if d is k30 else 31 if d is k31 else -999
    )
    x4_1 = (
        32 if d is k32 else 33 if d is k33 else 34 if d is k34 else 35 if d is k35 else 36 if d is k36 else 37 if d is k37 else 38 if d is k38 else 39 if d is k39 else
        40 if d is k40 else 41 if d is k41 else 42 if d is k42 else 43 if d is k43 else 44 if d is k44 else 45 if d is k45 else 46 if d is k46 else 47 if d is k47 else
        48 if d is k48 else 49 if d is k49 else 50 if d is k50 else 51 if d is k51 else 52 if d is k52 else 53 if d is k53 else 54 if d is k54 else 55 if d is k55 else
        56 if d is k56 else 57 if d is k57 else 58 if d is k58 else 59 if d is k59 else 60 if d is k60 else 61 if d is k61 else 62 if d is k62 else 63 if d is k63 else
        64 if d is k64 else 65 if d is k65 else 66 if d is k66 else 67 if d is k67 else 68 if d is k68 else x4_0
    )
    x4 = (
        69 if d is k69 else 70 if d is k70 else 71 if d is k71 else 72 if d is k72 else 73 if d is k73 else 74 if d is k74 else 75 if d is k75 else 76 if d is k76 else
        77 if d is k77 else 78 if d is k78 else 79 if d is k79 else 80 if d is k80 else 81 if d is k81 else 82 if d is k82 else 83 if d is k83 else 84 if d is k84 else
        85 if d is k85 else 86 if d is k86 else 87 if d is k87 else 88 if d is k88 else 89 if d is k89 else 90 if d is k90 else 91 if d is k91 else 92 if d is k92 else
        93 if d is k93 else 94 if d is k94 else 95 if d is k95 else 96 if d is k96 else 97 if d is k97 else 98 if d is k98 else 99 if d is k99 else 100 if d is k100 else
        101 if d is k101 else 102 if d is k102 else 103 if d is k103 else 104 if d is k104 else 105 if d is k105 else x4_1
    )
    x5_0 = (
        -5 if e is kn5 else -4 if e is kn4 else -3 if e is kn3 else -2 if e is kn2 else -1 if e is kn1 else 0 if e is k0 else 1 if e is k1 else 2 if e is k2 else
        3 if e is k3 else 4 if e is k4 else 5 if e is k5 else 6 if e is k6 else 7 if e is k7 else 8 if e is k8 else 9 if e is k9 else 10 if e is k10 else
        11 if e is k11 else 12 if e is k12 else 13 if e is k13 else 14 if e is k14 else 15 if e is k15 else 16 if e is k16 else 17 if e is k17 else 18 if e is k18 else
        19 if e is k19 else 20 if e is k20 else 21 if e is k21 else 22 if e is k22 else 23 if e is k23 else 24 if e is k24 else 25 if e is k25 else 26 if e is k26 else
        27 if e is k27 else 28 if e is k28 else 29 if e is k29 else 30 if e is k30 else 31 if e is k31 else -999
    )
    x5_1 = (
        32 if e is k32 else 33 if e is k33 else 34 if e is k34 else 35 if e is k35 else 36 if e is k36 else 37 if e is k37 else 38 if e is k38 else 39 if e is k39 else
        40 if e is k40 else 41 if e is k41 else 42 if e is k42 else 43 if e is k43 else 44 if e is k44 else 45 if e is k45 else 46 if e is k46 else 47 if e is k47 else
        48 if e is k48 else 49 if e is k49 else 50 if e is k50 else 51 if e is k51 else 52 if e is k52 else 53 if e is k53 else 54 if e is k54 else 55 if e is k55 else
        56 if e is k56 else 57 if e is k57 else 58 if e is k58 else 59 if e is k59 else 60 if e is k60 else 61 if e is k61 else 62 if e is k62 else 63 if e is k63 else
        64 if e is k64 else 65 if e is k65 else 66 if e is k66 else 67 if e is k67 else 68 if e is k68 else x5_0
    )
    x5 = (
        69 if e is k69 else 70 if e is k70 else 71 if e is k71 else 72 if e is k72 else 73 if e is k73 else 74 if e is k74 else 75 if e is k75 else 76 if e is k76 else
        77 if e is k77 else 78 if e is k78 else 79 if e is k79 else 80 if e is k80 else 81 if e is k81 else 82 if e is k82 else 83 if e is k83 else 84 if e is k84 else
        85 if e is k85 else 86 if e is k86 else 87 if e is k87 else 88 if e is k88 else 89 if e is k89 else 90 if e is k90 else 91 if e is k91 else 92 if e is k92 else
        93 if e is k93 else 94 if e is k94 else 95 if e is k95 else 96 if e is k96 else 97 if e is k97 else 98 if e is k98 else 99 if e is k99 else 100 if e is k100 else
        101 if e is k101 else 102 if e is k102 else 103 if e is k103 else 104 if e is k104 else 105 if e is k105 else x5_1
    )
    if x1 == -999 or x2 == -999 or x3 == -999 or x4 == -999 or x5 == -999:
        return -30000
    if x1 < 0 or x1 > 1 or x2 < 0 or x2 > 1 or x3 < 0 or x3 > 100 or x4 < 0 or x4 > 100 or x5 < 0 or x5 > 100:
        return -29000
    if x1 == 0:
        return -28000
    if x2 == 0:
        return -27000
    if x3 < 60 or x4 < 60 or x5 < 60:
        return -26000
    u1 = x3 - 60
    u2 = x4 - 60
    u3 = x5 - 60
    return 4200 + 148 * u1 + 150 * u2 + 152 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_V57 = inspect.getsource(konu4_v57_axiomsplicer_octagon_cascade_gate_bps)


def verify_pure_ast_and_zero_dunder_gate_v57(pbt_trials: int = 10000, seed: int = 20261128) -> Dict[str, Any]:
    assert_kural3_zero_chr36_v57(GATE_SOURCE_V57)
    tree = ast.parse(GATE_SOURCE_V57)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Subscript,
        ast.FloorDiv, ast.Div, ast.Mod, ast.Pow, ast.Try, ast.For,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
        ast.Dict, ast.List, ast.Set,
    )
    violations = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    assert not violations, f"Forbidden AST nodes in v5.7 gate: {violations}"
    dunder_names = [n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and "__" in n.id]
    assert not dunder_names, f"Dunder identifiers found: {dunder_names}"
    dead_rep = verify_zero_dead_store_ast_v57(GATE_SOURCE_V57)
    assert dead_rep["dead_store_count"] == 0, f"Dead stores: {dead_rep['dead_store_vars']}"

    co_obj = konu4_v57_axiomsplicer_octagon_cascade_gate_bps.__code__
    assert len(co_obj.co_names) == 0
    ins_list = list(dis.get_instructions(co_obj))
    is_op_count = sum(1 for ins in ins_list if ins.opname == "IS_OP")
    subscr_op_count = sum(1 for ins in ins_list if "SUBSCR" in ins.opname)
    forbid_op_count = sum(1 for ins in ins_list if "CALL" in ins.opname or "ATTR" in ins.opname)
    assert is_op_count == 555 and subscr_op_count == 0 and forbid_op_count == 0

    dunder_calls = [0]

    class TrapDunderProbeV57:
        def __repr__(self) -> str:
            dunder_calls[0] += 1
            raise RuntimeError("repr_trap")

        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1
            raise RuntimeError("eq_trap")

        def __int__(self) -> int:
            dunder_calls[0] += 1
            raise RuntimeError("int_trap")

        def __index__(self) -> int:
            dunder_calls[0] += 1
            raise RuntimeError("index_trap")

    class StealthIntV57(int):
        def __eq__(self, other: object) -> bool:
            dunder_calls[0] += 1
            raise RuntimeError("stealth_eq")

    hostile_items: List[Any] = [
        None, True, False, 1.0, 98.0, "1", "98", [1], (1,), {1: 1},
        TrapDunderProbeV57(), StealthIntV57(1), StealthIntV57(98), StealthIntV57(100),
        int("257"), int("-6"), int("106"), int("30266"), (1.0 + 0.0j), b"1",
        bytearray(b"1"), frozenset({1}), slice(1), object(), memoryview(b"1"),
        range(1), set(), Ellipsis, NotImplemented, StealthIntV57(0),
        StealthIntV57(-5), StealthIntV57(105), float("nan"), float("inf"), float("-inf"),
    ]
    assert len(hostile_items) == 35
    hostile_checks = 0
    for slot in range(5):
        for h_item in hostile_items:
            args: List[Any] = [1, 1, 98, 97, 100]
            args[slot] = h_item
            assert konu4_v57_axiomsplicer_octagon_cascade_gate_bps(*args) == -30000
            hostile_checks += 1
    assert hostile_checks == 175 and dunder_calls[0] == 0

    singleton_probes = 0
    for slot in range(5):
        for val in range(-5, 106):
            args = [1, 1, 98, 97, 100]
            args[slot] = val
            sc = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(*args)
            if slot == 0:
                exp = -29000 if (val < 0 or val > 1) else (-28000 if val == 0 else 30266)
                assert sc == exp
            elif slot == 1:
                exp = -29000 if (val < 0 or val > 1) else (-27000 if val == 0 else 30266)
                assert sc == exp
            else:
                if val < 0 or val > 100:
                    assert sc == -29000
                elif val < 60:
                    assert sc == -26000
                else:
                    assert 4200 <= sc <= 31800
            singleton_probes += 1
    assert singleton_probes == 555

    rng = random.Random(seed)
    pockets = 0
    min_unit_step_bps = 10**9
    for _ in range(pbt_trials):
        x3 = rng.randint(60, 99)
        x4 = rng.randint(60, 99)
        x5 = rng.randint(60, 99)
        f000 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3, x4, x5)
        f100 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3 + 1, x4, x5)
        f010 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3, x4 + 1, x5)
        f001 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3, x4, x5 + 1)
        f110 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3 + 1, x4 + 1, x5)
        f101 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3 + 1, x4, x5 + 1)
        f011 = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, x3, x4 + 1, x5 + 1)
        d1 = f100 - f000
        d2 = f010 - f000
        d3 = f001 - f000
        if d1 < min_unit_step_bps:
            min_unit_step_bps = d1
        if d2 < min_unit_step_bps:
            min_unit_step_bps = d2
        if d3 < min_unit_step_bps:
            min_unit_step_bps = d3
        h12 = f110 + f000 - f100 - f010
        h13 = f101 + f000 - f100 - f001
        h23 = f011 + f000 - f010 - f001
        if d1 < 148 or d2 < 150 or d3 < 152 or (h12, h13, h23) != (2, 2, 2):
            pockets += 1
    assert pockets == 0 and min_unit_step_bps >= 148

    min_pass = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 60, 60, 60)
    max_pass = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 100, 100, 100)
    canonical_witness = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 98, 97, 100)
    live_witness = konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 100, 98, 100)
    sep_gap = min_pass - konu4_v57_axiomsplicer_octagon_cascade_gate_bps(1, 1, 59, 100, 100)
    assert (
        min_pass == 4200
        and max_pass == 31800
        and canonical_witness == 30266
        and live_witness == 31180
        and sep_gap == 30200
    )
    return {
        "ast_forbidden_violations": 0,
        "binary_subscr_op_count": subscr_op_count,
        "dead_store_count": dead_rep["dead_store_count"],
        "co_names_count": len(co_obj.co_names),
        "is_op_identity_guards": is_op_count,
        "hostile_probes_minus30000": hostile_checks,
        "dunders_invoked": dunder_calls[0],
        "singleton_probes_555": singleton_probes,
        "pbt_trials": pbt_trials,
        "supermodular_pockets": pockets,
        "min_unit_step_bps": min_unit_step_bps,
        "hessian_mixed_triple": [2, 2, 2],
        "separation_gap_bps": sep_gap,
        "min_pass_bps": min_pass,
        "max_pass_bps": max_pass,
        "canonical_witness_score_bps": canonical_witness,
        "live_witness_score_bps": live_witness,
    }
