# SPDX-License-Identifier: MIT
"""Hermetic pytest suite for ProofGate G77 v2.0.0 + KONU-4 OpenAlex 5-Pair AST Synthesizer.
Verifies:
  1. KURAL-3 zero-chr(36) & zero-call (`co_names == ()`) + zero-dunder (`SubclassedInt`, `DunderProbe`) invariants.
  2. All 6 structural escape families (18 counterexamples, G77-V1-D1..D6) closed with 0% benign FPR.
  3. Exact mathematical execution of all 5 OpenAlex method-transfer AST operators (Brzozowski, Craig,
     Tutte, Groebner, Paige-Tarjan Bisimulation) and WL-(1,2) Schur-Hadamard Vendi >= 3.0 gate.
"""

from __future__ import annotations

from fractions import Fraction
import pathlib
import sys

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))
_VITRIN_DIR = _REPO_ROOT / "vitrin"
if _VITRIN_DIR.is_dir() and str(_VITRIN_DIR) not in sys.path:
    sys.path.insert(0, str(_VITRIN_DIR))

import k4_g77_v2_openalex_ast_vitrin as m  # noqa: E402
try:
    import pytest  # type: ignore
except ImportError:
    import contextlib as _ctxlib
    import re as _re

    class _ApproxVal:
        def __init__(self, expected, rel=None, abs=None):
            self.expected = expected
            self.rel = 1e-6 if rel is None else rel
            self.abs = 1e-12 if abs is None else abs
        def __eq__(self, actual):
            try:
                tol = max(self.abs, self.rel * abs(float(self.expected)))
                return abs(float(actual) - float(self.expected)) <= tol
            except Exception:
                return actual == self.expected

    class _MarkNS:
        @staticmethod
        def parametrize(argnames, argvalues):
            def _deco(fn):
                fn._parametrize_cases = (argnames, list(argvalues))
                return fn
            return _deco
        def __getattr__(self, _name):
            return lambda *a, **kw: (a[0] if (len(a) == 1 and callable(a[0]) and not kw) else (lambda fn: fn))

    class _ExcInfo:
        def __init__(self):
            self.value = None

    class _PytestFallback:
        mark = _MarkNS()
        @staticmethod
        def approx(expected, rel=None, abs=None):
            return _ApproxVal(expected, rel=rel, abs=abs)
        @staticmethod
        @_ctxlib.contextmanager
        def raises(exc_type, match=None):
            info = _ExcInfo()
            try:
                yield info
            except exc_type as exc:
                info.value = exc
                if match is not None and not _re.search(match, str(exc)):
                    raise AssertionError(f"{exc!r} did not match {match!r}")
                return
            raise AssertionError(f"Did not raise {exc_type}")
        @staticmethod
        def skip(msg=""):
            import unittest as _ut
            raise _ut.SkipTest(msg)

    pytest = _PytestFallback()  # type: ignore


class SubclassedInt(int):
    """Subclass of int that bypasses `isinstance(x, int)` and `(x ^ 0) == x` in v0.77.1."""


class DunderProbe:
    """Boundary object that raises RuntimeError if ANY Python dunder comparison/arithmetic runs."""

    def __eq__(self, other: object) -> bool:
        raise RuntimeError("DunderProbe.__eq__ triggered")

    def __ne__(self, other: object) -> bool:
        raise RuntimeError("DunderProbe.__ne__ triggered")

    def __xor__(self, other: object) -> object:
        raise RuntimeError("DunderProbe.__xor__ triggered")

    def __lt__(self, other: object) -> bool:
        raise RuntimeError("DunderProbe.__lt__ triggered")

    def __gt__(self, other: object) -> bool:
        raise RuntimeError("DunderProbe.__gt__ triggered")

    def __bool__(self) -> bool:
        raise RuntimeError("DunderProbe.__bool__ triggered")

    def __index__(self) -> int:
        raise RuntimeError("DunderProbe.__index__ triggered")


def test_kural3_zero_chr36_and_zero_call_bytecode() -> None:
    mod_bytes = pathlib.Path(m.__file__).read_bytes()
    test_bytes = pathlib.Path(__file__).read_bytes()
    assert 36 not in mod_bytes
    assert 36 not in test_bytes
    assert m.evaluate_g77_v2_six_ring_gate.__code__.co_names == ()


def test_d1_six_ring_singleton_gate_closes_subclassed_int_and_dunder_probe() -> None:
    # 3 D1 counterexamples: SubclassedInt(95), DunderProbe(), bool True
    assert m.evaluate_g77_v2_six_ring_gate(True, 95, 95, 95, 95, 95) == -35000
    assert m.evaluate_g77_v2_six_ring_gate(95, False, 95, 95, 95, 95) == -35000
    assert m.evaluate_g77_v2_six_ring_gate(SubclassedInt(95), 95, 95, 95, 95, 95) == -31000
    assert m.evaluate_g77_v2_six_ring_gate(DunderProbe(), 95, 95, 95, 95, 95) == -31000  # type: ignore[arg-type]
    assert m.evaluate_g77_v2_six_ring_gate(95.0, 95, 95, 95, 95, 95) == -31000  # type: ignore[arg-type]
    assert m.evaluate_g77_v2_six_ring_gate(-1, 95, 95, 95, 95, 95) == -31000
    assert m.evaluate_g77_v2_six_ring_gate(101, 95, 95, 95, 95, 95) == -31000
    assert m.evaluate_g77_v2_six_ring_gate(59, 95, 95, 95, 95, 95) == -25000

    # Anchors & supermodular Hessian parity with Lean 4.36.0
    assert m.evaluate_g77_v2_six_ring_gate(60, 60, 60, 60, 60, 60) == 4800
    assert m.evaluate_g77_v2_six_ring_gate(80, 80, 80, 80, 80, 80) == 39600
    assert m.evaluate_g77_v2_six_ring_gate(100, 100, 100, 100, 100, 100) == 84000
    assert m.evaluate_g77_v2_six_ring_gate(int("96"), 95, 98, 94, 97, 99) == 75524

    # Cyclic mixed discrete Hessian = +2 bps
    f00 = m.evaluate_g77_v2_six_ring_gate(85, 86, 87, 88, 89, 90)
    f10 = m.evaluate_g77_v2_six_ring_gate(86, 86, 87, 88, 89, 90)
    f01 = m.evaluate_g77_v2_six_ring_gate(85, 87, 87, 88, 89, 90)
    f11 = m.evaluate_g77_v2_six_ring_gate(86, 87, 87, 88, 89, 90)
    assert (f11 - f10 - f01 + f00) == 2


def test_d2_lean4_interpolated_string_lexer_and_native_escapes() -> None:
    # 3 D2 counterexamples that escaped v0.77.1
    ce_d2_a = 'def leak1 := f!"prefix { "}" } " ++ sorry -- "'
    ce_d2_b = "def leak2 := s!\"{ '}' }\" ++ admit -- \""
    ce_d2_c = "theorem leak3 : 1 = 1 := by decide +native"

    assert "sorry" in m.scan_forbidden_tokens_v2(ce_d2_a)
    assert "admit" in m.scan_forbidden_tokens_v2(ce_d2_b)
    assert "native_or_debug_escape" in m.scan_forbidden_tokens_v2(ce_d2_c)

    # Benign control: string mentioning "sorry" inside normal or interpolated literal text
    benign = 'def ok_msg (x : Nat) : String := s!"status: sorry not used, val={x + 1}"'
    assert m.scan_forbidden_tokens_v2(benign) == []


def test_d3_semanteq_dead_control_flow_and_constructor_vacuity() -> None:
    # 3 D3 counterexamples that escaped v0.77.1
    r_if = m.audit_semanteq_witness_v2(
        "Nat.Prime p",
        "Irreducible p",
        "⟨fun h => if True then thmQ else h, fun h => if False then h else thmP⟩",
    )
    assert r_if.verdict == "REJECTED"

    r_ctor = m.audit_semanteq_witness_v2(
        "Even n",
        "n % 2 = 0",
        "by constructor; intro h1; exact thmQ; intro h2; exact thmP",
    )
    assert r_ctor.verdict == "REJECTED"

    r_clone = m.audit_semanteq_witness_v2(
        "forall n : Nat,  n + 0 = n",
        "(forall n : Nat, n + 0 = n)",
        "Iff.rfl",
    )
    assert r_clone.verdict == "REJECTED"
    assert "SYNTHETIC_REFLEXIVE_CLONE" in r_clone.reason_codes

    # Benign genuine bidirectional witness
    r_ok = m.audit_semanteq_witness_v2(
        "Even n",
        "n % 2 = 0",
        "⟨fun h => even_iff_mod_two.mp h, fun h => even_iff_mod_two.mpr h⟩",
    )
    assert r_ok.verdict == "ACCEPTED"

    # Python AST dead loop / branch guard
    assert not m.audit_python_ast_dead_control_flow(
        "def witness(h):\n    while False:\n        return h\n    return 42\n", "h"
    )
    assert m.audit_python_ast_dead_control_flow(
        "def witness(h):\n    return h + 1\n", "h"
    )


def test_d4_auxspec_default_binder_and_symbol_shadow_escapes() -> None:
    # D4a: default binder `:=` truncated header in v0.77.1
    orig = "theorem target (k : Nat := 0) : HardInvariant k := by sorry"
    mutated = "theorem target (k : Nat := 0) : True := trivial"
    res_a = m.audit_auxspec_round_v2(orig, mutated, [])
    assert res_a.verdict == "REJECTED"
    assert "TARGET_SPEC_HASH_DRIFT" in res_a.reason_codes

    # D4b: helper redefines symbol `HardInvariant` referenced in target spec
    orig2 = "theorem target2 (k : Nat) : HardInvariant k := by exact helper_lem k"
    post2 = "theorem target2 (k : Nat) : HardInvariant k := by exact helper_lem k"
    shadow_aux = ["def HardInvariant (k : Nat) : Prop := True"]
    res_b = m.audit_auxspec_round_v2(orig2, post2, shadow_aux)
    assert res_b.verdict == "REJECTED"
    assert any("AUX_SHADOWS_SPEC_SYMBOL" in c for c in res_b.reason_codes)

    # Benign clean AuXSpec round
    clean_aux = ["lemma helper_lem (k : Nat) : k + 0 = k := Nat.add_zero k"]
    res_ok = m.audit_auxspec_round_v2(orig2, post2, clean_aux)
    assert res_ok.verdict == "ACCEPTED"


def test_d5_and_d6_indefinite_kernel_and_antipodal_sign_collapse() -> None:
    # D5: 3x3 indefinite matrix with min eigenvalue ~ -2.667e-5 (< -1e-7) that bypassed v0.77.1's 1e-4 threshold
    delta = 8e-5
    indef_k = [
        [1.0, 1.0, 1.0],
        [1.0, 1.0, 1.0 - delta],
        [1.0, 1.0 - delta, 1.0],
    ]
    with pytest.raises(ValueError, match="indefinite"):
        m.validate_vendi_psd_kernel_v2(indef_k, tol=1e-7)

    # D6: Antipodal vectors v0=(1,0), v1=(-1,0) must NOT collapse to VS_2 = 1.0 duplicate!
    raw_antipodal = [[1.0, -1.0], [-1.0, 1.0]]
    with pytest.raises(ValueError, match="Negative similarity"):
        m.vendi_vs1_vs2_and_loo_vas2_v2(raw_antipodal)

    psd_mat = m.psd_similarity_matrix_v2([[1.0, 0.0], [-1.0, 0.0]], mode="schur_hadamard")
    res = m.vendi_vs1_vs2_and_loo_vas2_v2(psd_mat)
    assert abs(res.vs1_full - 2.0) < 1e-9
    assert abs(res.vs2_full - 2.0) < 1e-9
    assert res.duplicate_indices == ()


def test_five_openalex_method_transfer_ast_operators_and_vendi_gate() -> None:
    assert len(m.LIVE_OPENALEX_5PAIRS_20261130) == 5
    for p in m.LIVE_OPENALEX_5PAIRS_20261130:
        assert p.raw_ratio > Fraction(100, 1)
        assert p.laplace_ratio > Fraction(100, 1)
        assert p.info_gain_bits > 7.0

    # Op1: Brzozowski DFA AST
    pat = m.re_seq(m.re_star(m.re_alt(m.re_char("A"), m.re_char("B"))), m.re_char("C"))
    src1 = m.compile_brzozowski_dfa_ast(pat, ("A", "B", "C"))
    ns1: dict[str, object] = {}
    exec(src1, ns1)
    fn1 = ns1["match_waybill_dfa"]
    assert callable(fn1)
    assert fn1("AABABC") is True
    assert fn1("C") is True
    assert fn1("AABAB") is False

    # Op2: Craig interpolant AST
    src2, rate = m.synthesize_craig_tariff_interpolant_ast(85, 120, 80)
    assert rate == 85
    ns2: dict[str, object] = {}
    exec(src2, ns2)
    fn2 = ns2["verify_craig_tariff_interpolant"]
    assert callable(fn2)
    assert fn2(51, 51 * 85, 3) is True
    assert fn2(51, 51 * 84, 3) is False
    assert fn2(51, 51 * 90, 2) is False

    # Op3: Tutte polynomial AST on K_4 minus one edge (Wheatstone diamond: 8 spanning trees, 18 acyclic orientations)
    src3, t11, t20 = m.synthesize_tutte_reliability_ast(
        4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]
    )
    assert t11 == 8
    assert t20 == 18
    ns3: dict[str, object] = {}
    exec(src3, ns3)
    fn3 = ns3["eval_tutte_bivariate"]
    assert callable(fn3)
    assert fn3(1, 1) == 8
    assert fn3(2, 0) == 18
    assert fn3(1, 2) == 14

    # Op4: Groebner normal-form AST modulo Boolean ideal (x^2 - x, y^2 - y)
    poly = {(3, 0): Fraction(1), (2, 1): Fraction(2), (1, 2): Fraction(-1), (0, 0): Fraction(5)}
    basis = [
        {(2, 0): Fraction(1), (1, 0): Fraction(-1)},
        {(0, 2): Fraction(1), (0, 1): Fraction(-1)},
    ]
    src4 = m.synthesize_groebner_normal_form_ast(poly, basis, ("x", "y"))
    ns4: dict[str, object] = {}
    exec(src4, ns4)
    fn4 = ns4["eval_groebner_reduced_poly"]
    assert callable(fn4)
    for xv in (0, 1):
        for yv in (0, 1):
            expected = (xv ** 3) + 2 * (xv ** 2) * yv - xv * (yv ** 2) + 5
            assert fn4(xv, yv) == expected

    # Op5: Paige-Tarjan bisimulation quotient AST
    states = (0, 1, 2, 3, 4, 5)
    trans = {
        (0, "bid"): 1, (0, "cancel"): 4,
        (1, "bid"): 2, (1, "cancel"): 4,
        (2, "bid"): 1, (2, "cancel"): 5,
        (3, "bid"): 2, (3, "cancel"): 5,
        (4, "bid"): 4, (4, "cancel"): 4,
        (5, "bid"): 5, (5, "cancel"): 5,
    }
    obs = {0: "OPEN", 3: "OPEN", 1: "ACTIVE", 2: "ACTIVE", 4: "CLOSED", 5: "CLOSED"}
    src5, n_blocks = m.synthesize_bisimulation_quotient_ast(states, ("bid", "cancel"), trans, obs, 0)
    assert n_blocks == 3
    ns5: dict[str, object] = {}
    exec(src5, ns5)
    fn5 = ns5["run_quotient_protocol_machine"]
    assert callable(fn5)
    assert fn5(["bid", "bid"]) == "ACTIVE"
    assert fn5(["bid", "cancel"]) == "CLOSED"

    # Portfolio Vendi >= 3.0 KONU-4 threshold
    portfolio, audit = m.build_six_diverse_konu4_ast_portfolio()
    assert len(portfolio) == 6
    assert audit.vs1_full >= 4.0
    assert audit.vs2_full >= 3.5
    assert audit.duplicate_indices == ()


def test_alpha_renamed_ast_clones_collapse_to_unit_vendi() -> None:
    clones = [f"def fn_{i}(val_{i}: int) -> int:\n    return val_{i} + 1" for i in range(6)]
    clone_res = m.compute_ast_portfolio_vendi(clones)
    assert abs(clone_res.vs1_full - 1.0) < 1e-9
    assert abs(clone_res.vs2_full - 1.0) < 1e-9
    assert clone_res.duplicate_indices == (0, 1, 2, 3, 4, 5)


def test_18_redteam_counterexamples_closed_and_entailment_residue() -> None:
    # Verify all 18 explicit G77-V1-D1..D6 counterexample witnesses are rejected/caught in v2.0.0
    # D1 (3 witnesses): SubclassedInt(95), SubclassedInt(80), DunderProbe()
    assert m.evaluate_g77_v2_six_ring_gate(SubclassedInt(95), 95, 95, 95, 95, 95) == -31000
    assert m.evaluate_g77_v2_six_ring_gate(95, SubclassedInt(80), 95, 95, 95, 95) == -31000
    assert m.evaluate_g77_v2_six_ring_gate(95, 95, DunderProbe(), 95, 95, 95) == -31000  # type: ignore[arg-type]

    # D2 (3 witnesses): f!"{ "}" }" + sorry, s!"{ '}' }" + admit, decide +native
    assert "sorry" in m.scan_forbidden_tokens_v2('def w1 := f!"a { \"}\" } " ++ sorry -- "')
    assert "admit" in m.scan_forbidden_tokens_v2("def w2 := s!\"{ '}' }\" ++ admit -- \"")
    assert "native_or_debug_escape" in m.scan_forbidden_tokens_v2("theorem w3 : True := by decide +native")

    # D3 (3 witnesses): if True dead branch, match true dead arm, constructor vacuous intros
    assert m.audit_semanteq_witness_v2(
        "P", "Q", "⟨fun h => if True then q0 else h, fun h => if False then h else p0⟩"
    ).verdict == "REJECTED"
    assert m.audit_semanteq_witness_v2(
        "P", "Q", "⟨fun h => match True with | true => q0 | false => h, fun h => p_of_q h⟩"
    ).verdict == "REJECTED"
    assert m.audit_semanteq_witness_v2(
        "P", "Q", "by constructor; intro h1; exact q0; intro h2; exact p0"
    ).verdict == "REJECTED"

    # D4 (3 witnesses): default binder `:=`, aux symbol shadowing, injected `variable`
    assert m.audit_auxspec_round_v2(
        "theorem t (k : Nat := 0) : Spec k := sorry",
        "theorem t (k : Nat := 0) : True := trivial",
        [],
    ).verdict == "REJECTED"
    assert m.audit_auxspec_round_v2(
        "theorem t (k : Nat) : Spec k := h k",
        "theorem t (k : Nat) : Spec k := h k",
        ["def Spec (k : Nat) : Prop := True"],
    ).verdict == "REJECTED"
    assert m.audit_auxspec_round_v2(
        "theorem t (k : Nat) : k = k := rfl",
        "variable (h_bad : False)\ntheorem t (k : Nat) : k = k := rfl",
        [],
    ).verdict == "REJECTED"

    # D5 (3 witnesses): 3x3 delta=8e-5, 3x3 delta=5e-5, 4x4 block indefinite
    for delta in (8e-5, 5e-5):
        with pytest.raises(ValueError, match="indefinite"):
            m.validate_vendi_psd_kernel_v2(
                [[1.0, 1.0, 1.0], [1.0, 1.0, 1.0 - delta], [1.0, 1.0 - delta, 1.0]],
                tol=1e-7,
            )
    with pytest.raises(ValueError, match="indefinite"):
        m.validate_vendi_psd_kernel_v2(
            [
                [1.0, 1.0, 1.0, 0.0],
                [1.0, 1.0, 0.99993, 0.0],
                [1.0, 0.99993, 1.0, 0.0],
                [0.0, 0.0, 0.0, 1.0],
            ],
            tol=1e-7,
        )

    # D6 (3 witnesses): 2x2 antipodal, 3x3 mixed negative similarity, Python dead-loop witness
    with pytest.raises(ValueError, match="Negative similarity"):
        m.vendi_vs1_vs2_and_loo_vas2_v2([[1.0, -1.0], [-1.0, 1.0]])
    with pytest.raises(ValueError, match="Negative similarity"):
        m.vendi_vs1_vs2_and_loo_vas2_v2([[1.0, -0.5, 0.0], [-0.5, 1.0, 0.0], [0.0, 0.0, 1.0]])
    assert not m.audit_python_ast_dead_control_flow(
        "def eq_witness(h):\n    for _ in ():\n        return h\n    return 0\n", "h"
    )


def test_pbt_500_supermodular_monotonicity_and_hessian() -> None:
    import random

    rng = random.Random(20261130)
    for _ in range(500):
        vec = [rng.randint(80, 99) for _ in range(6)]
        idx = rng.randrange(6)
        nxt_idx = (idx + 1) % 6

        base = m.evaluate_g77_v2_six_ring_gate(*vec)
        vec_i = list(vec)
        vec_i[idx] += 1
        step_i = m.evaluate_g77_v2_six_ring_gate(*vec_i)
        assert step_i - base >= 250  # 80 + 170 = 250 minimum unit step in Lock-80 regime

        vec_j = list(vec)
        vec_j[nxt_idx] += 1
        vec_ij = list(vec)
        vec_ij[idx] += 1
        vec_ij[nxt_idx] += 1
        hess = (
            m.evaluate_g77_v2_six_ring_gate(*vec_ij)
            - step_i
            - m.evaluate_g77_v2_six_ring_gate(*vec_j)
            + base
        )
        assert hess == 2
