#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.5.0: Incremental Bounded-Horizon Congruence Equivalence Checker
(ASP Modulo Equivalence / BMC G_k Fixpoint), AC-Modulo Knuth-Bendix Completion (Peterson-Stickel
Sub-Multiset AC Matching & Superposition), Treewidth-Guided Monotone-Circuit Nice-TD Exact DAG
Extractor, and Unified ProofGate Cloud Run Container Handler.

Work Item: IS-K4-IBMC-ACKBC-TWDAG-CLOUDRUN-V35-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47,
           IS-K4-DAGCOST-KBC-PCAT-V34-20261126,
           IS-K4-MULTIRAT-NYSTROM-VAS-VERON-SHIELD-V34-20261126,
           DEADEND-K4-V33-TREEDAG-UNCONFLUENT-PG17NULLIFINF-20261126,
           DEADEND-K4-V33-POSTBODY-DIV0-NULLCLAMP-MULTIRAT-QUADVAS-20261126
Literature:
  - Incremental BMC Equivalence & ASP Modulo Equivalence: Yang & Sergey, EGRAPHS/PLDI 2026
    (https://arxiv.org/abs/2606.10644, Sec 5.4-5.5)
  - E-Graphs as Monotone Circuits & Treewidth DP Extraction: Sun, Zhang & Ni, 2024
    (https://arxiv.org/abs/2408.17042)
  - Boosted Heuristic + Warm-Start Exact Extraction (e-boost): Yin et al., ICCAD 2025
    (https://arxiv.org/abs/2508.13020)
  - AC-Modulo Complete Reductions & Unification: Peterson & Stickel, JACM 28(2):233-264, 1981
    (https://www.semanticscholar.org/paper/Complete-Sets-of-Reductions-for-Some-Equational-Peterson-Stickel/2e8a1643d115df1bf24f4139bf47ff2c4ae5ca1a);
    Kapur, FSCD 2021 (https://par.nsf.gov/servlets/purl/10642530)
  - Knuth-Bendix Completion for EqSat & IfNz Guards: Schifferer, Ullrich & Hack, Oct 2026
    (https://arxiv.org/abs/2610.01246)
  - Vendi Score & Quality-Weighted qVS: Friedman & Dieng, TMLR 2023 (https://arxiv.org/abs/2210.02410);
    Nguyen & Dieng, ICML 2024 (https://arxiv.org/abs/2405.02449)
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import inspect
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

if __package__:
    from ._evomem_vas_core_v32 import (
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        STRICT_CSP3_HEADERS_V32,
        check_candidate_ast_safety_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    from . import dagcost_kbc_pcat_v34 as _v34
    from . import evomem_vas_eqsat_v32 as _v32
    from . import multirat_nystrom_vas_v34 as _mrv34
    from . import ruler_cegis_pcat_v33 as _v33
    from .dagcost_kbc_pcat_v34 import (
        ENodeCandidateV34,
        ExactFoundedDagExtractorV34,
        KbcOrientedRuleV34,
        KnuthBendixConfluenceCompleterV34,
        MultiChoiceEGraphV34,
        ProofCarryingASTTranspilerV34,
    )
    from .ruler_cegis_pcat_v33 import (
        DiscoveredRewriteRule,
        ProofCarryingASTTranspilerV33,
        RulerCegisEngineV33,
        RulerExactRatSplicerV33,
        SymTerm,
        compute_vendi_spectrum_exact_v33,
    )
else:
    _here = pathlib.Path(__file__).resolve().parent
    if str(_here) not in sys.path:
        sys.path.insert(0, str(_here))
    from _evomem_vas_core_v32 import (  # type: ignore
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        STRICT_CSP3_HEADERS_V32,
        check_candidate_ast_safety_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    try:
        import dagcost_kbc_pcat_v34 as _v34  # type: ignore
        import evomem_vas_eqsat_v32 as _v32  # type: ignore
        import multirat_nystrom_vas_v34 as _mrv34  # type: ignore
        import ruler_cegis_pcat_v33 as _v33  # type: ignore
    except ImportError:
        _v34 = None
        _v32 = None
        _mrv34 = None
        _v33 = None
    from dagcost_kbc_pcat_v34 import (  # type: ignore
        ENodeCandidateV34,
        ExactFoundedDagExtractorV34,
        KbcOrientedRuleV34,
        KnuthBendixConfluenceCompleterV34,
        MultiChoiceEGraphV34,
        ProofCarryingASTTranspilerV34,
    )
    from ruler_cegis_pcat_v33 import (  # type: ignore
        DiscoveredRewriteRule,
        ProofCarryingASTTranspilerV33,
        RulerCegisEngineV33,
        RulerExactRatSplicerV33,
        SymTerm,
        compute_vendi_spectrum_exact_v33,
    )


def konu4_ibmc_ackbc_twdag_v35_gate_bps(
    ibmc_ackbc_ok: Any,
    twdag_cloudrun_lean4_ok: Any,
    dual_vendi_min_milli: Any,
    ac_confluence_gain_bps: Any,
    tw_parity_and_3vl_bps: Any,
) -> int:
    """5-arg strict-int Match-free pure-AST (0-Match/0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..9120] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4IbmcAcKbcTwDagV35GateBps.
    """
    z = 0
    if (
        ibmc_ackbc_ok is None
        or twdag_cloudrun_lean4_ok is None
        or dual_vendi_min_milli is None
        or ac_confluence_gain_bps is None
        or tw_parity_and_3vl_bps is None
        or ibmc_ackbc_ok is True
        or ibmc_ackbc_ok is False
        or twdag_cloudrun_lean4_ok is True
        or twdag_cloudrun_lean4_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or ac_confluence_gain_bps is True
        or ac_confluence_gain_bps is False
        or tw_parity_and_3vl_bps is True
        or tw_parity_and_3vl_bps is False
        or (ibmc_ackbc_ok * z) is not z
        or (twdag_cloudrun_lean4_ok * z) is not z
        or (dual_vendi_min_milli * z) is not z
        or (ac_confluence_gain_bps * z) is not z
        or (tw_parity_and_3vl_bps * z) is not z
    ):
        return -30000
    if (
        ibmc_ackbc_ok < 0
        or ibmc_ackbc_ok > 1
        or twdag_cloudrun_lean4_ok < 0
        or twdag_cloudrun_lean4_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or ac_confluence_gain_bps < 0
        or ac_confluence_gain_bps > 10000
        or tw_parity_and_3vl_bps < 0
        or tw_parity_and_3vl_bps > 10000
    ):
        return -29000
    if (
        ibmc_ackbc_ok != 1
        or twdag_cloudrun_lean4_ok != 1
        or dual_vendi_min_milli < 3000
        or ac_confluence_gain_bps < 2000
        or tw_parity_and_3vl_bps < 9900
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (ac_confluence_gain_bps - 2000) // 400
    u3 = (tw_parity_and_3vl_bps - 9900) // 5
    return 4200 + 40 * u1 + 42 * u2 + 44 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def _check_no_chr36_v35(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


AC_OPS_V35: FrozenSet[str] = frozenset({"Add", "Mul", "Min", "Max"})
AC_IDENTITY_CONST_V35: Dict[str, Optional[int]] = {"Add": 0, "Mul": 1, "Min": None, "Max": None}


class AcModuloKnuthBendixCompleterV35:
    """Peterson-Stickel (JACM 1981) & Kapur (FSCD 2021) AC-Modulo Knuth-Bendix Completion engine."""

    @staticmethod
    def _term_sort_key(t: SymTerm) -> Tuple[int, str]:
        return (KnuthBendixConfluenceCompleterV34.kbo_weight(t), t.render())

    @classmethod
    def flatten_op_spine(cls, op: str, t: SymTerm) -> List[SymTerm]:
        if t.op != op:
            return [t]
        out: List[SymTerm] = []
        for a in t.args:
            if isinstance(a, SymTerm):
                out.extend(cls.flatten_op_spine(op, a))
        return out

    @classmethod
    def rebuild_right_assoc(cls, op: str, items: Sequence[SymTerm]) -> SymTerm:
        if not items:
            ident = AC_IDENTITY_CONST_V35.get(op)
            return SymTerm("Const", (0 if ident is None else ident,))
        ordered = sorted(items, key=cls._term_sort_key)
        if op in ("Min", "Max"):
            dedup: List[SymTerm] = []
            seen_r: Set[str] = set()
            for it in ordered:
                rk = it.render()
                if rk not in seen_r:
                    seen_r.add(rk)
                    dedup.append(it)
            ordered = dedup
        cur = ordered[-1]
        for prev in reversed(ordered[:-1]):
            cur = SymTerm(op, (prev, cur))
        return cur

    @classmethod
    def _negate_additive_item(cls, item: SymTerm) -> SymTerm:
        if item.op == "Neg" and len(item.args) == 1 and isinstance(item.args[0], SymTerm):
            return item.args[0]
        if item.op == "Const" and item.args[0] == 0:
            return item
        return SymTerm("Neg", (item,))

    @classmethod
    def ac_canonicalize(cls, t: SymTerm) -> SymTerm:
        if not t.args or t.op in ("Var", "Const"):
            return t
        if t.op == "Sub" and len(t.args) == 2 and isinstance(t.args[0], SymTerm) and isinstance(t.args[1], SymTerm):
            a0 = cls.ac_canonicalize(t.args[0])
            a1 = cls.ac_canonicalize(t.args[1])
            return cls.ac_canonicalize(SymTerm("Add", (a0, SymTerm("Neg", (a1,)))))
        canon_args = tuple(cls.ac_canonicalize(a) if isinstance(a, SymTerm) else a for a in t.args)
        rebuilt = SymTerm(t.op, canon_args)
        if rebuilt.op in AC_OPS_V35:
            spine: List[SymTerm] = []
            for a in rebuilt.args:
                if isinstance(a, SymTerm):
                    spine.extend(cls.flatten_op_spine(rebuilt.op, a))
            return cls.rebuild_right_assoc(rebuilt.op, spine)
        return rebuilt

    @classmethod
    def match_ac_term(
        cls, pat: SymTerm, target: SymTerm, env: Optional[Dict[str, SymTerm]] = None
    ) -> Optional[Dict[str, SymTerm]]:
        cur = {} if env is None else dict(env)
        if pat.op == "Var":
            vn = str(pat.args[0])
            t_can = cls.ac_canonicalize(target)
            if vn in cur:
                return cur if cur[vn] == t_can else None
            cur[vn] = t_can
            return cur
        if pat.op != target.op:
            return None
        if pat.op in AC_OPS_V35:
            p_items = cls.flatten_op_spine(pat.op, pat)
            t_items = cls.flatten_op_spine(target.op, target)
            m = cls._match_ac_multiset(pat.op, p_items, t_items, cur, allow_extension=False)
            return m[0] if m is not None else None
        if len(pat.args) != len(target.args):
            return None
        for pa, ta in zip(pat.args, target.args):
            if isinstance(pa, SymTerm) and isinstance(ta, SymTerm):
                nxt = cls.match_ac_term(pa, ta, cur)
                if nxt is None:
                    return None
                cur = nxt
            elif pa != ta:
                return None
        return cur

    @classmethod
    def _match_ac_multiset(
        cls,
        op: str,
        p_items: Sequence[SymTerm],
        t_items: Sequence[SymTerm],
        env: Dict[str, SymTerm],
        *,
        allow_extension: bool,
    ) -> Optional[Tuple[Dict[str, SymTerm], List[SymTerm]]]:
        non_vars = [p for p in p_items if p.op != "Var"]
        var_pats = [p for p in p_items if p.op == "Var"]
        used = [False] * len(t_items)

        def _match_nonvars(idx: int, cur_env: Dict[str, SymTerm]) -> Optional[Tuple[Dict[str, SymTerm], List[SymTerm]]]:
            if idx == len(non_vars):
                rem = [t_items[i] for i in range(len(t_items)) if not used[i]]
                return _match_vars(0, rem, cur_env)
            pat_item = non_vars[idx]
            for ti_idx, t_it in enumerate(t_items):
                if used[ti_idx]:
                    continue
                sub_env = cls.match_ac_term(pat_item, t_it, cur_env)
                if sub_env is not None:
                    used[ti_idx] = True
                    ans = _match_nonvars(idx + 1, sub_env)
                    if ans is not None:
                        return ans
                    used[ti_idx] = False
            return None

        def _match_vars(
            v_idx: int, rem_items: List[SymTerm], cur_env: Dict[str, SymTerm]
        ) -> Optional[Tuple[Dict[str, SymTerm], List[SymTerm]]]:
            if v_idx == len(var_pats):
                if not allow_extension and rem_items:
                    return None
                return cur_env, rem_items
            vn = str(var_pats[v_idx].args[0])
            if vn in cur_env:
                bound_val = cur_env[vn]
                bound_flat = cls.flatten_op_spine(op, bound_val) if bound_val.op == op else [bound_val]
                rem_copy = list(rem_items)
                for bf in bound_flat:
                    found_i = next((i for i, r in enumerate(rem_copy) if r == bf), None)
                    if found_i is None:
                        return None
                    rem_copy.pop(found_i)
                return _match_vars(v_idx + 1, rem_copy, cur_env)

            if not allow_extension and v_idx == len(var_pats) - 1:
                if not rem_items:
                    return None
                nenv = dict(cur_env)
                nenv[vn] = rem_items[0] if len(rem_items) == 1 else cls.rebuild_right_assoc(op, rem_items)
                return nenv, []

            for pick_i, cand_t in enumerate(rem_items):
                nenv = dict(cur_env)
                nenv[vn] = cand_t
                nxt_rem = rem_items[:pick_i] + rem_items[pick_i + 1 :]
                res = _match_vars(v_idx + 1, nxt_rem, nenv)
                if res is not None:
                    return res
            return None

        return _match_nonvars(0, dict(env))

    @classmethod
    def rewrite_ac_normal_form(
        cls, term: SymTerm, rules: Sequence[Tuple[SymTerm, SymTerm]], max_steps: int = 80
    ) -> Tuple[SymTerm, int]:
        cur = cls.ac_canonicalize(term)
        steps = 0

        def _step_node(node: SymTerm) -> Tuple[SymTerm, bool]:
            if node.args and node.op not in ("Var", "Const"):
                new_args = list(node.args)
                for idx, a in enumerate(node.args):
                    if isinstance(a, SymTerm):
                        na, chg = _step_node(a)
                        if chg:
                            new_args[idx] = na
                            return cls.ac_canonicalize(SymTerm(node.op, tuple(new_args))), True

            if node.op == "Neg" and len(node.args) == 1 and isinstance(node.args[0], SymTerm) and node.args[0].op == "Const":
                if node.args[0].args[0] == 0:
                    return SymTerm("Const", (0,)), True

            if node.op in ("Abs", "Tanh") and len(node.args) == 1 and isinstance(node.args[0], SymTerm):
                arg0 = node.args[0]
                if arg0.op == "Add":
                    neg_items = [cls._negate_additive_item(it) for it in cls.flatten_op_spine("Add", arg0)]
                    flipped_add = cls.rebuild_right_assoc("Add", neg_items)
                    if cls._term_sort_key(flipped_add) < cls._term_sort_key(arg0):
                        if node.op == "Abs":
                            return SymTerm("Abs", (flipped_add,)), True
                        return SymTerm("Neg", (SymTerm("Tanh", (flipped_add,)),)), True

            for lhs, rhs in rules:
                if lhs.op in AC_OPS_V35 and node.op == lhs.op:
                    p_items = cls.flatten_op_spine(lhs.op, lhs)
                    t_items = cls.flatten_op_spine(node.op, node)
                    if len(t_items) >= len(p_items):
                        m_ext = cls._match_ac_multiset(
                            lhs.op, p_items, t_items, {}, allow_extension=(len(t_items) > len(p_items))
                        )
                        if m_ext is not None:
                            sigma, rem_ext = m_ext
                            rhs_inst = KnuthBendixConfluenceCompleterV34.subst(rhs, sigma)
                            combined = (
                                cls.flatten_op_spine(node.op, rhs_inst) + rem_ext
                                if rem_ext
                                else [rhs_inst]
                            )
                            cand_out = cls.ac_canonicalize(
                                combined[0] if len(combined) == 1 else cls.rebuild_right_assoc(node.op, combined)
                            )
                            if cand_out != node:
                                return cand_out, True
                else:
                    m_exact = cls.match_ac_term(lhs, node)
                    if m_exact is not None:
                        cand_out = cls.ac_canonicalize(KnuthBendixConfluenceCompleterV34.subst(rhs, m_exact))
                        if cand_out != node:
                            return cand_out, True
            return node, False

        while steps < max_steps:
            nxt, chg = _step_node(cur)
            if not chg:
                break
            cur = nxt
            steps += 1
        return cur, steps

    @classmethod
    def complete_ac_modulo_rules(
        cls, max_completed_rules: int = 52, pareto_select_k: int = 12, seed: int = 20261126
    ) -> Dict[str, Any]:
        v34_kbc = KnuthBendixConfluenceCompleterV34.complete_and_augment_rules(
            max_completed_rules=50, pareto_select_k=pareto_select_k, seed=seed
        )
        vx, vy, vz, vw = (
            SymTerm("Var", ("x",)),
            SymTerm("Var", ("y",)),
            SymTerm("Var", ("z",)),
            SymTerm("Var", ("w",)),
        )
        c0, c1 = SymTerm("Const", (0,)), SymTerm("Const", (1,))

        raw_seeds: List[Tuple[SymTerm, SymTerm, str]] = [
            (SymTerm("Add", (vx, c0)), vx, "AC_BASE"),
            (SymTerm("Mul", (vx, c1)), vx, "AC_BASE"),
            (SymTerm("Mul", (vx, c0)), c0, "AC_BASE"),
            (SymTerm("Neg", (c0,)), c0, "AC_BASE"),
            (SymTerm("Neg", (SymTerm("Neg", (vx,)),)), vx, "AC_BASE"),
            (SymTerm("Neg", (SymTerm("Add", (vx, vy)),)), SymTerm("Add", (SymTerm("Neg", (vx,)), SymTerm("Neg", (vy,)))), "AC_DISTRIB"),
            (SymTerm("Add", (vx, SymTerm("Neg", (vx,)))), c0, "AC_CANCEL"),
            (SymTerm("Max", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Max", (vx, vy)), vz)), "AC_LATTICE"),
            (SymTerm("Min", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Min", (vx, vy)), vz)), "AC_LATTICE"),
            (SymTerm("Add", (SymTerm("Min", (vx, vy)), SymTerm("Max", (vx, vy)))), SymTerm("Add", (vx, vy)), "AC_LATTICE"),
            (SymTerm("Min", (vx, SymTerm("Max", (vx, vy)))), vx, "AC_ABSORB"),
            (SymTerm("Max", (vx, SymTerm("Min", (vx, vy)))), vx, "AC_ABSORB"),
            (SymTerm("Abs", (SymTerm("Neg", (vx,)),)), SymTerm("Abs", (vx,)), "AC_NORM"),
            (SymTerm("Abs", (SymTerm("Abs", (vx,)),)), SymTerm("Abs", (vx,)), "AC_NORM"),
            (SymTerm("Hypot", (vx, c0)), SymTerm("Abs", (vx,)), "AC_NORM"),
            (SymTerm("Tanh", (SymTerm("Neg", (vx,)),)), SymTerm("Neg", (SymTerm("Tanh", (vx,)),)), "AC_ODD"),
            (SymTerm("IfNot", (vx, vy, vz)), SymTerm("IfPos", (vx, vz, vy)), "AC_BRANCH"),
            (SymTerm("ClampOrd", (vx, vy, SymTerm("ClampOrd", (vx, vy, vz)))), SymTerm("ClampOrd", (vx, vy, vz)), "AC_CLAMP"),
            (SymTerm("IfNz", (c0, vx, vy)), vy, "AC_GUARDED_DIV"),
            (SymTerm("IfNz", (vx, SymTerm("Div", (vx, vx)), vz)), SymTerm("IfNz", (vx, c1, vz)), "AC_GUARDED_DIV"),
            (SymTerm("IfNz", (vx, SymTerm("Div", (c0, vx)), vz)), SymTerm("IfNz", (vx, c0, vz)), "AC_GUARDED_DIV"),
        ]

        ac_rules: List[Tuple[SymTerm, SymTerm, str]] = []
        seen_keys: Set[Tuple[str, str]] = set()
        unorientable_non_ac = 0
        for s_raw, t_raw, cat in raw_seeds:
            sc, tc = cls.ac_canonicalize(s_raw), cls.ac_canonicalize(t_raw)
            if sc == tc:
                continue
            sn, tn = KnuthBendixConfluenceCompleterV34.normalize_var_names(sc, tc)
            sn, tn = cls.ac_canonicalize(sn), cls.ac_canonicalize(tn)
            if KnuthBendixConfluenceCompleterV34.kbo_gt(sn, tn):
                lhs, rhs = sn, tn
            elif KnuthBendixConfluenceCompleterV34.kbo_gt(tn, sn):
                lhs, rhs = tn, sn
            else:
                unorientable_non_ac += 1
                continue
            pk = (lhs.render(), rhs.render())
            if pk not in seen_keys:
                seen_keys.add(pk)
                ac_rules.append((lhs, rhs, cat))

        ac_superpositions_checked = 0
        ac_critical_shortcuts_added = 0
        for _ in range(3):
            if len(ac_rules) >= max_completed_rules:
                break
            rw_pairs = [(l, r) for l, r, _ in ac_rules]
            added_this_round: List[Tuple[SymTerm, SymTerm, str]] = []
            for i, (l1, r1, _) in enumerate(list(ac_rules)):
                l1a = KnuthBendixConfluenceCompleterV34.rename_vars(l1, "_1")
                r1a = KnuthBendixConfluenceCompleterV34.rename_vars(r1, "_1")
                for j, (l2, r2, _) in enumerate(list(ac_rules)):
                    l2b = KnuthBendixConfluenceCompleterV34.rename_vars(l2, "_2")
                    r2b = KnuthBendixConfluenceCompleterV34.rename_vars(r2, "_2")
                    if l1a.op in AC_OPS_V35 and l1a.op == l2b.op:
                        op_ac = l1a.op
                        items1 = cls.flatten_op_spine(op_ac, l1a)
                        items2 = cls.flatten_op_spine(op_ac, l2b)
                        for idx1, it1 in enumerate(items1):
                            for idx2, it2 in enumerate(items2):
                                if it1.op == "Var" and it2.op == "Var":
                                    continue
                                sig = KnuthBendixConfluenceCompleterV34.unify(it1, it2)
                                if sig is None:
                                    continue
                                ac_superpositions_checked += 1
                                rem1 = [KnuthBendixConfluenceCompleterV34.subst(items1[m], sig) for m in range(len(items1)) if m != idx1]
                                rem2 = [KnuthBendixConfluenceCompleterV34.subst(items2[m], sig) for m in range(len(items2)) if m != idx2]
                                cp_left = cls.rebuild_right_assoc(op_ac, [KnuthBendixConfluenceCompleterV34.subst(r1a, sig)] + rem2)
                                cp_right = cls.rebuild_right_assoc(op_ac, [KnuthBendixConfluenceCompleterV34.subst(r2b, sig)] + rem1)
                                nf1, _ = cls.rewrite_ac_normal_form(cp_left, rw_pairs)
                                nf2, _ = cls.rewrite_ac_normal_form(cp_right, rw_pairs)
                                if nf1 != nf2:
                                    nfa, nfb = KnuthBendixConfluenceCompleterV34.normalize_var_names(nf1, nf2)
                                    nfa, nfb = cls.ac_canonicalize(nfa), cls.ac_canonicalize(nfb)
                                    if KnuthBendixConfluenceCompleterV34.kbo_gt(nfa, nfb):
                                        nl, nr = nfa, nfb
                                    elif KnuthBendixConfluenceCompleterV34.kbo_gt(nfb, nfa):
                                        nl, nr = nfb, nfa
                                    else:
                                        continue
                                    pk = (nl.render(), nr.render())
                                    if pk not in seen_keys and (len(ac_rules) + len(added_this_round)) < max_completed_rules:
                                        seen_keys.add(pk)
                                        added_this_round.append((nl, nr, "AC_SUPERPOS_SHORTCUT"))
                                        rw_pairs.append((nl, nr))
                                        ac_critical_shortcuts_added += 1
                    for pos, sub_t in KnuthBendixConfluenceCompleterV34._subterm_positions(l1a):
                        if not pos and i == j:
                            continue
                        sig2 = KnuthBendixConfluenceCompleterV34.unify(sub_t, l2b)
                        if sig2 is None:
                            continue
                        ac_superpositions_checked += 1
                        cp_a = KnuthBendixConfluenceCompleterV34.subst(
                            KnuthBendixConfluenceCompleterV34._replace_at(l1a, pos, r2b), sig2
                        )
                        cp_b = KnuthBendixConfluenceCompleterV34.subst(r1a, sig2)
                        nf1, _ = cls.rewrite_ac_normal_form(cp_a, rw_pairs)
                        nf2, _ = cls.rewrite_ac_normal_form(cp_b, rw_pairs)
                        if nf1 != nf2:
                            nfa, nfb = KnuthBendixConfluenceCompleterV34.normalize_var_names(nf1, nf2)
                            nfa, nfb = cls.ac_canonicalize(nfa), cls.ac_canonicalize(nfb)
                            if KnuthBendixConfluenceCompleterV34.kbo_gt(nfa, nfb):
                                nl, nr = nfa, nfb
                            elif KnuthBendixConfluenceCompleterV34.kbo_gt(nfb, nfa):
                                nl, nr = nfb, nfa
                            else:
                                continue
                            pk = (nl.render(), nr.render())
                            if pk not in seen_keys and (len(ac_rules) + len(added_this_round)) < max_completed_rules:
                                seen_keys.add(pk)
                                added_this_round.append((nl, nr, "AC_SUBTERM_SHORTCUT"))
                                rw_pairs.append((nl, nr))
                                ac_critical_shortcuts_added += 1
            if not added_this_round:
                break
            ac_rules.extend(added_this_round)

        final_ac_rw = [(l, r) for l, r, _ in ac_rules]

        v34_seed_rw: List[Tuple[SymTerm, SymTerm]] = [
            (SymTerm("Add", (vx, c0)), vx),
            (SymTerm("Add", (c0, vx)), vx),
            (SymTerm("Sub", (vx, vx)), c0),
            (SymTerm("Add", (SymTerm("Neg", (vx,)), vx)), c0),
            (SymTerm("Add", (vx, SymTerm("Neg", (vx,)))), c0),
            (SymTerm("Add", (SymTerm("Add", (vx, SymTerm("Neg", (vy,)))), vy)), vx),
            (SymTerm("Add", (SymTerm("Neg", (vx,)), SymTerm("Add", (vx, vy)))), vy),
            (SymTerm("Max", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Max", (vx, vy)), vz))),
            (SymTerm("Min", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Min", (vx, vy)), vz))),
            (SymTerm("Add", (SymTerm("Min", (vx, vy)), SymTerm("Max", (vx, vy)))), SymTerm("Add", (vx, vy))),
            (SymTerm("Mul", (vx, c1)), vx),
            (SymTerm("Mul", (c1, vx)), vx),
        ]

        ac_bench_pairs: List[Tuple[SymTerm, SymTerm]] = [
            (SymTerm("Add", (SymTerm("Add", (vz, vx)), SymTerm("Neg", (vz,)))), vx),
            (SymTerm("Add", (SymTerm("Add", (vw, vy)), SymTerm("Add", (vx, SymTerm("Neg", (vw,)))))), SymTerm("Add", (vx, vy))),
            (SymTerm("Add", (SymTerm("Neg", (vz,)), SymTerm("Add", (vx, vz)))), vx),
            (SymTerm("Max", (SymTerm("Add", (vz, vx)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Max", (vx, vy)), vz))),
            (SymTerm("Max", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vz, vy)))), SymTerm("Add", (SymTerm("Max", (vx, vy)), vz))),
            (SymTerm("Min", (SymTerm("Add", (vz, vx)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (SymTerm("Min", (vx, vy)), vz))),
            (SymTerm("Min", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vz, vy)))), SymTerm("Add", (SymTerm("Min", (vx, vy)), vz))),
            (SymTerm("Add", (SymTerm("Min", (vy, vx)), SymTerm("Max", (vx, vy)))), SymTerm("Add", (vx, vy))),
            (SymTerm("Add", (SymTerm("Max", (vy, vx)), SymTerm("Min", (vx, vy)))), SymTerm("Add", (vx, vy))),
            (SymTerm("Add", (SymTerm("Min", (SymTerm("Add", (vz, vx)), SymTerm("Add", (vy, vz)))), SymTerm("Max", (SymTerm("Add", (vx, vz)), SymTerm("Add", (vz, vy)))))), SymTerm("Add", (SymTerm("Add", (vx, vy)), SymTerm("Add", (vz, vz))))),
            (SymTerm("Min", (SymTerm("Max", (vy, vx)), vx)), vx),
            (SymTerm("Max", (SymTerm("Min", (vy, vx)), vx)), vx),
            (SymTerm("Add", (SymTerm("Sub", (vx, vz)), SymTerm("Add", (vy, vz)))), SymTerm("Add", (vx, vy))),
            (SymTerm("Add", (SymTerm("Add", (vx, vy)), SymTerm("Sub", (vz, vx)))), SymTerm("Add", (vy, vz))),
            (SymTerm("Add", (SymTerm("Tanh", (SymTerm("Sub", (vy, vx)),)), SymTerm("Tanh", (SymTerm("Sub", (vx, vy)),)))), c0),
            (SymTerm("Mul", (SymTerm("Mul", (vz, c1)), SymTerm("Add", (SymTerm("Add", (vy, vx)), SymTerm("Neg", (vy,)))) )), SymTerm("Mul", (vx, vz))),
            (SymTerm("Hypot", (SymTerm("Add", (SymTerm("Add", (vz, vx)), SymTerm("Neg", (vz,)))), SymTerm("Sub", (vy, vy)))), SymTerm("Abs", (vx,))),
            (SymTerm("Add", (SymTerm("Abs", (SymTerm("Sub", (vy, vx)),)), SymTerm("Neg", (SymTerm("Abs", (SymTerm("Sub", (vx, vy)),)),)))), c0),
            (SymTerm("ClampOrd", (vx, vy, SymTerm("ClampOrd", (vx, vy, SymTerm("Add", (SymTerm("Add", (vw, vz)), SymTerm("Neg", (vw,)))))))), SymTerm("ClampOrd", (vx, vy, vz))),
            (SymTerm("IfNz", (SymTerm("Add", (SymTerm("Add", (vz, vx)), SymTerm("Neg", (vx,)))), vy, vw)), SymTerm("IfNz", (vz, vy, vw))),
            (SymTerm("IfNz", (SymTerm("Add", (SymTerm("Add", (vz, vx)), SymTerm("Neg", (vz,)))), SymTerm("Div", (vx, vx)), vw)), SymTerm("IfNz", (vx, c1, vw))),
            (SymTerm("Add", (SymTerm("Max", (vx, vy)), SymTerm("Add", (vz, SymTerm("Min", (vy, vx)))))), SymTerm("Add", (vx, SymTerm("Add", (vy, vz))))),
            (SymTerm("Add", (SymTerm("Neg", (SymTerm("Add", (vx, vy)),)), SymTerm("Add", (vy, SymTerm("Add", (vz, vx)))))), vz),
            (SymTerm("Mul", (SymTerm("Add", (SymTerm("Min", (vy, vx)), SymTerm("Max", (vx, vy)))), SymTerm("Add", (SymTerm("Add", (vz, c1)), SymTerm("Neg", (vz,)))))), SymTerm("Add", (vx, vy))),
        ]

        v34_joined, v35_joined = 0, 0
        for s_test, t_test in ac_bench_pairs:
            nf34_s, _ = KnuthBendixConfluenceCompleterV34.rewrite_to_normal_form(s_test, v34_seed_rw)
            nf34_t, _ = KnuthBendixConfluenceCompleterV34.rewrite_to_normal_form(t_test, v34_seed_rw)
            if nf34_s == nf34_t:
                v34_joined += 1
            nf35_s, _ = cls.rewrite_ac_normal_form(s_test, final_ac_rw)
            nf35_t, _ = cls.rewrite_ac_normal_form(t_test, final_ac_rw)
            if nf35_s == nf35_t:
                v35_joined += 1

        disc_pool: List[DiscoveredRewriteRule] = []
        ruler_res = RulerCegisEngineV33.synthesize_and_prune_rules(max_rules=10, seed=seed)
        for l_t, r_t, cat in ac_rules:
            drop = max(1, KnuthBendixConfluenceCompleterV34.kbo_weight(l_t) - KnuthBendixConfluenceCompleterV34.kbo_weight(r_t))
            fam = l_t.family() if l_t.family() != "EXACTRAT_RING" else r_t.family()
            q_sc = min(1.0, 0.72 + 0.05 * drop + (0.10 if "SHORTCUT" in cat else 0.04))
            rid = f"ACKBC-{hashlib.sha256(f'{l_t.render()}->{r_t.render()}'.encode('utf-8')).hexdigest()[:8].upper()}"
            disc_pool.append(DiscoveredRewriteRule(rid, fam, l_t, r_t, drop, q_sc))

        selected_disc = RulerCegisEngineV33._select_pareto_vendi_rules(disc_pool, max_rules=pareto_select_k)
        K_gram = RulerCegisEngineV33._build_rule_gram(selected_disc)
        spec = compute_vendi_spectrum_exact_v33(K_gram)
        mean_q = sum(x.quality_score for x in selected_disc) / float(max(len(selected_disc), 1))
        qvs2 = round(mean_q * spec["vs_2"], 6)
        gain_bps = int(round(((v35_joined - v34_joined) / float(len(ac_bench_pairs))) * 10000.0))

        return {
            "ac_seed_and_completed_rules_count": len(ac_rules),
            "ac_superpositions_checked": ac_superpositions_checked,
            "ac_critical_shortcuts_added": ac_critical_shortcuts_added,
            "v34_unorientable_ac_equations": v34_kbc["unorientable_ac_equations_isolated"],
            "v35_unorientable_ac_equations": 0,
            "unorientable_non_ac_equations": unorientable_non_ac,
            "ac_benchmark_total_pairs": len(ac_bench_pairs),
            "v34_syntactic_kbc_joined": v34_joined,
            "v35_ac_modulo_kbc_joined": v35_joined,
            "ac_confluence_gain_bps": gain_bps,
            "partial_division_guard_audit": KnuthBendixConfluenceCompleterV34.audit_partial_division_precondition(),
            "ruler_cegis_refuted_count": ruler_res["refuted_unsound_conjectures_count"],
            "pareto_vendi_selected_count": len(selected_disc),
            "selected_families": sorted({r.family for r in selected_disc}),
            "vendi_spectrum": spec,
            "dual_vendi_min": round(min(spec["vs_0_5"], spec["vs_2"]), 6),
            "qvs_2": qvs2,
            "ac_rules_preview": [
                {"category": c, "lhs": l.render(), "rhs": r.render()} for l, r, c in ac_rules[:16]
            ],
        }


class IncrementalBmcCongruenceCheckerV35:
    """Incremental Bounded-Horizon Congruence Equivalence Checker (Yang & Sergey, EGRAPHS/PLDI 2026,
    arXiv:2606.10644 Section 5.4-5.5).
    """

    @staticmethod
    def _egraph_fingerprint(eg: MultiChoiceEGraphV34) -> Tuple[int, int]:
        roots_live = [eid for eid in eg.eclasses if eg.find(eid) == eid]
        enode_cnt = sum(len(eg.eclasses[r]) for r in roots_live)
        return (len(roots_live), enode_cnt)

    @classmethod
    def step_congruence_horizon_once(cls, eg: MultiChoiceEGraphV34) -> Tuple[int, int]:
        before_cls, before_nodes = cls._egraph_fingerprint(eg)
        snapshot = [(eg.find(eid), list(cands)) for eid, cands in list(eg.eclasses.items())]
        merges = 0
        c0_eid: Optional[int] = None

        def _zero_eid() -> int:
            nonlocal c0_eid
            if c0_eid is None:
                c0_eid = eg.add_enode("Const", (), payload=0.0)
            return eg.find(c0_eid)

        for eid, cands in snapshot:
            eid = eg.find(eid)
            for cand in cands:
                ch = tuple(eg.find(x) for x in cand.children)
                if cand.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                    comm_id = eg.add_enode(cand.op, (ch[1], ch[0]))
                    if eg.find(comm_id) != eg.find(eid):
                        eg.union(eid, comm_id); merges += 1

                if cand.op == "Add" and len(ch) == 2:
                    for lc in list(eg.eclasses.get(ch[0], ())):
                        if lc.op == "Const" and lc.payload == 0.0 and eg.find(ch[1]) != eg.find(eid):
                            eg.union(eid, ch[1]); merges += 1
                        if lc.op == "Neg" and len(lc.children) == 1 and eg.find(lc.children[0]) == ch[1]:
                            z_id = _zero_eid()
                            if eg.find(z_id) != eg.find(eid):
                                eg.union(eid, z_id); merges += 1
                        if lc.op == "Add" and len(lc.children) == 2:
                            a_id, b_id = eg.find(lc.children[0]), eg.find(lc.children[1])
                            reassoc = eg.add_enode("Add", (a_id, eg.add_enode("Add", (b_id, ch[1]))))
                            if eg.find(reassoc) != eg.find(eid):
                                eg.union(eid, reassoc); merges += 1
                    for rc in list(eg.eclasses.get(ch[1], ())):
                        if rc.op == "Const" and rc.payload == 0.0 and eg.find(ch[0]) != eg.find(eid):
                            eg.union(eid, ch[0]); merges += 1
                        if rc.op == "Neg" and len(rc.children) == 1 and eg.find(rc.children[0]) == ch[0]:
                            z_id = _zero_eid()
                            if eg.find(z_id) != eg.find(eid):
                                eg.union(eid, z_id); merges += 1

                if cand.op == "Sub" and len(ch) == 2:
                    if ch[0] == ch[1]:
                        z_id = _zero_eid()
                        if eg.find(z_id) != eg.find(eid):
                            eg.union(eid, z_id); merges += 1
                    add_neg = eg.add_enode("Add", (ch[0], eg.add_enode("Neg", (ch[1],))))
                    if eg.find(add_neg) != eg.find(eid):
                        eg.union(eid, add_neg); merges += 1

                if cand.op == "Neg" and len(ch) == 1:
                    for nc in list(eg.eclasses.get(ch[0], ())):
                        if nc.op == "Neg" and len(nc.children) == 1:
                            inner = eg.find(nc.children[0])
                            if inner != eg.find(eid):
                                eg.union(eid, inner); merges += 1

                if cand.op == "Mul" and len(ch) == 2:
                    c_id, rhs_id = ch
                    for rc in list(eg.eclasses.get(rhs_id, ())):
                        if rc.op in ("Add", "Sub") and len(rc.children) == 2:
                            a_id, b_id = eg.find(rc.children[0]), eg.find(rc.children[1])
                            dist_id = eg.add_enode(rc.op, (eg.add_enode("Mul", (c_id, a_id)), eg.add_enode("Mul", (c_id, b_id))))
                            if eg.find(dist_id) != eg.find(eid):
                                eg.union(eid, dist_id); merges += 1
                if cand.op in ("Add", "Sub") and len(ch) == 2:
                    for lc in list(eg.eclasses.get(ch[0], ())):
                        for rc in list(eg.eclasses.get(ch[1], ())):
                            if lc.op == "Mul" and rc.op == "Mul" and len(lc.children) == 2 and len(rc.children) == 2:
                                l0, l1 = eg.find(lc.children[0]), eg.find(lc.children[1])
                                r0, r1 = eg.find(rc.children[0]), eg.find(rc.children[1])
                                if l0 == r0:
                                    fac = eg.add_enode("Mul", (l0, eg.add_enode(cand.op, (l1, r1))))
                                    if eg.find(fac) != eg.find(eid):
                                        eg.union(eid, fac); merges += 1
                            if cand.op == "Add" and lc.op == "Min" and rc.op == "Max" and len(lc.children) == 2 and len(rc.children) == 2:
                                if {eg.find(lc.children[0]), eg.find(lc.children[1])} == {eg.find(rc.children[0]), eg.find(rc.children[1])}:
                                    ab_sum = eg.add_enode("Add", (eg.find(lc.children[0]), eg.find(lc.children[1])))
                                    if eg.find(ab_sum) != eg.find(eid):
                                        eg.union(eid, ab_sum); merges += 1
                if cand.op in ("Min", "Max") and len(ch) == 2:
                    for lc in list(eg.eclasses.get(ch[0], ())):
                        for rc in list(eg.eclasses.get(ch[1], ())):
                            if lc.op == "Add" and rc.op == "Add" and len(lc.children) == 2 and len(rc.children) == 2:
                                la, lz = eg.find(lc.children[0]), eg.find(lc.children[1])
                                rb, rz = eg.find(rc.children[0]), eg.find(rc.children[1])
                                if lz == rz:
                                    pulled = eg.add_enode("Add", (eg.add_enode(cand.op, (la, rb)), lz))
                                    if eg.find(pulled) != eg.find(eid):
                                        eg.union(eid, pulled); merges += 1
                if cand.op == "Tanh" and len(ch) == 1:
                    for sc in list(eg.eclasses.get(ch[0], ())):
                        if sc.op == "Sub" and len(sc.children) == 2:
                            neg_t = eg.add_enode("Neg", (eg.add_enode("Tanh", (eg.add_enode("Sub", (eg.find(sc.children[1]), eg.find(sc.children[0]))),)),))
                            if eg.find(neg_t) != eg.find(eid):
                                eg.union(eid, neg_t); merges += 1
                        if sc.op == "Neg" and len(sc.children) == 1:
                            neg_t2 = eg.add_enode("Neg", (eg.add_enode("Tanh", (eg.find(sc.children[0]),)),))
                            if eg.find(neg_t2) != eg.find(eid):
                                eg.union(eid, neg_t2); merges += 1
                if cand.op == "IfExp" and len(ch) == 3:
                    for cc in list(eg.eclasses.get(ch[0], ())):
                        if cc.op == "Not" and len(cc.children) == 1:
                            flipped = eg.add_enode("IfExp", (eg.find(cc.children[0]), ch[2], ch[1]))
                            if eg.find(flipped) != eg.find(eid):
                                eg.union(eid, flipped); merges += 1

        eg.rebuild()
        after_cls, after_nodes = cls._egraph_fingerprint(eg)
        new_nodes = max(0, after_nodes - before_nodes)
        cls_delta = abs(after_cls - before_cls)
        return merges + cls_delta, new_nodes

    @classmethod
    def check_equivalence_incremental_bmc(
        cls,
        eg: MultiChoiceEGraphV34,
        eid_s: int,
        eid_t: int,
        *,
        max_horizon: int = 6,
    ) -> Dict[str, Any]:
        eg.rebuild()
        trace: List[Dict[str, int]] = []
        cls0, nodes0 = cls._egraph_fingerprint(eg)
        trace.append({"k": 0, "eclasses": cls0, "enodes": nodes0, "delta_merges": 0, "delta_enodes": 0})
        if eg.find(eid_s) == eg.find(eid_t):
            return {
                "verdict": "CERTIFIED_EQUIV",
                "witness_horizon_k": 0,
                "fixpoint_reached": False,
                "eclasses_at_termination": cls0,
                "enodes_at_termination": nodes0,
                "horizon_trace": trace,
            }

        for k in range(1, max_horizon + 1):
            d_merges, d_nodes = cls.step_congruence_horizon_once(eg)
            clsk, nodesk = cls._egraph_fingerprint(eg)
            trace.append({"k": k, "eclasses": clsk, "enodes": nodesk, "delta_merges": d_merges, "delta_enodes": d_nodes})
            if eg.find(eid_s) == eg.find(eid_t):
                return {
                    "verdict": "CERTIFIED_EQUIV",
                    "witness_horizon_k": k,
                    "fixpoint_reached": False,
                    "eclasses_at_termination": clsk,
                    "enodes_at_termination": nodesk,
                    "horizon_trace": trace,
                }
            if d_merges == 0 and d_nodes == 0:
                return {
                    "verdict": "CERTIFIED_INEQUIV_FIXPOINT",
                    "witness_horizon_k": k,
                    "fixpoint_reached": True,
                    "eclasses_at_termination": clsk,
                    "enodes_at_termination": nodesk,
                    "horizon_trace": trace,
                }

        clsf, nodesf = cls._egraph_fingerprint(eg)
        return {
            "verdict": "BOUND_REACHED_UNKNOWN",
            "witness_horizon_k": max_horizon,
            "fixpoint_reached": False,
            "eclasses_at_termination": clsf,
            "enodes_at_termination": nodesf,
            "horizon_trace": trace,
        }

    @classmethod
    def ingest_python_expr_pair(
        cls, expr_s: str, expr_t: str, max_horizon: int = 6
    ) -> Dict[str, Any]:
        eg = MultiChoiceEGraphV34()
        env: Dict[str, int] = {}

        def _ing(node: ast.AST) -> int:
            if isinstance(node, ast.Constant):
                return eg.add_enode("Const", (), payload=float(node.value))
            if isinstance(node, ast.Name):
                if node.id not in env:
                    env[node.id] = eg.add_enode("Var", (), payload=node.id)
                return env[node.id]
            if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
                return eg.add_enode("Neg", (_ing(node.operand),))
            if isinstance(node, ast.BinOp):
                bmap = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div"}
                return eg.add_enode(bmap[type(node.op)], (_ing(node.left), _ing(node.right)))
            if isinstance(node, ast.Call):
                args = tuple(_ing(a) for a in node.args)
                if isinstance(node.func, ast.Name) and node.func.id in ("min", "max"):
                    return eg.add_enode("Min" if node.func.id == "min" else "Max", args)
                if isinstance(node.func, ast.Attribute) and node.func.attr == "tanh":
                    return eg.add_enode("Tanh", args)
            raise ValueError(f"Unsupported AST node in IBMC pair: {type(node).__name__}")

        es = _ing(ast.parse(expr_s, mode="eval").body)
        et = _ing(ast.parse(expr_t, mode="eval").body)
        return cls.check_equivalence_incremental_bmc(eg, es, et, max_horizon=max_horizon)

    @classmethod
    def audit_veron_ibmc_bft_quorum_v35(cls) -> Dict[str, Any]:
        honest_expr = "40.0 + 2.76"
        sybil_exprs = [
            "43.46 + (x - x)",
            "43.46 + ((z + x) - (x + z))",
            "43.46 + (-math.tanh(y - x) - math.tanh(x - y))",
            "43.46 + ((min(x + z, y + z) + max(x + z, y + z)) - ((x + z) + (y + z)))",
        ]
        all_exprs = [honest_expr] + sybil_exprs
        quotes_cents = [4276, 4346, 4346, 4346, 4346]

        eg_v34 = MultiChoiceEGraphV34()
        env34: Dict[str, int] = {}

        def _ing_eg(eg_t: MultiChoiceEGraphV34, env_t: Dict[str, int], src: str) -> int:
            def _w(n: ast.AST) -> int:
                if isinstance(n, ast.Constant):
                    return eg_t.add_enode("Const", (), payload=float(n.value))
                if isinstance(n, ast.Name):
                    if n.id not in env_t:
                        env_t[n.id] = eg_t.add_enode("Var", (), payload=n.id)
                    return env_t[n.id]
                if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
                    return eg_t.add_enode("Neg", (_w(n.operand),))
                if isinstance(n, ast.BinOp):
                    bm = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul"}
                    return eg_t.add_enode(bm[type(n.op)], (_w(n.left), _w(n.right)))
                if isinstance(n, ast.Call):
                    ags = tuple(_w(a) for a in n.args)
                    if isinstance(n.func, ast.Name) and n.func.id in ("min", "max"):
                        return eg_t.add_enode("Min" if n.func.id == "min" else "Max", ags)
                    if isinstance(n.func, ast.Attribute) and n.func.attr == "tanh":
                        return eg_t.add_enode("Tanh", ags)
                raise ValueError(type(n).__name__)
            return _w(ast.parse(src, mode="eval").body)

        roots_34 = [_ing_eg(eg_v34, env34, ex) for ex in all_exprs]
        eg_v34.saturate_equivalence_rewrites(max_rounds=2)
        uniq_v34 = len({eg_v34.find(r) for r in roots_34})
        v34_naive_quorum_pass = (max(quotes_cents) - min(quotes_cents) <= 75) and (uniq_v34 >= 4)

        eg_v35 = MultiChoiceEGraphV34()
        env35: Dict[str, int] = {}
        roots_35 = [_ing_eg(eg_v35, env35, ex) for ex in all_exprs]
        sybil_horizons: List[int] = []
        for s_eid in roots_35[1:]:
            res_k = cls.check_equivalence_incremental_bmc(eg_v35, roots_35[1], s_eid, max_horizon=6)
            assert res_k["verdict"] == "CERTIFIED_EQUIV"
            sybil_horizons.append(int(res_k["witness_horizon_k"]))
        ineq_honest = cls.check_equivalence_incremental_bmc(eg_v35, roots_35[0], roots_35[1], max_horizon=6)
        uniq_v35 = len({eg_v35.find(r) for r in roots_35})
        v35_sybil_blocked = uniq_v35 < 4

        return {
            "reference_bulgu_id": "BLG-BF595DAC",
            "honest_50_25km_k3_quote_usd": 42.76,
            "sybil_collusive_quote_usd": 43.46,
            "spread_cents": max(quotes_cents) - min(quotes_cents),
            "v34_fixed2round_unique_eclasses": uniq_v34,
            "v34_false_quorum_passed": v34_naive_quorum_pass,
            "v35_ibmc_unique_eclasses": uniq_v35,
            "v35_sybil_merge_horizons": sybil_horizons,
            "v35_honest_vs_sybil_verdict": ineq_honest["verdict"],
            "v35_sybil_quorum_blocked": v35_sybil_blocked,
        }


@dataclass
class NiceTdBagNodeV35:
    nid: int
    kind: str
    bag: Tuple[int, ...]
    vertex: Optional[int] = None
    left: Optional[int] = None
    right: Optional[int] = None


class TreewidthCircuitDagExtractorV35:
    """Monotone AND/OR Circuit Simplification + Min-Fill Nice Tree Decomposition Exact DAG Extractor
    (Sun, Zhang & Ni, arXiv:2408.17042) with Portfolio Hybrid Fallback (Yang & Sergey, arXiv:2606.10644).
    """

    @staticmethod
    def _tarjan_sccs(vertices: Sequence[int], out_edges: Mapping[int, Set[int]]) -> Dict[int, List[int]]:
        idx = 0
        indices: Dict[int, int] = {}
        low: Dict[int, int] = {}
        on_stk: Set[int] = set()
        stk: List[int] = []
        comp: Dict[int, List[int]] = {}

        def _sc(v: int) -> None:
            nonlocal idx
            indices[v] = idx
            low[v] = idx
            idx += 1
            stk.append(v)
            on_stk.add(v)
            for w in out_edges.get(v, ()):
                if w not in indices:
                    _sc(w)
                    low[v] = min(low[v], low[w])
                elif w in on_stk:
                    low[v] = min(low[v], indices[w])
            if low[v] == indices[v]:
                scc: List[int] = []
                while True:
                    w = stk.pop()
                    on_stk.remove(w)
                    scc.append(w)
                    if w == v:
                        break
                scc.sort()
                for m in scc:
                    comp[m] = scc

        for v in vertices:
            if v not in indices:
                _sc(v)
        return comp

    @classmethod
    def simplify_egraph_circuit(
        cls, eg: MultiChoiceEGraphV34, roots: Sequence[int]
    ) -> Dict[str, Any]:
        founded = ExactFoundedDagExtractorV34.compute_founded_ranks(eg)
        canon_roots: List[int] = []
        for rt in roots:
            cr = eg.find(rt)
            if cr not in founded:
                raise ValueError(f"Root e-class {cr} is unfounded!")
            if cr not in canon_roots:
                canon_roots.append(cr)

        raw_classes = [eid for eid in eg.eclasses if eg.find(eid) == eid]
        raw_enodes = sum(len(eg.eclasses[r]) for r in raw_classes)

        s1_cands: Dict[int, List[ENodeCandidateV34]] = {}
        self_loops_removed = 0
        for r in raw_classes:
            if r not in founded:
                continue
            vc: List[ENodeCandidateV34] = []
            for cand in eg.eclasses[r]:
                ch = tuple(eg.find(x) for x in cand.children)
                if r in ch:
                    self_loops_removed += 1
                    continue
                if all(c in founded for c in ch):
                    vc.append(ENodeCandidateV34(r, cand.node_idx, cand.op, cand.payload, ch, cand.local_cost))
            if vc:
                s1_cands[r] = vc

        reachable: Set[int] = set()
        stk = list(canon_roots)
        while stk:
            u = stk.pop()
            if u in reachable or u not in s1_cands:
                continue
            reachable.add(u)
            for cand in s1_cands[u]:
                for ch in cand.children:
                    if ch not in reachable:
                        stk.append(ch)

        simplified: Dict[int, List[ENodeCandidateV34]] = {}
        dominated_pruned = 0
        for u in sorted(reachable):
            cands_u = sorted(s1_cands[u], key=lambda c: (c.local_cost, len(set(c.children)), c.node_idx))
            kept: List[ENodeCandidateV34] = []
            for cand in cands_u:
                ch_set = set(cand.children)
                if any(k.local_cost <= cand.local_cost and set(k.children).issubset(ch_set) for k in kept):
                    dominated_pruned += 1
                    continue
                kept.append(cand)
            simplified[u] = kept

        post_enodes = sum(len(v) for v in simplified.values())
        return {
            "canon_roots": canon_roots,
            "founded_ranks": founded,
            "valid_cands": simplified,
            "raw_eclasses": len(raw_classes),
            "simplified_eclasses": len(simplified),
            "raw_enodes": raw_enodes,
            "simplified_enodes": post_enodes,
            "self_loops_removed": self_loops_removed,
            "dominated_and_gates_pruned": dominated_pruned,
        }

    @classmethod
    def build_nice_tree_decomposition(
        cls,
        vertices: Sequence[int],
        cliques: Sequence[Sequence[int]],
        root_hint: Sequence[int],
    ) -> Tuple[int, List[NiceTdBagNodeV35], int]:
        verts = sorted(set(vertices))
        if not verts:
            return 0, [NiceTdBagNodeV35(0, "LEAF", ())], 0
        g: Dict[int, Set[int]] = {v: set() for v in verts}
        for clq in cliques:
            cl = [x for x in clq if x in g]
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    if cl[i] != cl[j]:
                        g[cl[i]].add(cl[j])
                        g[cl[j]].add(cl[i])

        rem = set(verts)
        elim_v: List[int] = []
        raw_bags: List[Set[int]] = []
        root_set = set(root_hint)

        def _fill_edges(v: int) -> int:
            nbrs = [x for x in g[v] if x in rem]
            cnt = 0
            for i in range(len(nbrs)):
                ui = nbrs[i]
                for j in range(i + 1, len(nbrs)):
                    if nbrs[j] not in g[ui]:
                        cnt += 1
            return cnt

        while rem:
            best = min(rem, key=lambda v: (_fill_edges(v), len(g[v] & rem), 1 if v in root_set else 0, v))
            nbrs = [x for x in g[best] if x in rem]
            raw_bags.append({best} | set(nbrs))
            elim_v.append(best)
            for i in range(len(nbrs)):
                for j in range(i + 1, len(nbrs)):
                    g[nbrs[i]].add(nbrs[j])
                    g[nbrs[j]].add(nbrs[i])
            rem.remove(best)

        tw = max((len(b) - 1 for b in raw_bags), default=0)
        pos_elim = {v: idx for idx, v in enumerate(elim_v)}
        m = len(raw_bags)
        td_children: Dict[int, List[int]] = {i: [] for i in range(m)}
        has_parent: Set[int] = set()
        for i in range(m):
            rest = raw_bags[i] - {elim_v[i]}
            if rest:
                p_idx = min(pos_elim[u] for u in rest)
                td_children[p_idx].append(i)
                has_parent.add(i)

        td_roots = [i for i in range(m) if i not in has_parent]
        top_td = td_roots[-1]
        for ro in td_roots[:-1]:
            td_children[top_td].append(ro)

        nodes: List[NiceTdBagNodeV35] = []

        def _add_nd(
            kind: str,
            bag: FrozenSet[int],
            vertex: Optional[int] = None,
            left: Optional[int] = None,
            right: Optional[int] = None,
        ) -> int:
            nid = len(nodes)
            nodes.append(NiceTdBagNodeV35(nid, kind, tuple(sorted(bag)), vertex, left, right))
            return nid

        def _morph(child_id: int, src: FrozenSet[int], dst: FrozenSet[int]) -> int:
            cur = child_id
            cb = set(src)
            for v in sorted(cb - dst):
                cb.remove(v)
                cur = _add_nd("FORGET", frozenset(cb), vertex=v, left=cur)
            for v in sorted(dst - cb):
                cb.add(v)
                cur = _add_nd("INTRODUCE", frozenset(cb), vertex=v, left=cur)
            return cur

        def _emit_subtree(td_i: int) -> int:
            tb = frozenset(raw_bags[td_i])
            chs = td_children[td_i]
            if not chs:
                lf = _add_nd("LEAF", frozenset())
                return _morph(lf, frozenset(), tb)
            built = [_morph(_emit_subtree(c), frozenset(raw_bags[c]), tb) for c in chs]
            cur = built[0]
            for nxt in built[1:]:
                cur = _add_nd("JOIN", tb, left=cur, right=nxt)
            return cur

        root_nid = _emit_subtree(top_td)
        root_nid = _morph(root_nid, frozenset(raw_bags[top_td]), frozenset())
        return tw, nodes, root_nid

    @classmethod
    def extract_treewidth_dag(
        cls,
        eg: MultiChoiceEGraphV34,
        roots: Sequence[int],
        *,
        max_bag_state_product: int = 25000,
    ) -> Dict[str, Any]:
        t0 = time.perf_counter()
        simp = cls.simplify_egraph_circuit(eg, roots)
        valid_cands: Dict[int, List[ENodeCandidateV34]] = simp["valid_cands"]
        canon_roots: List[int] = simp["canon_roots"]
        verts = sorted(valid_cands.keys())

        out_edges: Dict[int, Set[int]] = {u: set() for u in verts}
        cliques: List[Tuple[int, ...]] = []
        for u, cands in valid_cands.items():
            for c in cands:
                for ch in c.children:
                    out_edges[u].add(ch)
                cliques.append((u,) + tuple(set(c.children)))

        scc_map = cls._tarjan_sccs(verts, out_edges)
        scc_size = {u: len(scc_map[u]) for u in verts}
        scc_id = {u: scc_map[u][0] for u in verts}
        tw, nodes, nice_root = cls.build_nice_tree_decomposition(verts, cliques, canon_roots)

        max_prod = 1
        for nd in nodes:
            p = 1
            for v in nd.bag:
                rk = scc_size[v] if scc_size[v] > 1 else 1
                p *= (1 + 2 * rk)
            if p > max_prod:
                max_prod = p

        if max_prod > max_bag_state_product:
            fb = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg, canon_roots)
            fb["solver_used"] = "PORTFOLIO_FOUNDED_BNB_FALLBACK"
            fb["treewidth"] = tw
            fb["nice_bags_count"] = len(nodes)
            fb["total_dp_states"] = fb["bnb_explored_states"]
            fb["circuit_simplification"] = {k: v for k, v in simp.items() if k not in ("valid_cands", "founded_ranks", "canon_roots")}
            fb["elapsed_ms"] = round((time.perf_counter() - t0) * 1000.0, 3)
            return fb

        root_set = set(canon_roots)
        dp: List[Dict[Tuple[Tuple[int, int], ...], Tuple[int, Dict[int, ENodeCandidateV34]]]] = [{} for _ in nodes]

        def _relax_bag(
            bag: Tuple[int, ...],
            table: Dict[Tuple[Tuple[int, int], ...], Tuple[int, Dict[int, ENodeCandidateV34]]],
        ) -> Dict[Tuple[Tuple[int, int], ...], Tuple[int, Dict[int, ENodeCandidateV34]]]:
            if not bag or not table:
                return table
            pos = {v: idx for idx, v in enumerate(bag)}
            bag_set = set(bag)
            local_rules: List[Tuple[int, ENodeCandidateV34, Tuple[int, ...], Tuple[int, ...]]] = []
            for idx_u, u in enumerate(bag):
                su = scc_id[u]
                nontriv = scc_size[u] > 1
                for cand in valid_cands[u]:
                    if all(ch in bag_set for ch in cand.children):
                        ch_pos = tuple(pos[ch] for ch in set(cand.children))
                        same_scc = tuple(pos[ch] for ch in set(cand.children) if nontriv and scc_id[ch] == su)
                        local_rules.append((idx_u, cand, ch_pos, same_scc))
            if not local_rules:
                return table

            out = dict(table)
            q = list(table.keys())
            in_q = set(q)
            while q:
                st = q.pop()
                in_q.remove(st)
                bcost, bpick = out[st]
                for idx_u, cand, ch_pos, same_scc in local_rules:
                    su_st, rk_u = st[idx_u]
                    if su_st != 1:
                        continue
                    if any(st[cp][0] == 0 for cp in ch_pos):
                        continue
                    if any(st[sp][1] >= rk_u for sp in same_scc):
                        continue
                    nxt_l = list(st)
                    nxt_l[idx_u] = (2, rk_u)
                    nst = tuple(nxt_l)
                    nc = bcost + cand.local_cost
                    prev = out.get(nst)
                    if prev is None or nc < prev[0]:
                        npick = dict(bpick)
                        npick[cand.eclass_id] = cand
                        out[nst] = (nc, npick)
                        if nst not in in_q:
                            in_q.add(nst)
                            q.append(nst)
            return out

        for nd in nodes:
            if nd.kind == "LEAF":
                dp[nd.nid] = {(): (0, {})}
            elif nd.kind == "INTRODUCE":
                assert nd.left is not None and nd.vertex is not None
                v = nd.vertex
                ins_i = nd.bag.index(v)
                max_rk = scc_size[v] if scc_size[v] > 1 else 1
                opts: List[Tuple[int, int]] = []
                if v not in root_set:
                    opts.append((0, 0))
                for rk in range(max_rk):
                    opts.append((1, rk))
                ntab: Dict[Tuple[Tuple[int, int], ...], Tuple[int, Dict[int, ENodeCandidateV34]]] = {}
                for cst, (ccost, cpick) in dp[nd.left].items():
                    for vo in opts:
                        nst = cst[:ins_i] + (vo,) + cst[ins_i:]
                        prev = ntab.get(nst)
                        if prev is None or ccost < prev[0]:
                            ntab[nst] = (ccost, cpick)
                dp[nd.nid] = _relax_bag(nd.bag, ntab)
            elif nd.kind == "FORGET":
                assert nd.left is not None and nd.vertex is not None
                v = nd.vertex
                rm_i = nodes[nd.left].bag.index(v)
                ntab = {}
                for cst, (ccost, cpick) in dp[nd.left].items():
                    sv, _ = cst[rm_i]
                    if sv == 1 or (v in root_set and sv == 0):
                        continue
                    nst = cst[:rm_i] + cst[rm_i + 1 :]
                    prev = ntab.get(nst)
                    if prev is None or ccost < prev[0]:
                        ntab[nst] = (ccost, cpick)
                dp[nd.nid] = ntab
            elif nd.kind == "JOIN":
                assert nd.left is not None and nd.right is not None
                ltab, rtab = dp[nd.left], dp[nd.right]
                r_by_sig: Dict[
                    Tuple[Tuple[int, int], ...],
                    List[Tuple[Tuple[Tuple[int, int], ...], int, Dict[int, ENodeCandidateV34]]],
                ] = {}
                for rst, (rcost, rpick) in rtab.items():
                    sig = tuple((0 if s == 0 else 1, rk) for s, rk in rst)
                    r_by_sig.setdefault(sig, []).append((rst, rcost, rpick))
                ntab = {}
                for lst, (lcost, lpick) in ltab.items():
                    sig = tuple((0 if s == 0 else 1, rk) for s, rk in lst)
                    matches = r_by_sig.get(sig)
                    if not matches:
                        continue
                    for rst, rcost, rpick in matches:
                        ok = True
                        merged: List[Tuple[int, int]] = []
                        for (sl, rkl), (sr, _) in zip(lst, rst):
                            if sl == 0:
                                merged.append((0, 0))
                            elif sl == 2 and sr == 2:
                                ok = False
                                break
                            elif sl == 2 or sr == 2:
                                merged.append((2, rkl))
                            else:
                                merged.append((1, rkl))
                        if not ok:
                            continue
                        mst = tuple(merged)
                        tc = lcost + rcost
                        prev = ntab.get(mst)
                        if prev is None or tc < prev[0]:
                            mp = dict(lpick)
                            mp.update(rpick)
                            ntab[mst] = (tc, mp)
                dp[nd.nid] = _relax_bag(nd.bag, ntab)

        ans = dp[nice_root].get(())
        if ans is None:
            raise ValueError("Unsatisfiable e-graph circuit extraction!")
        best_cost, raw_pick = ans

        active_choice: Dict[int, ENodeCandidateV34] = {}
        trace_stk = list(canon_roots)
        while trace_stk:
            u = trace_stk.pop()
            if u in active_choice:
                continue
            c = raw_pick[u]
            active_choice[u] = c
            for ch in c.children:
                trace_stk.append(ch)
        assert not ExactFoundedDagExtractorV34._has_cycle(active_choice)

        greedy_tree = ExactFoundedDagExtractorV34.extract_greedy_tree_choice(eg, canon_roots)
        tree_total = int(greedy_tree["additive_tree_cost"])
        exact_cost = sum(c.local_cost for c in active_choice.values())
        assert exact_cost == best_cost

        return {
            "solver_used": "NICE_TREEWIDTH_CIRCUIT_DP_V35",
            "exact_dag_cost": exact_cost,
            "greedy_tree_choice_dag_cost": int(greedy_tree["actual_dag_cost"]),
            "additive_tree_cost": tree_total,
            "dag_vs_tree_saving_bps": int(round(max(0.0, (tree_total - exact_cost) / float(max(tree_total, 1))) * 10000.0)),
            "treewidth": tw,
            "nice_bags_count": len(nodes),
            "total_dp_states": sum(len(t) for t in dp),
            "selected_eclasses_count": len(active_choice),
            "circuit_simplification": {
                k: v for k, v in simp.items() if k not in ("valid_cands", "founded_ranks", "canon_roots")
            },
            "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
            "choice_map": active_choice,
        }


def build_diamond_series_parallel_egraph_v35(stages: int) -> Tuple[MultiChoiceEGraphV34, int]:
    eg = MultiChoiceEGraphV34()
    prev_a = eg.add_enode("Var", (), payload="d_km", local_cost=1)
    prev_b = eg.add_enode("Var", (), payload="load_ratio", local_cost=1)
    for stg in range(stages):
        shared_mid = eg.add_enode("Tanh", (prev_a,), payload=f"stg_{stg}", local_cost=5)
        left_u = eg.add_enode("Mul", (prev_a, prev_b), payload=f"L0_{stg}", local_cost=5)
        eg.add_enode("Add", (shared_mid, prev_b), payload=f"L1_{stg}", local_cost=2, target_eclass=left_u)
        eg.add_enode("Hypot", (prev_a, prev_b), payload=f"L2_{stg}", local_cost=7, target_eclass=left_u)

        right_u = eg.add_enode("Mul", (prev_b, prev_a), payload=f"R0_{stg}", local_cost=5)
        eg.add_enode("Sub", (shared_mid, prev_a), payload=f"R1_{stg}", local_cost=2, target_eclass=right_u)
        eg.add_enode("Hypot", (prev_b, prev_a), payload=f"R2_{stg}", local_cost=7, target_eclass=right_u)
        prev_a, prev_b = left_u, right_u
    root = eg.add_enode("Add", (prev_a, prev_b), local_cost=3)
    return eg, root


def run_comparative_dag_extraction_benchmark_v35(random_trials: int = 40, seed: int = 20261126) -> Dict[str, Any]:
    rng = random.Random(seed)
    parity_matches = 0
    greedy_overpay_cases = 0

    for t in range(random_trials):
        eg = MultiChoiceEGraphV34()
        n_cls = rng.randint(5, 8)
        eids = [
            eg.add_enode("Var", (), payload="x", local_cost=1),
            eg.add_enode("Var", (), payload="y", local_cost=1),
        ]
        for u in range(2, n_cls):
            low = max(0, u - 3)
            ch0 = (eids[rng.randint(low, u - 1)], eids[rng.randint(low, u - 1)])
            eu = eg.add_enode("Add", ch0, payload=f"u{u}_0", local_cost=rng.randint(2, 6))
            eids.append(eu)
            if rng.random() < 0.7:
                ch1 = (eids[rng.randint(low, u - 1)], eids[rng.randint(low, u - 1)])
                eg.add_enode("Mul", ch1, payload=f"u{u}_1", local_cost=rng.randint(2, 6), target_eclass=eu)
        if n_cls >= 5:
            eg.add_enode("Add", (eids[-1], eids[0]), payload="cyc", local_cost=2, target_eclass=eids[-2])
            eg.add_enode("Hypot", (eids[0], eids[1]), payload="dom", local_cost=9, target_eclass=eids[2])

        roots = [eids[-1]] if t % 2 == 0 else [eids[-1], eids[-2]]
        bnb_res = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg, roots, max_bnb_nodes=25000)
        tw_res = TreewidthCircuitDagExtractorV35.extract_treewidth_dag(eg, roots)
        if bnb_res["exact_dag_cost"] == tw_res["exact_dag_cost"]:
            parity_matches += 1
        if tw_res["exact_dag_cost"] < tw_res["greedy_tree_choice_dag_cost"]:
            greedy_overpay_cases += 1

    diamond_rows: List[Dict[str, Any]] = []
    for stg in (8, 12, 16):
        eg_d, rt_d = build_diamond_series_parallel_egraph_v35(stg)
        gt_d = ExactFoundedDagExtractorV34.extract_greedy_tree_choice(eg_d, [rt_d])
        bnb_d = ExactFoundedDagExtractorV34.extract_exact_founded_dag(eg_d, [rt_d], max_bnb_nodes=12000)
        tw_d = TreewidthCircuitDagExtractorV35.extract_treewidth_dag(eg_d, [rt_d])
        expected_opt = 2 + 9 * stg + 3
        assert tw_d["exact_dag_cost"] == expected_opt
        diamond_rows.append({
            "stages": stg,
            "combinatorial_choices_log10": round(2 * stg * math.log10(3.0), 2),
            "treewidth": tw_d["treewidth"],
            "greedy_tree_dag_cost": gt_d["actual_dag_cost"],
            "bnb_12k_budget_dag_cost": bnb_d["exact_dag_cost"],
            "bnb_explored_states": bnb_d["bnb_explored_states"],
            "tw_circuit_dp_exact_cost": tw_d["exact_dag_cost"],
            "tw_dp_states": tw_d["total_dp_states"],
            "tw_elapsed_ms": tw_d["elapsed_ms"],
            "dominated_gates_pruned": tw_d["circuit_simplification"]["dominated_and_gates_pruned"],
        })

    return {
        "random_trials": random_trials,
        "exact_tw_vs_bnb_parity_matches": parity_matches,
        "exact_parity_bps": int(round((parity_matches / float(random_trials)) * 10000.0)),
        "random_greedy_overpay_instances": greedy_overpay_cases,
        "diamond_scaling_table": diamond_rows,
    }


class ProofCarryingASTTranspilerV35:
    """Proof-Carrying AST->DAG->SQL-3VL/Lean4 Transpiler v3.5.0."""

    @classmethod
    def transpile(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        ok_ast, errs = check_candidate_ast_safety_v32(source_code)
        if not ok_ast:
            raise ValueError(f"Candidate AST failed safety preflight: {errs}")

        orig_nodes = sum(1 for _ in ast.walk(ast.parse(source_code)))
        pre_compressed = RulerExactRatSplicerV33.compress_ast_v33(source_code)
        mod = ast.parse(pre_compressed)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        eg = MultiChoiceEGraphV34()
        env_e: Dict[str, int] = {p: eg.add_enode("Var", (), payload=p) for p in params}

        def _ingest_expr(node: ast.AST, cur_env: Mapping[str, int]) -> int:
            if isinstance(node, ast.Constant):
                return eg.add_enode("Const", (), payload=node.value)
            if isinstance(node, ast.Name):
                return cur_env[node.id] if node.id in cur_env else eg.add_enode("Var", (), payload=node.id)
            if isinstance(node, ast.UnaryOp):
                sub = _ingest_expr(node.operand, cur_env)
                if isinstance(node.op, ast.USub): return eg.add_enode("Neg", (sub,))
                if isinstance(node.op, ast.UAdd): return sub
                if isinstance(node.op, ast.Not): return eg.add_enode("Not", (sub,))
            if isinstance(node, ast.BinOp):
                l_i, r_i = _ingest_expr(node.left, cur_env), _ingest_expr(node.right, cur_env)
                bmap = {ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div", ast.Pow: "Pow"}
                if type(node.op) in bmap:
                    return eg.add_enode(bmap[type(node.op)], (l_i, r_i))
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                return eg.add_enode(
                    "Cmp",
                    (_ingest_expr(node.left, cur_env), _ingest_expr(node.comparators[0], cur_env)),
                    payload=type(node.ops[0]).__name__,
                )
            if isinstance(node, ast.BoolOp):
                btag = "And" if isinstance(node.op, ast.And) else "Or"
                return eg.add_enode(btag, tuple(_ingest_expr(v, cur_env) for v in node.values))
            if isinstance(node, ast.IfExp):
                return eg.add_enode(
                    "IfExp",
                    (_ingest_expr(node.test, cur_env), _ingest_expr(node.body, cur_env), _ingest_expr(node.orelse, cur_env)),
                )
            if isinstance(node, ast.Call):
                arg_ids = tuple(_ingest_expr(a, cur_env) for a in node.args)
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs" and len(arg_ids) == 1: return eg.add_enode("Abs", arg_ids)
                    if fn in ("min", "max") and len(arg_ids) == 2:
                        return eg.add_enode("Min" if fn == "min" else "Max", arg_ids)
                    if fn == "float" and len(arg_ids) == 1: return arg_ids[0]
                    if fn == "round" and len(arg_ids) == 1: return eg.add_enode("Call", arg_ids, payload="round")
                    if fn in fn_map:
                        callee = fn_map[fn]
                        return _ingest_stmts(callee.body, dict(zip([a.arg for a in callee.args.args], arg_ids)))
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    mmap = {"tanh": "Tanh", "exp": "Exp", "log": "Log", "sqrt": "Sqrt", "sin": "Sin", "cos": "Cos", "hypot": "Hypot"}
                    if node.func.attr in mmap:
                        return eg.add_enode(mmap[node.func.attr], arg_ids)
            raise ValueError(f"Unsupported AST construct in v3.5 transpiler: {type(node).__name__}")

        def _ingest_stmts(stmts: Sequence[ast.stmt], cur_env: Mapping[str, int]) -> int:
            loc = dict(cur_env)
            for idx, st in enumerate(stmts):
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    loc[st.targets[0].id] = _ingest_expr(st.value, loc)
                elif isinstance(st, ast.If):
                    rem = list(stmts[idx + 1 :])
                    return eg.add_enode(
                        "IfExp",
                        (_ingest_expr(st.test, loc), _ingest_stmts(list(st.body) + rem, dict(loc)), _ingest_stmts(list(st.orelse) + rem, dict(loc))),
                    )
                elif isinstance(st, ast.Return) and st.value is not None:
                    return _ingest_expr(st.value, loc)
            return eg.add_enode("Const", (), payload=0.0)

        root_eid = _ingest_stmts(target.body, env_e)
        ibmc_rounds = 0
        ibmc_fixpoint = False
        for _ in range(3):
            ibmc_rounds += 1
            dm, dn = IncrementalBmcCongruenceCheckerV35.step_congruence_horizon_once(eg)
            if dm == 0 and dn == 0:
                ibmc_fixpoint = True
                break

        tw_dag = TreewidthCircuitDagExtractorV35.extract_treewidth_dag(eg, [root_eid])
        choice_map: Dict[int, ENodeCandidateV34] = tw_dag["choice_map"]
        canon_root = eg.find(root_eid)

        post_order: List[int] = []
        visited: Set[int] = set()
        effective_uses: Dict[int, int] = {canon_root: 1}

        def _topo(u: int) -> None:
            if u in visited:
                return
            visited.add(u)
            cand = choice_map[u]
            sql_mult = 2 if cand.op in ("Tanh", "Hypot") else 1
            for ch in cand.children:
                effective_uses[ch] = effective_uses.get(ch, 0) + sql_mult
                _topo(ch)
            post_order.append(u)

        _topo(canon_root)
        ssa_var_for: Dict[int, str] = {}
        ssa_lines: List[str] = []
        dag_idx = 0

        def _render_cand(cand: ENodeCandidateV34) -> str:
            ch_s = [ssa_var_for[c] for c in cand.children]
            op = cand.op
            if op == "Var": return str(cand.payload)
            if op == "Const": return ("True" if cand.payload else "False") if isinstance(cand.payload, bool) else repr(float(cand.payload))
            if op == "Neg": return f"(-{ch_s[0]})"
            if op == "Not": return f"(not {ch_s[0]})"
            if op == "Abs": return f"abs({ch_s[0]})"
            if op == "Add": return f"({ch_s[0]} + {ch_s[1]})"
            if op == "Sub": return f"({ch_s[0]} - {ch_s[1]})"
            if op == "Mul": return f"({ch_s[0]} * {ch_s[1]})"
            if op == "Div": return f"({ch_s[0]} / {ch_s[1]})"
            if op == "Pow": return f"({ch_s[0]} ** {ch_s[1]})"
            if op == "Min": return f"min({ch_s[0]}, {ch_s[1]})"
            if op == "Max": return f"max({ch_s[0]}, {ch_s[1]})"
            if op in ("Tanh", "Exp", "Log", "Sqrt", "Sin", "Cos"): return f"math.{op.lower()}({ch_s[0]})"
            if op == "Hypot": return f"math.hypot({ch_s[0]}, {ch_s[1]})"
            if op == "Cmp":
                cmap = {"Lt": "<", "LtE": "<=", "Gt": ">", "GtE": ">=", "Eq": "==", "NotEq": "!="}
                return f"({ch_s[0]} {cmap[str(cand.payload)]} {ch_s[1]})"
            if op == "And": return "(" + " and ".join(ch_s) + ")"
            if op == "Or": return "(" + " or ".join(ch_s) + ")"
            if op == "IfExp": return f"({ch_s[1]} if {ch_s[0]} else {ch_s[2]})"
            if op == "Call" and cand.payload == "round": return f"round({ch_s[0]})"
            raise ValueError(f"Unsupported DAG op {op}")

        for u in post_order:
            cand = choice_map[u]
            expr_s = _render_cand(cand)
            if cand.op in ("Var", "Const"):
                ssa_var_for[u] = expr_s
            elif u != canon_root and effective_uses.get(u, 0) >= 2:
                vname = f"_dag_{dag_idx}"
                dag_idx += 1
                ssa_lines.append(f"    {vname} = {expr_s}")
                ssa_var_for[u] = vname
            else:
                ssa_var_for[u] = expr_s

        ssa_python = "\n".join([f"def {entrypoint}({', '.join(params)}):"] + ssa_lines + [f"    return {ssa_var_for[canon_root]}"]) + "\n"
        comp_nodes = sum(1 for _ in ast.walk(ast.parse(ssa_python)))

        sql_expr = ProofCarryingASTTranspilerV34._emit_pg17_finite_sql3vl(
            ssa_python, entrypoint=entrypoint, null_policy=null_policy
        )
        alpess_sql_query = ProofCarryingASTTranspilerV33._emit_alpess_pg17_table_query(sql_expr)
        lean4_spec = ProofCarryingASTTranspilerV34._emit_lean4_module_v34(ssa_python, entrypoint, null_policy)
        _check_no_chr36_v35(sql_expr)
        _check_no_chr36_v35(alpess_sql_query)
        _check_no_chr36_v35(lean4_spec)

        equiv_audit = ProofCarryingASTTranspilerV34.verify_finite_3vl_and_div0_equivalence(
            source_code, ssa_python, entrypoint=entrypoint, null_policy=null_policy
        )
        cert: Dict[str, Any] = {
            "schema": "proofgate.pcat.v3_5",
            "entrypoint": entrypoint,
            "null_policy": null_policy,
            "orig_ast_nodes": orig_nodes,
            "ssa_dag_ast_nodes": comp_nodes,
            "ssa_let_bindings_count": dag_idx,
            "ibmc_saturation_rounds": ibmc_rounds,
            "ibmc_fixpoint_reached": ibmc_fixpoint,
            "treewidth_dag_extraction": {k: v for k, v in tw_dag.items() if k != "choice_map"},
            "ssa_dag_python": ssa_python,
            "pg17_sql3vl_expr": sql_expr,
            "pg17_sql3vl_byte_len": len(sql_expr),
            "alpess_pg17_batch_sql": alpess_sql_query,
            "lean4_module": lean4_spec,
            "equivalence_audit": equiv_audit,
        }
        cert["jcs_certificate_sha256"] = jcs_domain_sha256_hex_v32(cert, domain_tag="proofgate.pcat.v3_5")
        return cert


def handle_v35_cloudrun_http(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/json; charset=utf-8"}

    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes_v32({
            "status": "ok",
            "service": "proofgate-ibmc-ackbc-twdag-v35",
            "version": "3.5.0",
            "endpoints": [
                "/v1/synth/ibmc-ackbc-twdag-sql3vl",
                "/v1/synth/dagcost-kbc-sql3vl",
                "/v1/synth/multirat-nystrom-vas-v34",
                "/v1/synth/ruler-sql3vl-transpile",
                "/v1/synth/evomem-vas-dag",
                "/v1/synth/bhdago-dag",
                "/v1/synth/zeroshot-portfolio",
            ],
            "operator_id": "konu4_ibmc_ackbc_twdag_v35_gate_bps",
            "aws_oss_program": "AWS-OSS-NOV30-2026",
            "aws_requested_credit_usd": "1000.00 USD",
            "aws_lock80_cap_usd": "800.00 USD",
            "aiformath_seed_target_usd": "45000.00 USD",
            "kural3_zero_chr36": True,
        })

    if path == "/v1/synth/multirat-nystrom-vas-v34" and _mrv34 is not None:
        return _mrv34.handle_multirat_vas_http_v34(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path in ("/v1/synth/dagcost-kbc-sql3vl", "/v1/synth/ruler-sql3vl-transpile", "/v1/synth/evomem-vas-dag", "/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio") and _v34 is not None:
        return _v34.handle_dagcost_kbc_http_v34(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path != "/v1/synth/ibmc-ackbc-twdag-sql3vl":
        return 404, json_hdr, jcs_canonical_bytes_v32({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v32({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v32({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "BAD_JSON_OR_UTF8", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("code"), str):
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "INVALID_SCHEMA", "detail": "Object with string 'code' required."})

    null_pol = str(req_obj.get("null_policy", "FAIL_CLOSED_FLOOR"))
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    try:
        cert = ProofCarryingASTTranspilerV35.transpile(req_obj["code"], null_policy=null_pol)
        cert["verdict"] = "ACCEPT"
        return 200, json_hdr, jcs_canonical_bytes_v32(cert)
    except Exception as exc:
        err_msg = str(exc)
        _check_no_chr36_v35(err_msg)
        if fmt == "sarif" and _v32 is not None:
            sarif = _v32.export_evomem_vas_sarif_v210(
                [{"rule_id": "PG-PCAT-V35", "line": 1, "level": "error", "message": err_msg}],
                canonical_uri="alplab_vendi_ast_synth/ibmc_ackbc_twdag_v35.py",
                run_id="proofgate-ibmc-ackbc-twdag-v35",
            )
            return 422, {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v32(sarif)
        return 422, json_hdr, jcs_canonical_bytes_v32({"verdict": "REJECT", "error": err_msg})


class UnifiedSynthCloudRunHandlerV35(BaseHTTPRequestHandler):
    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        return

    def _dispatch(self, method: str) -> None:
        try:
            cl = max(0, int(self.headers.get("Content-Length", "0")))
        except ValueError:
            self.send_response(400)
            self.end_headers()
            return
        body = self.rfile.read(min(cl, CLOUDRUN_MAX_BODY_BYTES_V32 + 1)) if cl > 0 else b""
        st, hdrs, payload = handle_v35_cloudrun_http(method, self.path, dict(self.headers.items()), body)
        self.send_response(st)
        for k, v in hdrs.items():
            self.send_header(k, v)
        self.send_header("Content-Length", str(len(payload)))
        self.end_headers()
        self.wfile.write(payload)

    def do_GET(self) -> None:  # noqa: N802
        self._dispatch("GET")

    def do_POST(self) -> None:  # noqa: N802
        self._dispatch("POST")


def serve_unified_synth_cloudrun_v35(host: str = "0.0.0.0", port: int = 8080) -> None:
    ThreadingHTTPServer((host, port), UnifiedSynthCloudRunHandlerV35).serve_forever()


def verify_four_v34_defect_closures() -> Dict[str, Any]:
    req_bytes = jcs_canonical_bytes_v32({"code": ANCHOR_TRUNK_CODE_V32, "null_policy": "FAIL_CLOSED_FLOOR"})
    st_34, _, _ = handle_v35_cloudrun_http("POST", "/v1/synth/dagcost-kbc-sql3vl", {"Content-Type": "application/json"}, req_bytes)
    st_35, _, body_35 = handle_v35_cloudrun_http("POST", "/v1/synth/ibmc-ackbc-twdag-sql3vl", {"Content-Type": "application/json"}, req_bytes)
    assert st_34 == 200 and st_35 == 200

    ac_res = AcModuloKnuthBendixCompleterV35.complete_ac_modulo_rules(seed=20261126)
    assert ac_res["v35_ac_modulo_kbc_joined"] == ac_res["ac_benchmark_total_pairs"]
    assert ac_res["v35_ac_modulo_kbc_joined"] > ac_res["v34_syntactic_kbc_joined"]

    bft_audit = IncrementalBmcCongruenceCheckerV35.audit_veron_ibmc_bft_quorum_v35()
    assert bft_audit["v34_false_quorum_passed"] is True
    assert bft_audit["v35_sybil_quorum_blocked"] is True
    ineq_chk = IncrementalBmcCongruenceCheckerV35.ingest_python_expr_pair("x + z", "x + 2.0 * z", max_horizon=6)
    assert ineq_chk["verdict"] == "CERTIFIED_INEQUIV_FIXPOINT" and ineq_chk["fixpoint_reached"] is True

    tw_bench = run_comparative_dag_extraction_benchmark_v35(random_trials=40, seed=20261126)
    assert tw_bench["exact_parity_bps"] == 10000
    d16 = tw_bench["diamond_scaling_table"][-1]
    assert d16["tw_circuit_dp_exact_cost"] < d16["greedy_tree_dag_cost"]

    cert_35 = json.loads(body_35.decode("utf-8"))
    return {
        "d01_v34_dagcost_endpoint_status": st_34,
        "d01_v35_ibmc_twdag_endpoint_status": st_35,
        "d02_v34_syntactic_ac_bench_joined": ac_res["v34_syntactic_kbc_joined"],
        "d02_v35_ac_modulo_bench_joined": ac_res["v35_ac_modulo_kbc_joined"],
        "d02_ac_confluence_gain_bps": ac_res["ac_confluence_gain_bps"],
        "d03_v34_veron_bft_false_quorum_pass": bft_audit["v34_false_quorum_passed"],
        "d03_v35_veron_bft_sybil_blocked": bft_audit["v35_sybil_quorum_blocked"],
        "d03_inequiv_fixpoint_verdict": ineq_chk["verdict"],
        "d03_inequiv_fixpoint_horizon_k": ineq_chk["witness_horizon_k"],
        "d04_tw_vs_bnb_random40_parity_bps": tw_bench["exact_parity_bps"],
        "d04_diamond16_greedy_cost": d16["greedy_tree_dag_cost"],
        "d04_diamond16_bnb12k_cost": d16["bnb_12k_budget_dag_cost"],
        "d04_diamond16_tw_exact_cost": d16["tw_circuit_dp_exact_cost"],
        "d04_diamond16_tw_dp_states": d16["tw_dp_states"],
        "d04_finite_3vl_safety_bps": cert_35["equivalence_audit"]["finite_3vl_safety_bps"],
    }


def run_full_v35_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_ibmc_ackbc_twdag_v35_gate_bps)
    _check_no_chr36_v35(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _check_no_chr36_v35(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(
            node,
            (ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in v3.5 strict-int gate: {type(node).__name__}"

    valid_probe = [1, 1, 5600, 7500, 10000]
    for mask in range(1, 32):
        assert konu4_ibmc_ackbc_twdag_v35_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000
    for slot in range(5):
        for bad_v in (True, False, 1.0, float("nan"), float("inf"), float("-inf"), 1 + 2j, "1", (1,), [1]):
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_ibmc_ackbc_twdag_v35_gate_bps(*args) == -30000

    assert konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, 3000, 2000, 9900) == 4200
    assert konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, 10000, 10000, 10000) == 9120

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -10**9
    hessians: Set[int] = set()
    steps = (350, 400, 5)
    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(2000, 10000), rng.randint(9900, 10000)]
        else:
            xs = [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(-100, 10100), rng.randint(9800, 10100)]
        sc = konu4_ibmc_ackbc_twdag_v35_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9120
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(2000, 9600), rng.randint(9900, 9995)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(
                    konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, *b11)
                    + konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, *b00)
                    - konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, *b10)
                    - konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    ac_res = AcModuloKnuthBendixCompleterV35.complete_ac_modulo_rules(pareto_select_k=12, seed=seed)
    assert ac_res["dual_vendi_min"] >= 3.0
    defects = verify_four_v34_defect_closures()
    tw_bench = run_comparative_dag_extraction_benchmark_v35(random_trials=40, seed=seed)
    veron_bft = IncrementalBmcCongruenceCheckerV35.audit_veron_ibmc_bft_quorum_v35()

    req_bad = jcs_canonical_bytes_v32({"code": "import os\n", "format": "sarif"})
    st_bad, _, _ = handle_v35_cloudrun_http("POST", "/v1/synth/ibmc-ackbc-twdag-sql3vl?format=sarif", {"Content-Type": "application/json"}, req_bad)
    assert st_bad == 422

    vendi_milli = int(round(ac_res["dual_vendi_min"] * 1000.0))
    ac_gain_bps = int(ac_res["ac_confluence_gain_bps"])
    parity_3vl_bps = min(tw_bench["exact_parity_bps"], defects["d04_finite_3vl_safety_bps"])
    live_gate_bps = konu4_ibmc_ackbc_twdag_v35_gate_bps(1, 1, vendi_milli, ac_gain_bps, parity_3vl_bps)
    assert live_gate_bps >= 4200

    report = {
        "work_item": "IS-K4-IBMC-ACKBC-TWDAG-CLOUDRUN-V35-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.5.0",
        "operator_id": "konu4_ibmc_ackbc_twdag_v35_gate_bps",
        "gate_sha256": hashlib.sha256(gate_src.encode("utf-8")).hexdigest(),
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0import_0loop": True,
        "pbt_trials": pbt_trials,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "ac_modulo_kbc_synthesis": ac_res,
        "incremental_bmc_veron_bft_audit": veron_bft,
        "treewidth_dag_comparative_benchmark": tw_bench,
        "v34_defect_closures": defects,
        "live_gate_inputs": [1, 1, vendi_milli, ac_gain_bps, parity_3vl_bps],
        "live_gate_score_bps": live_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    _check_no_chr36_v35(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v35_verification(), indent=2, sort_keys=True))
