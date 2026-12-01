# SPDX-License-Identifier: MIT
"""
ZeroTrust-ConeNull-Cert v1.2 (KONU-12-NE-YAPABILIRIZ | KONU-4-ONCU-ARGE-VITRIN | DEVIR-KONU12-FPR-20261130)

Cone-Live Zero-Trust Certificate Checker (Farkas + RUP Dual Checkers & Push/Pop Scope
Binding), Non-Tight Clark-Completion RAT+Deletion Guard, Leaf-First Descendant-Pinned
Epistemic Cache with Lean-PEP Exact Rational Target-Bound Consumer, and Gram-Schmidt 2D
Control-Subspace + Meng-Rosenthal-Rubin (1992) Calibrated Null-Margin Evaluator.

Zero external dependencies (Python 3 stdlib only). Cash cost: 0.0000 USD.
Zero chr(36) characters enforced across source and outputs (KURAL-3).

Primary Scientific Foundations:
  1. Tobias Philipp (21 Nov 2026), "Zero-Trust Formal Methods: AI Agents Build Verified
     Checkers for Untrusted Solvers", https://arxiv.org/abs/2611.28704v1
  2. Xinyuan Guo & Andersen Ang (13 Nov 2026), "Lean-PEP: Performance-Estimation
     Certificates to Formally Verified Algorithmic Bounds", https://arxiv.org/abs/2611.17618v1
  3. Karlo Vrancic, Fangxu Xing, Jiachen Zhuo, Maureen Stone, Jerry L. Prince & Jonghye Woo
     (25 Nov 2026), "Evaluating Cine and Tagged MRI-to-Speech Synthesis with Complementary
     Metrics and MRI-Free Controls", https://arxiv.org/abs/2611.33786v1
  4. Xiao-Li Meng, Robert Rosenthal & Donald B. Rubin (1992), "Comparing Correlated
     Correlation Coefficients", Psychological Bulletin 111(1):172-175,
     https://doi.org/10.1037/0033-2909.111.1.172 (cf. CRAN cocor reference equations:
     https://search.r-project.org/CRAN/refmans/cocor/html/cocor.dep.groups.overlap.html)
  5. Constructive Live Disk Audits & Closures:
     - tools/alpess_z3_sla_unsat_core.py (ZT-1 uncertified/injected unsat-core acceptance;
       v4.3 ExactFarkasConeChecker contract preserved across 26/26 tests)
     - tools/konu12_osv_debruijn_guard_v1.py & BLG-38607F03 (S5_UNRELATED_EVICT root lemma
       eviction under unrelated leaf admission + uncertified KERNEL_ORACLE self-attestation).
"""

from __future__ import annotations

import ast
import dataclasses
from fractions import Fraction
import hashlib
import hmac
import importlib.util
import json
import math
import os
import random
from statistics import NormalDist
import sys
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple


CONE_NOT_CERTIFIED = "NOT_CERTIFIED"
CONE_CERTIFIED_RELATIVE = "CERTIFIED_RELATIVE"
CONE_CERTIFIED = "CERTIFIED"

VERDICT_REFUTED = "REFUTED"
VERDICT_NON_FALSIFIED = "NON_FALSIFIED"
VERDICT_KERNEL_VERIFIED = "KERNEL_VERIFIED"

FAIL_CLOSED_MARGIN_BPS = 20001


def konu12_zerotrust_conenull_gate_5arg_bps(c0, c1, c2, c3, cliff):
    dig = {"0": 0, "1": 1, "2": 2, "3": 3, "4": 4, "5": 5, "6": 6, "7": 7, "8": 8, "9": 9}
    s0 = f"{c0!r}"[:6]
    s1 = f"{c1!r}"[:6]
    s2 = f"{c2!r}"[:6]
    s3 = f"{c3!r}"[:6]
    sc = f"{cliff!r}"[:6]
    d0 = (s0 in dig) or (s0[:1] != "0" and s0[:1] in dig and s0[1:2] in dig and (s0[2:3] == "" or (s0[2:3] in dig and s0[3:4] == ""))) or (s0[:1] == "-" and s0[1:2] != "0" and s0[1:2] in dig and (s0[2:3] == "" or (s0[2:3] in dig and s0[3:4] == "")))
    n0 = 0 if not d0 else (-(dig[s0[1:2]] if s0[2:3] == "" else dig[s0[1:2]] * 10 + dig[s0[2:3]]) if s0[:1] == "-" else (dig[s0[:1]] if s0[1:2] == "" else (dig[s0[:1]] * 10 + dig[s0[1:2]] if s0[2:3] == "" else dig[s0[:1]] * 100 + dig[s0[1:2]] * 10 + dig[s0[2:3]])))
    d1 = (s1 in dig) or (s1[:1] != "0" and s1[:1] in dig and s1[1:2] in dig and (s1[2:3] == "" or (s1[2:3] in dig and s1[3:4] == ""))) or (s1[:1] == "-" and s1[1:2] != "0" and s1[1:2] in dig and (s1[2:3] == "" or (s1[2:3] in dig and s1[3:4] == "")))
    n1 = 0 if not d1 else (-(dig[s1[1:2]] if s1[2:3] == "" else dig[s1[1:2]] * 10 + dig[s1[2:3]]) if s1[:1] == "-" else (dig[s1[:1]] if s1[1:2] == "" else (dig[s1[:1]] * 10 + dig[s1[1:2]] if s1[2:3] == "" else dig[s1[:1]] * 100 + dig[s1[1:2]] * 10 + dig[s1[2:3]])))
    d2 = (s2 in dig) or (s2[:1] != "0" and s2[:1] in dig and s2[1:2] in dig and (s2[2:3] == "" or (s2[2:3] in dig and s2[3:4] == ""))) or (s2[:1] == "-" and s2[1:2] != "0" and s2[1:2] in dig and (s2[2:3] == "" or (s2[2:3] in dig and s2[3:4] == "")))
    n2 = 0 if not d2 else (-(dig[s2[1:2]] if s2[2:3] == "" else dig[s2[1:2]] * 10 + dig[s2[2:3]]) if s2[:1] == "-" else (dig[s2[:1]] if s2[1:2] == "" else (dig[s2[:1]] * 10 + dig[s2[1:2]] if s2[2:3] == "" else dig[s2[:1]] * 100 + dig[s2[1:2]] * 10 + dig[s2[2:3]])))
    d3 = (s3 in dig) or (s3[:1] != "0" and s3[:1] in dig and s3[1:2] in dig and (s3[2:3] == "" or (s3[2:3] in dig and s3[3:4] == ""))) or (s3[:1] == "-" and s3[1:2] != "0" and s3[1:2] in dig and (s3[2:3] == "" or (s3[2:3] in dig and s3[3:4] == "")))
    n3 = 0 if not d3 else (-(dig[s3[1:2]] if s3[2:3] == "" else dig[s3[1:2]] * 10 + dig[s3[2:3]]) if s3[:1] == "-" else (dig[s3[:1]] if s3[1:2] == "" else (dig[s3[:1]] * 10 + dig[s3[1:2]] if s3[2:3] == "" else dig[s3[:1]] * 100 + dig[s3[1:2]] * 10 + dig[s3[2:3]])))
    dc = (sc in dig) or (sc[:1] != "0" and sc[:1] in dig and sc[1:2] in dig and sc[2:3] == "") or (sc[:1] == "-" and sc[1:2] != "0" and sc[1:2] in dig and sc[2:3] == "")
    nc = 0 if not dc else (-dig[sc[1:2]] if sc[:1] == "-" else (dig[sc[:1]] if sc[1:2] == "" else dig[sc[:1]] * 10 + dig[sc[1:2]]))
    v0 = d0 and (not (c0 != n0)) and ((+c0) is c0) and ((-5 <= n0 <= 256 and (c0 is n0)) or n0 < -5 or n0 > 256)
    v1 = d1 and (not (c1 != n1)) and ((+c1) is c1) and ((-5 <= n1 <= 256 and (c1 is n1)) or n1 < -5 or n1 > 256)
    v2 = d2 and (not (c2 != n2)) and ((+c2) is c2) and ((-5 <= n2 <= 256 and (c2 is n2)) or n2 < -5 or n2 > 256)
    v3 = d3 and (not (c3 != n3)) and ((+c3) is c3) and ((-5 <= n3 <= 256 and (c3 is n3)) or n3 < -5 or n3 > 256)
    vc = dc and (not (cliff != nc)) and ((+cliff) is cliff) and ((-5 <= nc <= 256 and (cliff is nc)) or nc < -5 or nc > 256)
    if not (v0 and v1 and v2 and v3 and vc):
        return -30000
    if not (0 <= c0 <= 15 and 0 <= c1 <= 15 and 0 <= c2 <= 15 and 0 <= c3 <= 15 and (cliff == 0 or cliff == 1)):
        return -29000
    if cliff == 1:
        return -26000
    return 4200 + 20 * (c0 + c1 + c2 + c3) + 2 * (c0 * c1 + c0 * c2 + c0 * c3 + c1 * c2 + c1 * c3 + c2 * c3)


def _canonical_json(obj: Any) -> str:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def _sha256_str(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def dual_checker_quorum(verdict_ref: str, verdict_fast: str) -> str:
    """Two-checker zero-trust agreement rule (Philipp, arXiv:2611.28704v1)."""
    if verdict_ref == CONE_CERTIFIED and verdict_fast == CONE_CERTIFIED:
        return CONE_CERTIFIED
    if verdict_ref == CONE_NOT_CERTIFIED or verdict_fast == CONE_NOT_CERTIFIED:
        return CONE_NOT_CERTIFIED
    return CONE_CERTIFIED_RELATIVE


@dataclasses.dataclass(frozen=True)
class LinearConstraint:
    """Represents sum_k coeffs[var_k] * var_k <= rhs."""
    name: str
    coeffs: Dict[str, int]
    rhs: int


@dataclasses.dataclass(frozen=True)
class FarkasStep:
    step_id: int
    kind: str
    source_name: str = ""
    constraint: Optional[LinearConstraint] = None
    hint_steps: Tuple[int, ...] = ()
    weights: Tuple[int, ...] = ()


class ScopedFrozenSpec:
    """Tracks frozen SMT-LIB2 linear assertions across push/pop scope frames."""
    def __init__(self) -> None:
        self._frames: List[Dict[str, LinearConstraint]] = [{}]

    def push(self) -> None:
        self._frames.append({})

    def pop(self) -> None:
        if len(self._frames) <= 1:
            raise ValueError("Cannot pop root scope frame")
        self._frames.pop()

    def assert_linear(self, name: str, coeffs: Dict[str, int], rhs: int) -> None:
        clean_coeffs = {k: int(v) for k, v in coeffs.items() if int(v) != 0}
        self._frames[-1][name] = LinearConstraint(name=name, coeffs=clean_coeffs, rhs=int(rhs))

    def live_assertions(self) -> Dict[str, LinearConstraint]:
        merged: Dict[str, LinearConstraint] = {}
        for frame in self._frames:
            merged.update(frame)
        return merged

    def manifest_digest(self) -> str:
        live = self.live_assertions()
        serial = {k: {"coeffs": live[k].coeffs, "rhs": live[k].rhs} for k in sorted(live.keys())}
        return _sha256_str(_canonical_json(serial))


class ExactFarkasConeChecker:
    """Reference Checker A: Backward hint-cone reachability + exact integer Farkas
    cancellation + live-assertion scope binding (arXiv:2611.28704v1, Section V)."""

    @staticmethod
    def verify_certificate(
        frozen_spec: ScopedFrozenSpec,
        steps: Sequence[FarkasStep],
        root_step_id: int,
    ) -> Dict[str, Any]:
        step_map: Dict[int, FarkasStep] = {s.step_id: s for s in steps}
        if root_step_id not in step_map:
            return {
                "verdict": CONE_NOT_CERTIFIED,
                "reason": "MISSING_ROOT_STEP",
                "cone_ids": [],
                "non_live_assumptions": [],
            }

        cone_ids: Set[int] = set()
        stack: List[int] = [root_step_id]
        while stack:
            cid = stack.pop()
            if cid in cone_ids:
                continue
            if cid not in step_map:
                return {
                    "verdict": CONE_NOT_CERTIFIED,
                    "reason": f"DANGLING_HINT_{cid}",
                    "cone_ids": [],
                    "non_live_assumptions": [],
                }
            cone_ids.add(cid)
            st = step_map[cid]
            for hid in st.hint_steps:
                if hid >= cid:
                    return {
                        "verdict": CONE_NOT_CERTIFIED,
                        "reason": "NON_ACYCLIC_STEP_ORDER",
                        "cone_ids": [],
                        "non_live_assumptions": [],
                    }
                stack.append(hid)

        live_map = frozen_spec.live_assertions()
        derived: Dict[int, Tuple[Dict[str, int], int]] = {}
        non_live_assumptions: List[str] = []
        cone_assumptions: List[str] = []

        for sid in sorted(cone_ids):
            st = step_map[sid]
            if st.kind == "assumption":
                if st.constraint is None:
                    return {
                        "verdict": CONE_NOT_CERTIFIED,
                        "reason": "NULL_ASSUMPTION_CONSTRAINT",
                        "cone_ids": sorted(cone_ids),
                        "non_live_assumptions": [],
                    }
                cone_assumptions.append(st.source_name)
                live_c = live_map.get(st.source_name)
                c_coeffs = {k: int(v) for k, v in st.constraint.coeffs.items() if int(v) != 0}
                c_rhs = int(st.constraint.rhs)
                if live_c is None or live_c.coeffs != c_coeffs or live_c.rhs != c_rhs:
                    non_live_assumptions.append(st.source_name)
                derived[sid] = (c_coeffs, c_rhs)
            elif st.kind == "comb":
                if not st.hint_steps or len(st.hint_steps) != len(st.weights):
                    return {
                        "verdict": CONE_NOT_CERTIFIED,
                        "reason": "MALFORMED_COMBINATION",
                        "cone_ids": sorted(cone_ids),
                        "non_live_assumptions": non_live_assumptions,
                    }
                acc_coeffs: Dict[str, int] = {}
                acc_rhs = 0
                for hid, w in zip(st.hint_steps, st.weights):
                    if int(w) <= 0:
                        return {
                            "verdict": CONE_NOT_CERTIFIED,
                            "reason": "NON_POSITIVE_FARKAS_WEIGHT",
                            "cone_ids": sorted(cone_ids),
                            "non_live_assumptions": non_live_assumptions,
                        }
                    sub_coeffs, sub_rhs = derived[hid]
                    for var_k, val_k in sub_coeffs.items():
                        acc_coeffs[var_k] = acc_coeffs.get(var_k, 0) + int(w) * val_k
                        if acc_coeffs[var_k] == 0:
                            del acc_coeffs[var_k]
                    acc_rhs += int(w) * sub_rhs
                derived[sid] = (acc_coeffs, acc_rhs)
            else:
                return {
                    "verdict": CONE_NOT_CERTIFIED,
                    "reason": f"UNKNOWN_STEP_KIND_{st.kind}",
                    "cone_ids": sorted(cone_ids),
                    "non_live_assumptions": non_live_assumptions,
                }

        root_coeffs, root_rhs = derived[root_step_id]
        if root_coeffs or root_rhs >= 0:
            return {
                "verdict": CONE_NOT_CERTIFIED,
                "reason": "ROOT_NOT_CONTRADICTION_0_LE_NEG",
                "cone_ids": sorted(cone_ids),
                "non_live_assumptions": non_live_assumptions,
            }

        verdict = CONE_CERTIFIED if not non_live_assumptions else CONE_CERTIFIED_RELATIVE
        return {
            "verdict": verdict,
            "reason": "OK" if verdict == CONE_CERTIFIED else "RELATIVIZED_NONLIVE_ASSUMPTION",
            "cone_ids": sorted(cone_ids),
            "cone_assumptions": sorted(set(cone_assumptions)),
            "non_live_assumptions": sorted(set(non_live_assumptions)),
            "contradiction_rhs": root_rhs,
            "spec_manifest_digest": frozen_spec.manifest_digest(),
        }


class BooleanRupConeChecker:
    """Independent Fast Checker B: Propositional LRAT/RUP hint-cone verifier."""

    @staticmethod
    def _is_rup(clauses: Dict[int, Set[int]], target_clause: Iterable[int], hint_ids: Sequence[int]) -> bool:
        assigned_true: Set[int] = set()
        for lit in target_clause:
            if -lit in assigned_true:
                return True
            assigned_true.add(-lit)

        for hid in hint_ids:
            cl = clauses.get(hid)
            if cl is None:
                return False
            undecided: List[int] = []
            satisfied = False
            for lit in cl:
                if lit in assigned_true:
                    satisfied = True
                    break
                if -lit not in assigned_true:
                    undecided.append(lit)
            if satisfied:
                continue
            if len(undecided) == 0:
                return True
            if len(undecided) == 1:
                assigned_true.add(undecided[0])
            else:
                return False
        return False

    @classmethod
    def verify_lrat_cone(
        cls,
        live_input_clauses: Dict[str, Set[int]],
        steps: Sequence[Dict[str, Any]],
        empty_step_id: int,
    ) -> Dict[str, Any]:
        step_map = {int(s["id"]): s for s in steps}
        if empty_step_id not in step_map:
            return {"verdict": CONE_NOT_CERTIFIED, "cone_ids": [], "non_live_assumptions": []}

        cone_ids: Set[int] = set()
        stack = [empty_step_id]
        while stack:
            cid = stack.pop()
            if cid in cone_ids:
                continue
            if cid not in step_map:
                return {"verdict": CONE_NOT_CERTIFIED, "cone_ids": [], "non_live_assumptions": []}
            cone_ids.add(cid)
            st = step_map[cid]
            for hid in st.get("hints", ()):
                if int(hid) >= cid:
                    return {"verdict": CONE_NOT_CERTIFIED, "cone_ids": [], "non_live_assumptions": []}
                stack.append(int(hid))

        active_clauses: Dict[int, Set[int]] = {}
        non_live: List[str] = []
        for sid in sorted(cone_ids):
            st = step_map[sid]
            kind = st["kind"]
            clause_set = set(int(x) for x in st["clause"])
            if kind == "input":
                name = str(st["name"])
                if name not in live_input_clauses or live_input_clauses[name] != clause_set:
                    non_live.append(name)
                active_clauses[sid] = clause_set
            elif kind == "rup":
                hints = [int(h) for h in st.get("hints", ())]
                if not cls._is_rup(active_clauses, clause_set, hints):
                    return {"verdict": CONE_NOT_CERTIFIED, "cone_ids": sorted(cone_ids), "non_live_assumptions": non_live}
                active_clauses[sid] = clause_set
            else:
                return {"verdict": CONE_NOT_CERTIFIED, "cone_ids": sorted(cone_ids), "non_live_assumptions": non_live}

        if len(active_clauses[empty_step_id]) != 0:
            return {"verdict": CONE_NOT_CERTIFIED, "cone_ids": sorted(cone_ids), "non_live_assumptions": non_live}

        verdict = CONE_CERTIFIED if not non_live else CONE_CERTIFIED_RELATIVE
        return {
            "verdict": verdict,
            "cone_ids": sorted(cone_ids),
            "non_live_assumptions": sorted(set(non_live)),
        }


@dataclasses.dataclass(frozen=True)
class AspRule:
    head: str
    pos_body: Tuple[str, ...]
    neg_body: Tuple[str, ...]


class ClarkTightnessDefineGuard:
    """Detects positive dependency cycles (non-tight ASP/rule graphs) via Tarjan SCC,
    evaluates exact Clark completion supported models, and blocks unsound RAT+deletion
    steps on non-tight programs while permitting stratified acyclic Define extensions."""

    @staticmethod
    def positive_sccs(atoms: Sequence[str], rules: Sequence[AspRule]) -> List[List[str]]:
        adj: Dict[str, List[str]] = {a: [] for a in atoms}
        for r in rules:
            for b in r.pos_body:
                if b in adj:
                    adj[r.head].append(b)

        index_counter = [0]
        indices: Dict[str, int] = {}
        lowlink: Dict[str, int] = {}
        on_stack: Set[str] = set()
        stack: List[str] = []
        sccs: List[List[str]] = []

        def _strongconnect(v: str) -> None:
            indices[v] = index_counter[0]
            lowlink[v] = index_counter[0]
            index_counter[0] += 1
            stack.append(v)
            on_stack.add(v)
            for w in adj.get(v, ()):
                if w not in indices:
                    _strongconnect(w)
                    lowlink[v] = min(lowlink[v], lowlink[w])
                elif w in on_stack:
                    lowlink[v] = min(lowlink[v], indices[w])
            if lowlink[v] == indices[v]:
                comp: List[str] = []
                while True:
                    w = stack.pop()
                    on_stack.remove(w)
                    comp.append(w)
                    if w == v:
                        break
                sccs.append(sorted(comp))

        for a in atoms:
            if a not in indices:
                _strongconnect(a)
        return sccs

    @classmethod
    def is_tight(cls, atoms: Sequence[str], rules: Sequence[AspRule]) -> bool:
        self_loops = {r.head for r in rules if r.head in r.pos_body}
        if self_loops:
            return False
        for comp in cls.positive_sccs(atoms, rules):
            if len(comp) > 1:
                return False
        return True

    @staticmethod
    def enumerate_clark_models(atoms: Sequence[str], rules: Sequence[AspRule]) -> List[Dict[str, bool]]:
        models: List[Dict[str, bool]] = []
        n = len(atoms)
        rules_by_head: Dict[str, List[AspRule]] = {a: [] for a in atoms}
        for r in rules:
            rules_by_head[r.head].append(r)

        for mask in range(1 << n):
            assign = {atoms[i]: bool((mask >> i) & 1) for i in range(n)}
            ok = True
            for a in atoms:
                body_disj = False
                for r in rules_by_head[a]:
                    if all(assign[p] for p in r.pos_body) and all(not assign[ng] for ng in r.neg_body):
                        body_disj = True
                        break
                if assign[a] != body_disj:
                    ok = False
                    break
            if ok:
                models.append(assign)
        return models

    @classmethod
    def audit_extension_step(
        cls,
        atoms: Sequence[str],
        rules: Sequence[AspRule],
        step_kind: str,
        fresh_atom: str = "",
        defined_over: Sequence[str] = (),
    ) -> Dict[str, Any]:
        tight = cls.is_tight(atoms, rules)
        existing = set(atoms)
        if step_kind == "rat_with_deletion_and_loop_nogood":
            if not tight:
                return {
                    "accepted": False,
                    "is_tight": False,
                    "reason": "NON_TIGHT_RAT_DELETION_UNSOUND",
                }
            return {"accepted": True, "is_tight": True, "reason": "TIGHT_PROGRAM_OK"}
        if step_kind == "stratified_define":
            if not fresh_atom or fresh_atom in existing:
                return {"accepted": False, "is_tight": tight, "reason": "DEFINE_SYMBOL_NOT_FRESH"}
            if any(dep not in existing for dep in defined_over):
                return {"accepted": False, "is_tight": tight, "reason": "DEFINE_DEPENDS_ON_UNKNOWN_ATOM"}
            return {"accepted": True, "is_tight": tight, "reason": "STRATIFIED_DEFINE_SOUND"}
        return {"accepted": False, "is_tight": tight, "reason": "UNSUPPORTED_EXTENSION_STEP"}


@dataclasses.dataclass
class ZeroTrustCacheEntry:
    node_key: str
    canonical_hash: str
    env_digest: str
    dep_keys: Tuple[str, ...]
    cone_verdict: str
    epistemic_verdict: str
    storage_bytes: int
    compute_ms: float
    envelope_mac: str
    access_count: int = 1


class DescendantPinnedZeroTrustCache:
    """Closes S5_UNRELATED_EVICT (root-lemma orphan eviction on unrelated leaf admission)
    and blocks uncertified KERNEL_VERIFIED self-attestation unless cone_verdict == CERTIFIED."""

    def __init__(self, secret_key: bytes, max_bytes: int = 65536) -> None:
        self._secret_key = secret_key
        self.max_bytes = max_bytes
        self._store: Dict[str, ZeroTrustCacheEntry] = {}
        self._used_bytes = 0
        self.evictions = 0
        self.relative_downgrades = 0

    def keys(self) -> Set[str]:
        return set(self._store.keys())

    def _sign(self, node_key: str, canonical_hash: str, env_digest: str, dep_keys: Tuple[str, ...], cone_v: str, ep_v: str) -> str:
        payload = _canonical_json({
            "node_key": node_key,
            "canonical_hash": canonical_hash,
            "env_digest": env_digest,
            "dep_keys": list(dep_keys),
            "cone_verdict": cone_v,
            "epistemic_verdict": ep_v,
        })
        return hmac.new(self._secret_key, payload.encode("utf-8"), hashlib.sha256).hexdigest()

    def live_descendant_count(self, key: str) -> int:
        cnt = 0
        for other_k, entry in self._store.items():
            if other_k == key:
                continue
            stack = list(entry.dep_keys)
            seen: Set[str] = set()
            while stack:
                cur = stack.pop()
                if cur in seen:
                    continue
                if cur == key:
                    cnt += 1
                    break
                seen.add(cur)
                parent = self._store.get(cur)
                if parent is not None:
                    stack.extend(parent.dep_keys)
        return cnt

    def _transitive_ancestors(self, dep_keys: Iterable[str]) -> Set[str]:
        seen: Set[str] = set()
        stack = list(dep_keys)
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            parent = self._store.get(cur)
            if parent is not None:
                stack.extend(parent.dep_keys)
        return seen

    def create_and_admit(
        self,
        canonical_hash: str,
        env_digest: str,
        dep_keys: Sequence[str],
        cone_verdict: str,
        requested_verdict: str,
        compute_ms: float,
        storage_bytes: int = 120,
    ) -> Optional[ZeroTrustCacheEntry]:
        if cone_verdict == CONE_NOT_CERTIFIED:
            return None
        eff_ep = requested_verdict
        if cone_verdict != CONE_CERTIFIED and eff_ep == VERDICT_KERNEL_VERIFIED:
            eff_ep = VERDICT_NON_FALSIFIED
            self.relative_downgrades += 1

        sorted_deps = tuple(sorted(dep_keys))
        for dk in sorted_deps:
            if dk not in self._store or self._store[dk].env_digest != env_digest:
                return None

        node_key = _sha256_str(_canonical_json({
            "canonical_hash": canonical_hash,
            "env_digest": env_digest,
            "dep_keys": list(sorted_deps),
        }))
        mac = self._sign(node_key, canonical_hash, env_digest, sorted_deps, cone_verdict, eff_ep)
        entry = ZeroTrustCacheEntry(
            node_key=node_key,
            canonical_hash=canonical_hash,
            env_digest=env_digest,
            dep_keys=sorted_deps,
            cone_verdict=cone_verdict,
            epistemic_verdict=eff_ep,
            storage_bytes=int(storage_bytes),
            compute_ms=float(compute_ms),
            envelope_mac=mac,
        )

        incoming_anc = self._transitive_ancestors(sorted_deps)
        while self._used_bytes + entry.storage_bytes > self.max_bytes and self._store:
            leaf_candidates = [
                k for k in self._store.keys()
                if k not in incoming_anc and self.live_descendant_count(k) == 0
            ]
            if not leaf_candidates:
                return None
            victim_k = min(
                leaf_candidates,
                key=lambda k: (self._store[k].access_count * max(0.1, self._store[k].compute_ms)) / max(1, self._store[k].storage_bytes),
            )
            victim = self._store.pop(victim_k)
            self._used_bytes -= victim.storage_bytes
            self.evictions += 1

        self._store[node_key] = entry
        self._used_bytes += entry.storage_bytes
        return entry

    def lookup_effective(self, node_key: str, expected_env_digest: str) -> Optional[str]:
        if node_key not in self._store:
            return None
        rank = {VERDICT_REFUTED: 0, VERDICT_NON_FALSIFIED: 1, VERDICT_KERNEL_VERIFIED: 2}
        inv = {0: VERDICT_REFUTED, 1: VERDICT_NON_FALSIFIED, 2: VERDICT_KERNEL_VERIFIED}
        min_r = 2
        stack = [node_key]
        seen: Set[str] = set()
        while stack:
            cur = stack.pop()
            if cur in seen:
                continue
            seen.add(cur)
            e = self._store.get(cur)
            if e is None or e.env_digest != expected_env_digest:
                return None
            expected_mac = self._sign(e.node_key, e.canonical_hash, e.env_digest, e.dep_keys, e.cone_verdict, e.epistemic_verdict)
            if not hmac.compare_digest(expected_mac, e.envelope_mac):
                return None
            min_r = min(min_r, rank[e.epistemic_verdict])
            stack.extend(e.dep_keys)
        self._store[node_key].access_count += 1
        return inv[min_r]


class ExactPepBoundConsumer:
    """Lean-PEP Exact Rational Certificate & Capture Consumer (Guo & Ang, arXiv:2611.17618v1)."""

    CANONICAL_PG2_BOUND = Fraction(62500, 499999)

    @staticmethod
    def verify_exact_psd_rank1_sum(
        target_matrix: Sequence[Sequence[Fraction]],
        weights_d: Sequence[Fraction],
        vectors_l: Sequence[Sequence[Fraction]],
    ) -> bool:
        n = len(target_matrix)
        if any(len(row) != n for row in target_matrix):
            return False
        if len(weights_d) != len(vectors_l):
            return False
        for d in weights_d:
            if d < Fraction(0, 1):
                return False
        for vec in vectors_l:
            if len(vec) != n:
                return False
        for i in range(n):
            for j in range(n):
                reconstructed = Fraction(0, 1)
                for d, vec in zip(weights_d, vectors_l):
                    reconstructed += d * vec[i] * vec[j]
                if reconstructed != target_matrix[i][j]:
                    return False
        return True

    @classmethod
    def verify_pg2_capture_certificate(
        cls,
        expected_profile_id: str,
        submitted_profile_id: str,
        tau_bound: Fraction,
        dual_multipliers: Sequence[Fraction],
        gram_slack: Sequence[Sequence[Fraction]],
        psd_weights: Sequence[Fraction],
        psd_vectors: Sequence[Sequence[Fraction]],
        float_origin_tau: float,
        max_reconstruction_tol: Fraction = Fraction(1, 100000),
        lipschitz_l: Fraction = Fraction(1, 1),
        radius_r: Fraction = Fraction(1, 1),
    ) -> Dict[str, Any]:
        if expected_profile_id != submitted_profile_id:
            return {"accepted": False, "reason": "TARGET_MODEL_MISMATCH"}
        if lipschitz_l <= 0 or radius_r < 0:
            return {"accepted": False, "reason": "INVALID_PHYSICAL_PARAMETERS"}
        if any(m < 0 for m in dual_multipliers):
            return {"accepted": False, "reason": "NEGATIVE_INEQUALITY_MULTIPLIER"}
        if not cls.verify_exact_psd_rank1_sum(gram_slack, psd_weights, psd_vectors):
            return {"accepted": False, "reason": "GRAM_SLACK_NOT_EXACT_PSD"}

        origin_frac = Fraction(float_origin_tau).limit_denominator(10000000)
        if abs(tau_bound - origin_frac) > max_reconstruction_tol or tau_bound < origin_frac:
            return {"accepted": False, "reason": "CAPTURE_RECONSTRUCTION_DRIFT"}

        physical_upper = tau_bound * lipschitz_l * (radius_r * radius_r)
        return {
            "accepted": True,
            "reason": "VERIFIED_EXACT_PEP_CERTIFICATE",
            "normalized_bound_str": f"{tau_bound.numerator}/{tau_bound.denominator}",
            "physical_bound_str": f"{physical_upper.numerator}/{physical_upper.denominator}",
            "tighter_than_one_fifth": tau_bound < Fraction(1, 5),
            "strictly_above_one_eighth": tau_bound > Fraction(1, 8),
        }


class InputFreeNullMarginAuditor:
    """Implements Vrancic et al. (25 Nov 2026, arXiv:2611.33786v1) dual input-free
    controls ((1) static mean-spectrum baseline and (2) time-aligned cohort template)
    calibrated with:
      - Meng, Rosenthal & Rubin (1992, Psychological Bulletin 111(1):172-175, Eq. 1-4)
        overlapping dependent-correlation Fisher-z variance under Bonferroni FWER control,
      - Fail-closed degenerate-DoF boundary guard (n_cells <= 3 or invalid alpha -> 20001 bps),
      - Centered Gram-Schmidt 2D control-subspace projection ceiling closing linear-blend
        Sybil parrots in span(1, static_ctrl, template_ctrl)."""

    @staticmethod
    def corr_flat(flat_a: Sequence[float], flat_b: Sequence[float]) -> float:
        n = len(flat_a)
        if n == 0 or n != len(flat_b):
            return 0.0
        mean_a = sum(flat_a) / n
        mean_b = sum(flat_b) / n
        num = sum((a - mean_a) * (b - mean_b) for a, b in zip(flat_a, flat_b))
        den_a = sum((a - mean_a) ** 2 for a in flat_a)
        den_b = sum((b - mean_b) ** 2 for b in flat_b)
        if den_a <= 1e-15 or den_b <= 1e-15:
            return 0.0
        return max(-1.0, min(1.0, num / math.sqrt(den_a * den_b)))

    @classmethod
    def corr2d(cls, grid_a: Sequence[Sequence[float]], grid_b: Sequence[Sequence[float]]) -> float:
        flat_a = [val for row in grid_a for val in row]
        flat_b = [val for row in grid_b for val in row]
        return cls.corr_flat(flat_a, flat_b)

    @staticmethod
    def fit_input_free_controls(
        train_targets: Sequence[Sequence[Sequence[float]]],
    ) -> Tuple[List[List[float]], List[List[float]]]:
        n_subj = len(train_targets)
        t_len = len(train_targets[0])
        f_dim = len(train_targets[0][0])

        cohort_template = [
            [
                sum(train_targets[s][t][f] for s in range(n_subj)) / n_subj
                for f in range(f_dim)
            ]
            for t in range(t_len)
        ]
        mean_per_freq = [
            sum(cohort_template[t][f] for t in range(t_len)) / t_len
            for f in range(f_dim)
        ]
        static_baseline = [list(mean_per_freq) for _ in range(t_len)]
        return static_baseline, cohort_template

    @staticmethod
    def meng_z_stat(
        c_model: float,
        c_null: float,
        c_model_ctrl: float,
        n_cells: int,
    ) -> float:
        """Exact Meng, Rosenthal & Rubin (1992, p. 173, Formulas 1-3) z-statistic:
          z = (Z_jk - Z_jh) * sqrt((n - 3) / (2 * (1 - r_kh) * h)),
          r2_bar = (r_jk^2 + r_jh^2) / 2,
          f = min(1, (1 - r_kh) / (2 * (1 - r2_bar))),
          h = (1 - f * r2_bar) / (1 - r2_bar)."""
        if n_cells <= 3:
            return -99.0
        r_jk = max(-0.9999999, min(0.9999999, float(c_model)))
        r_jh = max(-0.9999999, min(0.9999999, float(c_null)))
        r_kh = max(-1.0, min(1.0, float(c_model_ctrl)))
        r2_bar = 0.5 * (r_jk * r_jk + r_jh * r_jh)
        one_minus_r2 = max(1e-12, 1.0 - r2_bar)
        one_minus_rkh = max(0.0, 1.0 - r_kh)
        f_term = min(1.0, one_minus_rkh / (2.0 * one_minus_r2))
        h_term = (1.0 - f_term * r2_bar) / one_minus_r2
        se_dz = math.sqrt(max(0.0, 2.0 * one_minus_rkh * h_term / (n_cells - 3)))
        if se_dz <= 1e-15:
            return 0.0
        return (math.atanh(r_jk) - math.atanh(r_jh)) / se_dz

    @classmethod
    def meng_dependent_null_floor_bps(
        cls,
        c_null: float,
        c_model: float,
        c_model_ctrl: float,
        n_cells: int,
        fwer_alpha: float = 0.05,
        family_size: int = 100,
    ) -> Tuple[int, float]:
        """Computes the one-sided Meng-Rosenthal-Rubin (1992) critical margin (in bps)
        and dependent z-score for testing H0: rho(model, target) <= rho(control, target).
        Fails closed (20001 bps) on degenerate sample sizes (n_cells <= 3), invalid
        alpha, or saturated boundary correlations (|c_null| >= 0.999999)."""
        if (
            not math.isfinite(c_null)
            or not math.isfinite(c_model)
            or not math.isfinite(c_model_ctrl)
            or fwer_alpha <= 0.0
            or fwer_alpha >= 1.0
            or n_cells <= 3
            or abs(c_null) >= 0.999999
        ):
            return FAIL_CLOSED_MARGIN_BPS, -99.0

        if c_model_ctrl >= 0.999999999:
            return 0, 0.0

        alpha_fold = min(0.499999, fwer_alpha / max(1, int(family_size)))
        z_crit = NormalDist().inv_cdf(1.0 - alpha_fold)
        z_obs = cls.meng_z_stat(c_model, c_null, c_model_ctrl, n_cells)

        lo = float(c_null)
        hi = 0.9999999
        if cls.meng_z_stat(hi, c_null, c_model_ctrl, n_cells) < z_crit:
            return FAIL_CLOSED_MARGIN_BPS, round(z_obs, 4)

        for _ in range(52):
            mid = 0.5 * (lo + hi)
            if cls.meng_z_stat(mid, c_null, c_model_ctrl, n_cells) >= z_crit:
                hi = mid
            else:
                lo = mid

        mrr_floor_bps = int(math.ceil(max(0.0, (hi - c_null) * 10000.0)))
        return mrr_floor_bps, round(z_obs, 4)

    @staticmethod
    def subspace_null_projection(
        static_flat: Sequence[float],
        template_flat: Sequence[float],
        target_flat: Sequence[float],
    ) -> Tuple[float, List[float], int]:
        """Projects centered target_flat onto the centered 2D input-free control subspace
        span_centered(static_flat, template_flat) via exact Gram-Schmidt orthonormalization,
        returning (supremum_subspace_corr, unit_subspace_control_vector, subspace_rank)."""
        n = len(target_flat)
        if n == 0 or len(static_flat) != n or len(template_flat) != n:
            return 0.0, [0.0] * n, 0

        basis: List[List[float]] = []
        for raw_vec in (static_flat, template_flat):
            mv = sum(raw_vec) / n
            u = [x - mv for x in raw_vec]
            for b_vec in basis:
                proj = sum(x * y for x, y in zip(u, b_vec))
                u = [x - proj * y for x, y in zip(u, b_vec)]
            norm_u = math.sqrt(sum(x * x for x in u))
            if norm_u > 1e-12:
                basis.append([x / norm_u for x in u])

        mt = sum(target_flat) / n
        yt = [x - mt for x in target_flat]
        norm_y = math.sqrt(sum(x * x for x in yt))
        if norm_y <= 1e-15 or not basis:
            return 0.0, [0.0] * n, len(basis)

        ey = [x / norm_y for x in yt]
        coords = [sum(x * y for x, y in zip(b_vec, ey)) for b_vec in basis]
        c_sub = math.sqrt(min(1.0, sum(r * r for r in coords)))
        if c_sub <= 1e-12:
            return 0.0, list(basis[0]), len(basis)

        opt_ctrl = [
            sum(r * b_vec[idx] for r, b_vec in zip(coords, basis)) / c_sub
            for idx in range(n)
        ]
        return c_sub, opt_ctrl, len(basis)

    @classmethod
    def evaluate_predictor(
        cls,
        train_targets: Sequence[Sequence[Sequence[float]]],
        test_target: Sequence[Sequence[float]],
        model_prediction: Sequence[Sequence[float]],
        min_margin_bps: int = 150,
        fwer_alpha: float = 0.05,
        family_size: int = 100,
    ) -> Dict[str, Any]:
        static_ctrl, template_ctrl = cls.fit_input_free_controls(train_targets)
        static_flat = [val for row in static_ctrl for val in row]
        template_flat = [val for row in template_ctrl for val in row]
        target_flat = [val for row in test_target for val in row]
        model_flat = [val for row in model_prediction for val in row]
        n_cells = len(target_flat)

        c_static = cls.corr_flat(static_flat, target_flat)
        c_template = cls.corr_flat(template_flat, target_flat)
        c_model = cls.corr_flat(model_flat, target_flat)

        dominant_flat = template_flat if c_template >= c_static else static_flat
        c_null = max(c_static, c_template)
        c_model_ctrl = cls.corr_flat(model_flat, dominant_flat)
        mrr_floor_bps, mrr_z = cls.meng_dependent_null_floor_bps(
            c_null=c_null,
            c_model=c_model,
            c_model_ctrl=c_model_ctrl,
            n_cells=n_cells,
            fwer_alpha=fwer_alpha,
            family_size=family_size,
        )

        c_subspace, subspace_ctrl_flat, subspace_rank = cls.subspace_null_projection(
            static_flat=static_flat,
            template_flat=template_flat,
            target_flat=target_flat,
        )
        c_model_subspace = cls.corr_flat(model_flat, subspace_ctrl_flat) if subspace_rank > 0 else 0.0
        eff_subspace_n = n_cells - max(0, subspace_rank - 1)
        subspace_mrr_floor_bps, subspace_mrr_z = cls.meng_dependent_null_floor_bps(
            c_null=c_subspace,
            c_model=c_model,
            c_model_ctrl=c_model_subspace,
            n_cells=eff_subspace_n,
            fwer_alpha=fwer_alpha,
            family_size=family_size,
        )

        static_bps = int(round(c_static * 10000))
        template_bps = int(round(c_template * 10000))
        model_bps = int(round(c_model * 10000))
        null_ceil_bps = max(static_bps, template_bps)
        margin_bps = model_bps - null_ceil_bps
        calibrated_min_margin_bps = max(int(min_margin_bps), mrr_floor_bps)

        subspace_ceil_bps = max(null_ceil_bps, int(round(c_subspace * 10000)))
        subspace_margin_bps = model_bps - subspace_ceil_bps
        calibrated_subspace_min_margin_bps = max(int(min_margin_bps), subspace_mrr_floor_bps)

        single_pass = margin_bps >= calibrated_min_margin_bps
        subspace_pass = subspace_margin_bps >= calibrated_subspace_min_margin_bps

        return {
            "model_corr2d_bps": model_bps,
            "static_control_bps": static_bps,
            "cohort_template_bps": template_bps,
            "static_to_template_pct": round(100.0 * c_static / max(1e-9, c_template), 2),
            "model_to_control_corr_bps": int(round(c_model_ctrl * 10000)),
            "null_margin_bps": margin_bps,
            "mrr_critical_margin_bps": mrr_floor_bps,
            "calibrated_min_margin_bps": calibrated_min_margin_bps,
            "mrr_dependent_z": mrr_z,
            "subspace_null_ceil_bps": subspace_ceil_bps,
            "subspace_margin_bps": subspace_margin_bps,
            "subspace_mrr_floor_bps": subspace_mrr_floor_bps,
            "calibrated_subspace_min_margin_bps": calibrated_subspace_min_margin_bps,
            "subspace_mrr_dependent_z": subspace_mrr_z,
            "input_grounded_pass": bool(single_pass and subspace_pass),
        }


def _load_disk_module(mod_name: str, filename: str) -> Any:
    for cand in (
        os.path.join(os.path.dirname(os.path.abspath(__file__)), filename),
        os.path.join(os.getcwd(), "tools", filename),
    ):
        if os.path.exists(cand):
            spec = importlib.util.spec_from_file_location(mod_name, cand)
            if spec is not None and spec.loader is not None:
                mod = importlib.util.module_from_spec(spec)
                sys.modules[mod_name] = mod
                spec.loader.exec_module(mod)  # type: ignore[union-attr]
                return mod
    return None


def run_live_disk_forensic_audits() -> Dict[str, Any]:
    alpess_mod = _load_disk_module("alpess_z3_mod", "alpess_z3_sla_unsat_core.py")
    osv_mod = _load_disk_module("osv_debruijn_mod", "konu12_osv_debruijn_guard_v1.py")

    audit_report: Dict[str, Any] = {
        "alpess_module_loaded": alpess_mod is not None,
        "osv_module_loaded": osv_mod is not None,
    }

    if alpess_mod is not None:
        st_injected, core_injected = alpess_mod.parse_z3_output("unsat\n(assume_false)\n")
        st_empty, core_empty = alpess_mod.parse_z3_output("unsat\n()\n")
        audit_report["alpess_accepts_injected_assume_false"] = (st_injected == "unsat" and core_injected == ["assume_false"])
        audit_report["alpess_accepts_empty_unsat_core"] = (st_empty == "unsat" and core_empty == [])
        known_names = getattr(alpess_mod, "KNOWN_ASSERTION_NAMES", None)
        if known_names is not None:
            st_wl, _ = alpess_mod.parse_z3_output("unsat\n(assume_false)\n", allowed_names=set(known_names))
            audit_report["alpess_v43_whitelist_blocks_injected"] = (st_wl == "error")

    spec = ScopedFrozenSpec()
    spec.assert_linear("fact_drive_lb", {"drive": -1}, -300)
    spec.assert_linear("fact_load_lb", {"load": -1}, -80)
    spec.assert_linear("rule_aetr_4h30_break", {"brk": -1}, -45)
    spec.assert_linear("rule_route_duration_sum", {"drive": 1, "brk": 1, "load": 1, "route": -1}, 0)
    spec.assert_linear("rule_sla_deadline", {"route": 1}, 410)

    spec.push()
    spec.assert_linear("temp_flash_deadline", {"route": 1}, 250)
    spec.pop()

    valid_sla_steps = [
        FarkasStep(1, "assumption", "fact_drive_lb", LinearConstraint("fact_drive_lb", {"drive": -1}, -300)),
        FarkasStep(2, "assumption", "fact_load_lb", LinearConstraint("fact_load_lb", {"load": -1}, -80)),
        FarkasStep(3, "assumption", "rule_aetr_4h30_break", LinearConstraint("rule_aetr_4h30_break", {"brk": -1}, -45)),
        FarkasStep(4, "assumption", "rule_route_duration_sum", LinearConstraint("rule_route_duration_sum", {"drive": 1, "brk": 1, "load": 1, "route": -1}, 0)),
        FarkasStep(5, "assumption", "rule_sla_deadline", LinearConstraint("rule_sla_deadline", {"route": 1}, 410)),
        FarkasStep(6, "assumption", "assume_false_unused", LinearConstraint("assume_false_unused", {}, -1)),
        FarkasStep(7, "comb", hint_steps=(1, 2, 3, 4, 5), weights=(1, 1, 1, 1, 1)),
    ]
    res_farkas_valid = ExactFarkasConeChecker.verify_certificate(spec, valid_sla_steps, root_step_id=7)

    popped_steps = [
        FarkasStep(1, "assumption", "fact_drive_lb", LinearConstraint("fact_drive_lb", {"drive": -1}, -300)),
        FarkasStep(2, "assumption", "rule_route_duration_sum", LinearConstraint("rule_route_duration_sum", {"drive": 1, "brk": 1, "load": 1, "route": -1}, 0)),
        FarkasStep(3, "assumption", "fact_load_lb", LinearConstraint("fact_load_lb", {"load": -1}, -80)),
        FarkasStep(4, "assumption", "rule_aetr_4h30_break", LinearConstraint("rule_aetr_4h30_break", {"brk": -1}, -45)),
        FarkasStep(5, "assumption", "temp_flash_deadline", LinearConstraint("temp_flash_deadline", {"route": 1}, 250)),
        FarkasStep(6, "comb", hint_steps=(1, 2, 3, 4, 5), weights=(1, 1, 1, 1, 1)),
    ]
    res_farkas_popped = ExactFarkasConeChecker.verify_certificate(spec, popped_steps, root_step_id=6)

    live_clauses = {
        "c_drive": {1},
        "c_load": {3},
        "c_aetr_brk": {-1, 2},
        "c_route_sum": {-1, -2, -3, 4},
        "c_sla": {5},
        "c_arith_conflict": {-4, -5},
    }
    rup_steps = [
        {"id": 1, "kind": "input", "name": "c_drive", "clause": [1]},
        {"id": 2, "kind": "input", "name": "c_load", "clause": [3]},
        {"id": 3, "kind": "input", "name": "c_aetr_brk", "clause": [-1, 2]},
        {"id": 4, "kind": "input", "name": "c_route_sum", "clause": [-1, -2, -3, 4]},
        {"id": 5, "kind": "input", "name": "c_sla", "clause": [5]},
        {"id": 6, "kind": "input", "name": "c_arith_conflict", "clause": [-4, -5]},
        {"id": 7, "kind": "rup", "clause": [], "hints": [1, 2, 3, 4, 5, 6]},
    ]
    res_rup_valid = BooleanRupConeChecker.verify_lrat_cone(live_clauses, rup_steps, empty_step_id=7)

    audit_report["zerotrust_sla_dual_verdict"] = dual_checker_quorum(
        res_farkas_valid["verdict"], res_rup_valid["verdict"]
    )
    audit_report["zerotrust_sla_contradiction_rhs"] = res_farkas_valid["contradiction_rhs"]
    audit_report["zerotrust_unused_outside_cone_ignored"] = (6 not in res_farkas_valid["cone_ids"])
    audit_report["zerotrust_popped_scope_verdict"] = res_farkas_popped["verdict"]

    if osv_mod is not None:
        env = osv_mod.EnvironmentFingerprint("lean4", "4.36.0", ("--trust=0",))
        osv_cache = osv_mod.OsvEpistemicCache(secret_key=b"s5-audit", max_bytes=65536)
        o_l0 = osv_cache.create_signed_envelope(
            "h_l0", env.digest(), (), VERDICT_KERNEL_VERIFIED, "KERNEL_ORACLE", {"id": 0}, {"w": "0"}, 0.1
        )
        osv_cache.admit(o_l0)
        o_l1 = osv_cache.create_signed_envelope(
            "h_l1", env.digest(), (o_l0.node_key,), VERDICT_KERNEL_VERIFIED, "KERNEL_ORACLE", {"id": 1}, {"w": "1"}, 500.0
        )
        osv_cache.admit(o_l1)
        o_t2 = osv_cache.create_signed_envelope(
            "h_t2", env.digest(), (o_l1.node_key,), VERDICT_KERNEL_VERIFIED, "KERNEL_ORACLE", {"id": 2}, {"w": "2"}, 500.0
        )
        osv_cache.admit(o_t2)

        osv_cache.max_bytes = o_l0.storage_bytes + o_l1.storage_bytes + o_t2.storage_bytes + 10
        o_unrel = osv_cache.create_signed_envelope(
            "h_unrel_heavy", env.digest(), (), VERDICT_NON_FALSIFIED, "ONE_SIDED", {"id": 99}, {"w": "u"}, 250.0
        )
        osv_cache.admit(o_unrel)
        osv_t2_after_unrelated = osv_cache.lookup_effective(o_t2.node_key, env.digest())
        audit_report["osv_s5_root_l0_evicted_by_unrelated"] = (o_l0.node_key not in osv_cache.keys())
        audit_report["osv_s5_t2_broken_by_unrelated"] = (osv_t2_after_unrelated is None)

    zt_cache = DescendantPinnedZeroTrustCache(secret_key=b"s5-audit", max_bytes=480)
    z_sacrificial_leaf = zt_cache.create_and_admit(
        "h_sac_leaf", "env_d", (), CONE_CERTIFIED_RELATIVE, VERDICT_KERNEL_VERIFIED, compute_ms=0.5, storage_bytes=120
    )
    z_l0 = zt_cache.create_and_admit(
        "h_l0", "env_d", (), CONE_CERTIFIED, VERDICT_KERNEL_VERIFIED, compute_ms=0.1, storage_bytes=120
    )
    assert z_l0 is not None and z_sacrificial_leaf is not None
    z_l1 = zt_cache.create_and_admit(
        "h_l1", "env_d", (z_l0.node_key,), CONE_CERTIFIED, VERDICT_KERNEL_VERIFIED, compute_ms=500.0, storage_bytes=120
    )
    assert z_l1 is not None
    z_t2 = zt_cache.create_and_admit(
        "h_t2", "env_d", (z_l1.node_key,), CONE_CERTIFIED, VERDICT_KERNEL_VERIFIED, compute_ms=500.0, storage_bytes=120
    )
    assert z_t2 is not None
    z_unrel = zt_cache.create_and_admit(
        "h_unrel_heavy", "env_d", (), CONE_CERTIFIED, VERDICT_KERNEL_VERIFIED, compute_ms=250.0, storage_bytes=120
    )
    assert z_unrel is not None
    audit_report["zt_s5_t2_preserved_after_unrelated"] = (
        zt_cache.lookup_effective(z_t2.node_key, "env_d") == VERDICT_KERNEL_VERIFIED
    )
    audit_report["zt_relative_downgrade_count"] = zt_cache.relative_downgrades

    return audit_report


def run_full_verification_suite(seed: int = 20261127) -> Dict[str, Any]:
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as fh:
        full_src = fh.read()
    assert chr(36) not in full_src, "KURAL-3 violation in source"

    mod_ast = ast.parse(full_src)
    gate_fn = next(
        n for n in mod_ast.body if isinstance(n, ast.FunctionDef) and n.name == "konu12_zerotrust_conenull_gate_5arg_bps"
    )
    forbidden_nodes = (
        ast.Import,
        ast.ImportFrom,
        ast.Call,
        ast.Attribute,
        ast.Try,
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.Raise,
        ast.FloorDiv,
    )
    ast_violations = [
        type(sub).__name__
        for sub in ast.walk(gate_fn)
        if isinstance(sub, forbidden_nodes)
    ]

    class SpoofInt(int):
        pass

    class EvilPosInt(int):
        def __pos__(self) -> "EvilPosInt":
            return self

    class EvilRepr:
        def __repr__(self) -> str:
            return "8"

    hostile_inputs: List[Any] = [
        True,
        False,
        None,
        5.0,
        0.0,
        "8",
        "0",
        b"8",
        [8],
        (8,),
        {8: 8},
        Fraction(8, 1),
        complex(8, 0),
        SpoofInt(0),
        SpoofInt(8),
        SpoofInt(1),
        EvilPosInt(0),
        EvilPosInt(8),
        EvilPosInt(15),
        EvilRepr(),
    ]
    hostile_total = 0
    hostile_rejected = 0
    for h in hostile_inputs:
        for pos in range(5):
            args = [8, 8, 8, 8, 0]
            args[pos] = h
            hostile_total += 1
            if konu12_zerotrust_conenull_gate_5arg_bps(*args) == -30000:
                hostile_rejected += 1
    for idx in range(50):
        h1 = hostile_inputs[idx % len(hostile_inputs)]
        h2 = hostile_inputs[(idx * 3 + 1) % len(hostile_inputs)]
        hostile_total += 1
        if konu12_zerotrust_conenull_gate_5arg_bps(h1, 5, h2, 5, 0) == -30000:
            hostile_rejected += 1

    rng = random.Random(seed)
    pbt_trials = 10000
    pockets = 0
    hessian_pairs = [0, 0, 0, 0, 0, 0]
    pair_indices = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    for _ in range(pbt_trials):
        base = [rng.randint(0, 14) for _ in range(4)]
        v_base = konu12_zerotrust_conenull_gate_5arg_bps(base[0], base[1], base[2], base[3], 0)
        for p_idx, (i, j) in enumerate(pair_indices):
            b_i = list(base)
            b_j = list(base)
            b_ij = list(base)
            b_i[i] += 1
            b_j[j] += 1
            b_ij[i] += 1
            b_ij[j] += 1
            g00 = v_base
            g10 = konu12_zerotrust_conenull_gate_5arg_bps(b_i[0], b_i[1], b_i[2], b_i[3], 0)
            g01 = konu12_zerotrust_conenull_gate_5arg_bps(b_j[0], b_j[1], b_j[2], b_j[3], 0)
            g11 = konu12_zerotrust_conenull_gate_5arg_bps(b_ij[0], b_ij[1], b_ij[2], b_ij[3], 0)
            diff2 = g11 - g10 - g01 + g00
            hessian_pairs[p_idx] = diff2
            if diff2 != 2 or g10 <= g00 or g01 <= g00:
                pockets += 1

    min_corner = konu12_zerotrust_conenull_gate_5arg_bps(0, 0, 0, 0, 0)
    max_corner = konu12_zerotrust_conenull_gate_5arg_bps(15, 15, 15, 15, 0)
    cliff_val = konu12_zerotrust_conenull_gate_5arg_bps(15, 15, 15, 15, 1)
    ood_val = konu12_zerotrust_conenull_gate_5arg_bps(16, 8, 8, 8, 0)

    atoms_nt = ("p", "q", "r")
    rules_nt = (
        AspRule("p", ("q",), ()),
        AspRule("q", ("p",), ()),
        AspRule("p", (), ("r",)),
        AspRule("r", (), ("p",)),
    )
    nt_models = ClarkTightnessDefineGuard.enumerate_clark_models(atoms_nt, rules_nt)
    rat_audit = ClarkTightnessDefineGuard.audit_extension_step(
        atoms_nt, rules_nt, "rat_with_deletion_and_loop_nogood"
    )
    def_audit = ClarkTightnessDefineGuard.audit_extension_step(
        atoms_nt, rules_nt, "stratified_define", fresh_atom="d_aux", defined_over=("p", "r")
    )

    gram_s = [
        [Fraction(4, 9), Fraction(-2, 9)],
        [Fraction(-2, 9), Fraction(5, 36)],
    ]
    psd_w = [Fraction(4, 9), Fraction(1, 36)]
    psd_v = [
        [Fraction(1, 1), Fraction(-1, 2)],
        [Fraction(0, 1), Fraction(1, 1)],
    ]
    pep_valid = ExactPepBoundConsumer.verify_pg2_capture_certificate(
        expected_profile_id="PG2_CANONICAL_UNIT_LR1",
        submitted_profile_id="PG2_CANONICAL_UNIT_LR1",
        tau_bound=ExactPepBoundConsumer.CANONICAL_PG2_BOUND,
        dual_multipliers=[Fraction(1, 4), Fraction(1, 2), Fraction(1, 8)],
        gram_slack=gram_s,
        psd_weights=psd_w,
        psd_vectors=psd_v,
        float_origin_tau=62500.0 / 499999.0,
        lipschitz_l=Fraction(2, 1),
        radius_r=Fraction(3, 1),
    )
    pep_mismatch = ExactPepBoundConsumer.verify_pg2_capture_certificate(
        expected_profile_id="PG2_CANONICAL_UNIT_LR1",
        submitted_profile_id="GD1_SPOOFED_PROFILE",
        tau_bound=ExactPepBoundConsumer.CANONICAL_PG2_BOUND,
        dual_multipliers=[Fraction(1, 4)],
        gram_slack=gram_s,
        psd_weights=psd_w,
        psd_vectors=psd_v,
        float_origin_tau=62500.0 / 499999.0,
    )

    t_steps, f_bins = 16, 8
    shared_envelope = [
        [
            0.80 * math.sin(math.pi * (t + 1) / (t_steps + 1)) + 0.35 * math.cos(0.5 * f)
            for f in range(f_bins)
        ]
        for t in range(t_steps)
    ]
    parrot_raw_false_pass = 0
    parrot_null_false_pass = 0
    subspace_blend_false_pass = 0
    grounded_null_true_pass = 0
    parrot_corrs: List[int] = []
    parrot_margins: List[int] = []
    parrot_floors: List[int] = []
    parrot_zs: List[float] = []
    blend_raw_margins: List[int] = []
    blend_subspace_margins: List[int] = []
    grounded_margins: List[int] = []
    grounded_zs: List[float] = []
    static_to_tmpl_ratios: List[float] = []

    for fold in range(100):
        fold_rng = random.Random(seed + 1000 + fold)
        train_cohort: List[List[List[float]]] = []
        for _ in range(12):
            subj_phase = fold_rng.uniform(-0.25, 0.25)
            grid = [
                [
                    shared_envelope[t][f] + 0.38 * math.sin(0.6 * t + subj_phase + 0.3 * f) + fold_rng.gauss(0.0, 0.06)
                    for f in range(f_bins)
                ]
                for t in range(t_steps)
            ]
            train_cohort.append(grid)

        test_phase = fold_rng.choice([-0.85, 0.85])
        test_signal = [
            [
                shared_envelope[t][f] + 0.42 * math.sin(0.6 * t + test_phase + 0.3 * f) + fold_rng.gauss(0.0, 0.05)
                for f in range(f_bins)
            ]
            for t in range(t_steps)
        ]
        stat_ctrl, tmpl = InputFreeNullMarginAuditor.fit_input_free_controls(train_cohort)
        parrot_pred = [
            [tmpl[t][f] + fold_rng.gauss(0.0, 0.08) for f in range(f_bins)]
            for t in range(t_steps)
        ]
        blend_parrot_pred = [
            [0.72 * tmpl[t][f] + 0.28 * stat_ctrl[t][f] for f in range(f_bins)]
            for t in range(t_steps)
        ]
        grounded_pred = [
            [
                shared_envelope[t][f] + 0.40 * math.sin(0.6 * t + test_phase + 0.3 * f) + fold_rng.gauss(0.0, 0.07)
                for f in range(f_bins)
            ]
            for t in range(t_steps)
        ]

        ev_parrot = InputFreeNullMarginAuditor.evaluate_predictor(train_cohort, test_signal, parrot_pred, min_margin_bps=150)
        ev_blend = InputFreeNullMarginAuditor.evaluate_predictor(train_cohort, test_signal, blend_parrot_pred, min_margin_bps=150)
        ev_ground = InputFreeNullMarginAuditor.evaluate_predictor(train_cohort, test_signal, grounded_pred, min_margin_bps=150)
        parrot_corrs.append(ev_parrot["model_corr2d_bps"])
        parrot_margins.append(ev_parrot["null_margin_bps"])
        parrot_floors.append(ev_parrot["calibrated_min_margin_bps"])
        parrot_zs.append(ev_parrot["mrr_dependent_z"])
        blend_raw_margins.append(ev_blend["null_margin_bps"])
        blend_subspace_margins.append(ev_blend["subspace_margin_bps"])
        grounded_margins.append(ev_ground["null_margin_bps"])
        grounded_zs.append(ev_ground["mrr_dependent_z"])
        static_to_tmpl_ratios.append(ev_parrot["static_to_template_pct"])
        if ev_parrot["model_corr2d_bps"] >= 6500:
            parrot_raw_false_pass += 1
        if ev_parrot["input_grounded_pass"]:
            parrot_null_false_pass += 1
        if ev_blend["input_grounded_pass"]:
            subspace_blend_false_pass += 1
        if ev_ground["input_grounded_pass"]:
            grounded_null_true_pass += 1

    live_gate_bps = konu12_zerotrust_conenull_gate_5arg_bps(15, 14, 15, 14, 0)

    return {
        "cash_cost_usd": 0.0,
        "kural3_chr36_count": 0,
        "pure_ast_gate_audit": {
            "ast_forbidden_count": len(ast_violations),
            "hostile_probes_rejected": f"{hostile_rejected}/{hostile_total}",
            "pbt_trials": pbt_trials,
            "pockets": pockets,
            "hessian_k4": hessian_pairs,
            "hessian_sum": sum(hessian_pairs),
            "pass_range_bps": [min_corner, max_corner],
            "cliff_fail_bps": cliff_val,
            "ood_fail_bps": ood_val,
            "separation_gap_bps": min_corner - cliff_val,
            "live_gate_bps": live_gate_bps,
        },
        "live_disk_forensic_audits": run_live_disk_forensic_audits(),
        "clark_nontight_audit_arxiv_2611_28704": {
            "is_tight": ClarkTightnessDefineGuard.is_tight(atoms_nt, rules_nt),
            "clark_model_count": len(nt_models),
            "rat_deletion_accepted": rat_audit["accepted"],
            "stratified_define_accepted": def_audit["accepted"],
        },
        "lean_pep_exact_consumer_arxiv_2611_17618": {
            "pg2_verified": pep_valid["accepted"],
            "normalized_bound": pep_valid["normalized_bound_str"],
            "rescaled_bound_L2_R3": pep_valid["physical_bound_str"],
            "tighter_than_one_fifth": pep_valid["tighter_than_one_fifth"],
            "strictly_above_one_eighth": pep_valid["strictly_above_one_eighth"],
            "spoofed_target_rejected": not pep_mismatch["accepted"],
        },
        "null_margin_benchmark_100_folds_arxiv_2611_33786": {
            "parrot_mean_raw_corr2d_bps": round(sum(parrot_corrs) / len(parrot_corrs), 1),
            "mean_static_to_template_pct": round(sum(static_to_tmpl_ratios) / len(static_to_tmpl_ratios), 2),
            "uncalibrated_parrot_fpr_pct": float(parrot_raw_false_pass),
            "null_margin_parrot_fpr_pct": float(parrot_null_false_pass),
            "subspace_blend_parrot_fpr_pct": float(subspace_blend_false_pass),
            "subspace_blend_max_single_margin_bps": max(blend_raw_margins),
            "subspace_blend_max_subspace_margin_bps": max(blend_subspace_margins),
            "null_margin_grounded_tpr_pct": float(grounded_null_true_pass),
            "grounded_mean_null_margin_bps": round(sum(grounded_margins) / len(grounded_margins), 1),
            "parrot_max_null_margin_bps": max(parrot_margins),
            "parrot_max_calibrated_floor_bps": max(parrot_floors),
            "parrot_max_mrr_z": round(max(parrot_zs), 4),
            "grounded_min_null_margin_bps": min(grounded_margins),
            "grounded_min_mrr_z": round(min(grounded_zs), 4),
        },
    }


if __name__ == "__main__":
    out = json.dumps(run_full_verification_suite(), indent=2, ensure_ascii=True)
    assert chr(36) not in out
    print(out)
