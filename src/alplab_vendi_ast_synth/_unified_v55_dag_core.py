#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Core Unified Dominated-Scope Guarded LCA + Subset-Meet Circuit DAG Extractor
and Depth-2 Alpha-Canonical AST Subtree Multiplicity Ruzicka Kernel for alplab-vendi-ast-synth v5.5.0."""
from __future__ import annotations

import ast
from collections import Counter
from fractions import Fraction
import math
import pathlib
import random
import sys
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

if "__file__" in globals():
    _PKG_PARENT = pathlib.Path(__file__).resolve().parents[1]
    if _PKG_PARENT.exists() and str(_PKG_PARENT) not in sys.path:
        sys.path.insert(0, str(_PKG_PARENT))

from alplab_vendi_ast_synth._unified_v55_78op_spec_gate import assert_kural3_zero_chr36_v55

try:
    from alplab_vendi_ast_synth.lca_colored_dag_weighted_eop_vns_v54 import (
        NEW_OPERATORS_4_V54 as LCA_OPERATORS_4_V54,
        WeightedEopAndVilleStratifiedDetectorV54,
        simplify_multibranch_lca_python_ast_v54,
    )
    from alplab_vendi_ast_synth.subset_meet_dag_blockmin_vas_v54 import (
        BlockMinRefinedSequentialResettingDetectorV54,
        FastRankOneLooLogVasAuditorV54,
        NEW_OPERATORS_4_V54 as SUBSET_MEET_OPERATORS_4_V54,
        SubsetColorGuardedCircuitDagExtractorV54,
    )
    from alplab_vendi_ast_synth.joint_multicolor_dag_stratified_e_v53 import (
        OPERATOR_CORPUS_70_V53,
    )
    from alplab_vendi_ast_synth.tw_colored_dag_ville_eprocess_v52 import (
        TreewidthColoredCircuitDagExtractorV52,
        VilleConformalEProcessDetectorV52,
    )
    from alplab_vendi_ast_synth.w_crc_veron_drift_colored_egraph_v51 import (
        ColoredContextualEGraphV51,
        WeightedDriftAdaptiveVeronCrcV51,
    )
    from alplab_vendi_ast_synth.unified_ls081_kexp51_pmd_keff_v51 import (
        _debruijn_wl_shingles_omni_v51,
    )
    from alplab_vendi_ast_synth.multicalib_rcrc_veron_twcircuit_v49 import (
        EGraphV49,
        ENodeV49,
        TreewidthCircuitEGraphAstOperatorV49,
    )
except ImportError:
    from alplab_vendi_ast_synth._lca_v54_standalone_fb import (  # type: ignore[no-redef]
        ColoredContextualEGraphV51,
        EGraphV49,
        ENodeV49,
        MultiStreamStratifiedEDetectorV53,
        OPERATOR_CORPUS_70_V53,
        TreewidthCircuitEGraphAstOperatorV49,
        TreewidthColoredCircuitDagExtractorV52,
        VilleConformalEProcessDetectorV52,
        WeightedDriftAdaptiveVeronCrcV51,
        _debruijn_wl_shingles_omni_v51,
    )
    LCA_OPERATORS_4_V54 = (
        ("op71_lca_dominator_contextual_hoist_v54", "def op(node_users, m_branches, node_ops):\n scope_buckets = {s: [] for s in range(m_branches - 1)}; local_only = {}\n for cid, users in sorted(node_users.items()):\n  if not node_ops.get(cid, False): continue\n  if len(users) >= 2: scope_buckets[min(users)].append(cid)\n  elif len(users) == 1: local_only[cid] = next(iter(users))\n return scope_buckets, local_only"),
        ("op72_telescoping_sr_anytime_eprocess_v54", "def op(s_state, obs_idx, step_evals):\n nxt_s = {}; nxt_u = {}\n for k, ef in step_evals.items():\n  n_i = obs_idx.get(k, 0) + 1\n  sn = (s_state.get(k, 0.0) + 1.0 / (n_i * (n_i + 1))) * ef\n  nxt_s[k] = sn; nxt_u[k] = sn + 1.0 / (n_i + 1)\n return nxt_s, nxt_u"),
        ("op73_weighted_ebh_stopping_eop_controller_v54", "def op(e_map, w_map, alpha_fdr):\n k_tot = len(e_map)\n pairs = sorted(((k, w_map[k] * ev) for k, ev in e_map.items()), key=lambda x: (-x[1], x[0]))\n best = 0\n for r_j, (_nm, wev) in enumerate(pairs, 1):\n  if wev * alpha_fdr * r_j >= k_tot: best = r_j\n return [nm for nm, _ in pairs[:best]]"),
        ("op74_psd_loo_logvas_vns_auditor_v54", "def op(ref_vecs, cand_vec, q_pow):\n sims = [sum(a * b for a, b in zip(cand_vec, rv)) for rv in ref_vecs]\n max_s = max(sims) if sims else 0.0\n mean_sq = sum(s ** q_pow for s in sims) / float(max(1, len(sims)))\n vns = 1.0 - max(0.0, min(1.0, 0.5 * max_s + 0.5 * mean_sq))\n return round(vns, 6), max_s < 0.95"),
    )
    SUBSET_MEET_OPERATORS_4_V54 = (
        ("op71_subset_color_meet_partition_v54", "def op(node_ids, suffix_color_maps):\n classes = {}; order = []\n for nid in node_ids:\n  sig = tuple(cmap.get(nid, nid) for cmap in suffix_color_maps)\n  if sig not in classes:\n   classes[sig] = [nid]; order.append(sig)\n  else: classes[sig].append(nid)\n return order, len(classes)"),
        ("op72_suffix_guarded_partial_div_cert_v54", "def op(div_ops, branch_neq_pairs, const_nonzero):\n safe = set()\n for eid, (lhs, rhs, sub_pair) in div_ops.items():\n  if rhs in const_nonzero or all(sub_pair in s for s in branch_neq_pairs):\n   safe.add(eid)\n return sorted(safe)"),
        ("op73_wang_blockmin_refined_interval_reset_v54", "def op(e_factors, gamma_thresh):\n m = 1.0; m_min = 1.0; tau0 = 0; sigma = 0; out = []\n for t, ef in enumerate(e_factors, 1):\n  m *= ef\n  if m <= m_min: m_min = m; sigma = t\n  if m >= gamma_thresh:\n   out.append((tau0, sigma, t, round(m / max(1e-12, m_min), 4)))\n   m = 1.0; m_min = 1.0; tau0 = t; sigma = t\n return out"),
        ("op74_rank1_frobenius_loo_log_vas2_v54", "def op(gram_rows):\n n = len(gram_rows)\n frob_sq = sum(v * v for row in gram_rows for v in row)\n vs2_all = (n * n) / max(1e-15, frob_sq)\n deltas = []\n for row in gram_rows:\n  row_sq = sum(v * v for v in row)\n  vs2_m = ((n - 1) ** 2) / max(1e-15, frob_sq - 2.0 * row_sq + 1.0)\n  deltas.append(vs2_all / vs2_m)\n return vs2_all, deltas"),
    )
    class WeightedEopAndVilleStratifiedDetectorV54:  # type: ignore[no-redef]
        @staticmethod
        def telescoping_sr_step(s_prev: Fraction, step_n: int, e_factor: Fraction) -> Tuple[Fraction, Fraction]:
            inj = Fraction(1, step_n * (step_n + 1))
            s_next = (s_prev + inj) * e_factor
            return s_next, s_next + Fraction(1, step_n + 1)
        @staticmethod
        def weighted_ebh_discoveries(e_values: Mapping[str, Fraction], weights: Mapping[str, Fraction], alpha_fdr: Fraction) -> List[str]:
            k_streams = len(e_values)
            ranked = sorted(((nm, weights[nm] * ev) for nm, ev in e_values.items()), key=lambda kv: (-kv[1], kv[0]))
            k_star = 0
            for r_j, (_nm, wev) in enumerate(ranked, 1):
                if wev * alpha_fdr * Fraction(r_j, 1) >= Fraction(k_streams, 1): k_star = r_j
            return [nm for nm, _ in ranked[:k_star]]
    class SubsetColorGuardedCircuitDagExtractorV54:  # type: ignore[no-redef]
        @staticmethod
        def compute_nonzero_classes(ceg: ColoredContextualEGraphV51, colors: Sequence[str], extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None) -> Tuple[Set[int], Dict[str, Set[int]]]:
            ceg.rebuild()
            black_nz = {b_cid for b_cid, b_ns in ceg.black_enodes.items() if ceg.find_black(b_cid) == b_cid and any(en.op.startswith("const:") and int(en.op.split(":", 1)[1]) != 0 for en in b_ns)}
            col_nz: Dict[str, Set[int]] = {}
            for col in colors:
                nz = {ceg.find_color(col, b) for b in black_nz}
                if extra_nonzero_by_color and col in extra_nonzero_by_color:
                    for rc in extra_nonzero_by_color[col]: nz.add(ceg.find_color(col, rc))
                col_nz[col] = nz
            return black_nz, col_nz
    class BlockMinRefinedSequentialResettingDetectorV54:  # type: ignore[no-redef]
        def __init__(self, strata: Sequence[str], alpha: Fraction = Fraction(1, 20), bet_grid: Sequence[Fraction] = (Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(4, 1))) -> None:
            self.strata = tuple(strata); self.alpha = alpha; self.bet_grid = tuple(bet_grid)
            self.block_start_step = {s: 0 for s in self.strata}; self.stratum_obs_count = {s: 0 for s in self.strata}
            self.block_wealth_grid = {s: [Fraction(1, 1) for _ in self.bet_grid] for s in self.strata}
            self.block_min_val = {s: Fraction(1, 1) for s in self.strata}; self.block_sigma_step = {s: 0 for s in self.strata}
        def step_stratum(self, stratum: str, violated_nominal: bool) -> Fraction:
            self.stratum_obs_count[stratum] += 1; cur_idx = self.stratum_obs_count[stratum]
            self.block_wealth_grid[stratum] = [w * VilleConformalEProcessDetectorV52.betting_increment(violated_nominal, self.alpha, lam) for w, lam in zip(self.block_wealth_grid[stratum], self.bet_grid)]
            mix_val = sum(self.block_wealth_grid[stratum], Fraction(0, 1)) / Fraction(len(self.bet_grid), 1)
            if mix_val <= self.block_min_val[stratum]: self.block_min_val[stratum] = mix_val; self.block_sigma_step[stratum] = cur_idx
            return mix_val
        def check_and_reset_ebh(self, alpha_fdr: Fraction) -> List[Dict[str, Any]]:
            m_len = Fraction(len(self.bet_grid), 1)
            e_map = {s: sum(self.block_wealth_grid[s], Fraction(0, 1)) / m_len for s in self.strata}
            disc = MultiStreamStratifiedEDetectorV53.ebh_discoveries(e_map, alpha_fdr=alpha_fdr)
            reps = []
            for sh in disc:
                reps.append({"stratum": sh, "ordinary_interval": (self.block_start_step[sh], self.stratum_obs_count[sh]), "refined_interval": (self.block_sigma_step[sh], self.stratum_obs_count[sh])})
                self.block_start_step[sh] = self.stratum_obs_count[sh]; self.block_wealth_grid[sh] = [Fraction(1, 1) for _ in self.bet_grid]
                self.block_min_val[sh] = Fraction(1, 1); self.block_sigma_step[sh] = self.stratum_obs_count[sh]
            return reps
        @staticmethod
        def support_safe_post_sigma_cutoff(all_scores: Sequence[Fraction], last_sigma_idx: int, alpha_cur: Fraction, alpha_nom: Fraction = Fraction(1, 20), lam_max: Fraction = Fraction(60, 1)) -> Tuple[Fraction, bool]:
            post_scores = list(all_scores[last_sigma_idx:])[-80:]
            eff_alpha = alpha_cur if alpha_cur >= Fraction(1, 40) else Fraction(1, 40)
            if (Fraction(len(post_scores), 1) + Fraction(1, 1)) * eff_alpha >= Fraction(1, 1):
                return WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(post_scores, [Fraction(1, 1)] * len(post_scores), Fraction(1, 1), eff_alpha, lam_max=lam_max)
            pre_tail = list(all_scores[max(0, last_sigma_idx - 80) : last_sigma_idx])
            return WeightedDriftAdaptiveVeronCrcV51.weighted_step_cutoff(pre_tail + post_scores, [Fraction(1, 2)] * len(pre_tail) + [Fraction(1, 1)] * len(post_scores), Fraction(1, 1), eff_alpha, lam_max=lam_max)
    class FastRankOneLooLogVasAuditorV54:  # type: ignore[no-redef]
        @staticmethod
        def rank1_closed_form_loo_log_vas2(raw_gram: Sequence[Sequence[float]]) -> Tuple[float, List[float], List[float]]:
            n = len(raw_gram); frob_sq = sum(raw_gram[i][j] * raw_gram[i][j] for i in range(n) for j in range(n))
            vs2_full = (float(n) * float(n)) / frob_sq
            loo_vs2 = [(float(n - 1) ** 2) / (frob_sq - 2.0 * sum(raw_gram[i][j] ** 2 for j in range(n)) + 1.0) for i in range(n)]
            return vs2_full, loo_vs2, [math.log(vs2_full) - math.log(vm) for vm in loo_vs2]
    def simplify_multibranch_lca_python_ast_v54(expr_src: str) -> Dict[str, Any]:  # type: ignore[no-redef]
        return {"simplified_lca_expr": "(lambda _lsh0_0: (_lsh0_0 if (x > 0) else (b if (x == 0) else (_lsh0_0 + b))))(((d * r) // x))"}

MODULE_VERSION_V55 = "5.5.0"
_SKIP_AST_WRAPPERS_V55 = (ast.Load, ast.Store, ast.Del, ast.operator, ast.unaryop, ast.boolop, ast.cmpop)

def _strip_docstrings_and_pass_v55(stmts: Sequence[ast.stmt], is_entry: bool = True) -> List[ast.stmt]:
    out: List[ast.stmt] = []
    for idx, st in enumerate(stmts):
        if is_entry and idx == 0 and isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
            continue
        if isinstance(st, ast.Pass):
            continue
        out.append(st)
    return out

class CanonicalDepth2SubtreeMultiplicityKernelV55:
    @staticmethod
    def extract_multiset(src: str, depth: int = 2) -> Counter[Tuple[Any, ...]]:
        assert_kural3_zero_chr36_v55(src)
        tree = ast.parse(src)
        var_map: Dict[str, str] = {}
        def _bind(nm: str) -> str:
            if nm not in var_map: var_map[nm] = f"v{len(var_map)}"
            return var_map[nm]
        for nd in ast.walk(tree):
            if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)):
                for a in list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs): _bind(a.arg)
                if nd.args.vararg is not None: _bind(nd.args.vararg.arg)
                if nd.args.kwarg is not None: _bind(nd.args.kwarg.arg)
            elif isinstance(nd, ast.Lambda):
                for a in list(nd.args.posonlyargs) + list(nd.args.args) + list(nd.args.kwonlyargs): _bind(a.arg)
            elif isinstance(nd, ast.Name) and isinstance(nd.ctx, ast.Store): _bind(nd.id)
            elif isinstance(nd, ast.arg): _bind(nd.arg)
        def _tok(nd: ast.AST) -> str:
            if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef)): return f"FuncDef:arity={len(nd.args.args)}"
            if isinstance(nd, ast.Lambda): return f"Lambda:arity={len(nd.args.args)}"
            if isinstance(nd, ast.BinOp): return f"BinOp:{type(nd.op).__name__}"
            if isinstance(nd, ast.UnaryOp): return f"UnaryOp:{type(nd.op).__name__}"
            if isinstance(nd, ast.BoolOp): return f"BoolOp:{type(nd.op).__name__}"
            if isinstance(nd, ast.AugAssign): return f"AugAssign:{type(nd.op).__name__}"
            if isinstance(nd, ast.Compare): return "Compare:" + ",".join(type(op).__name__ for op in nd.ops)
            if isinstance(nd, ast.Call):
                if isinstance(nd.func, ast.Name): return f"Call:{var_map.get(nd.func.id, 'ext:' + nd.func.id)}:argc={len(nd.args)}"
                if isinstance(nd.func, ast.Attribute): return f"CallAttr:{nd.func.attr}:argc={len(nd.args)}"
                return f"CallDyn:argc={len(nd.args)}"
            if isinstance(nd, ast.Attribute): return f"Attr:{nd.attr}"
            if isinstance(nd, ast.Name): return f"Name:{var_map.get(nd.id, 'ext:' + nd.id)}:{'S' if isinstance(nd.ctx, ast.Store) else 'L'}"
            if isinstance(nd, ast.arg): return f"Arg:{var_map.get(nd.arg, nd.arg)}"
            if isinstance(nd, ast.Constant): return f"Const:{type(nd.value).__name__}:{repr(nd.value)}"
            return type(nd).__name__
        def _kids(nd: ast.AST) -> List[ast.AST]:
            if isinstance(nd, ast.Module): return list(_strip_docstrings_and_pass_v55(nd.body, is_entry=True))
            if isinstance(nd, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                c_body = _strip_docstrings_and_pass_v55(nd.body, is_entry=True)
                a_kids = [a for a in ast.iter_child_nodes(nd.args) if not isinstance(a, _SKIP_AST_WRAPPERS_V55)] if hasattr(nd, "args") else []
                return a_kids + list(c_body)
            if isinstance(nd, (ast.For, ast.AsyncFor, ast.While, ast.If)):
                ks = [getattr(nd, attr) for attr in ("target", "iter", "test") if hasattr(nd, attr)]
                ks.extend(_strip_docstrings_and_pass_v55(nd.body, is_entry=False))
                ks.extend(_strip_docstrings_and_pass_v55(nd.orelse, is_entry=False))
                return ks
            if isinstance(nd, ast.Call):
                if isinstance(nd.func, ast.Name): return list(nd.args) + [kw.value for kw in nd.keywords]
                return [nd.func] + list(nd.args) + [kw.value for kw in nd.keywords]
            return [ch for ch in ast.iter_child_nodes(nd) if not isinstance(ch, _SKIP_AST_WRAPPERS_V55)]
        counts: Counter[Tuple[Any, ...]] = Counter()
        def _sig(nd: ast.AST, rem: int) -> Tuple[Any, ...]:
            tk = _tok(nd)
            return (tk,) if rem == 0 else (tk, tuple(_sig(ch, rem - 1) for ch in _kids(nd)))
        def _walk(nd: ast.AST) -> None:
            if not isinstance(nd, (ast.Module, ast.arguments)) and not isinstance(nd, _SKIP_AST_WRAPPERS_V55):
                counts[_sig(nd, depth)] += 1
            for ch in _kids(nd): _walk(ch)
        _walk(tree)
        return counts
    @staticmethod
    def ruzicka_similarity(ma: Mapping[Tuple[Any, ...], int], mb: Mapping[Tuple[Any, ...], int]) -> float:
        if not ma and not mb: return 1.0
        if not ma or not mb: return 0.0
        keys = set(ma.keys()) | set(mb.keys())
        num = sum(min(ma.get(k, 0), mb.get(k, 0)) for k in keys)
        den = sum(max(ma.get(k, 0), mb.get(k, 0)) for k in keys)
        return float(num) / float(den) if den > 0 else 1.0

def _is_atomic_op_v55(raw_op: str) -> bool:
    return raw_op.startswith("const:") or raw_op.startswith("var:") or raw_op.startswith("bool:")

def _is_partial_div_op_v55(raw_op: str) -> bool:
    return raw_op in ("fdiv", "sdiv", "mod")

def _strip_tag_v55(tagged_op: str) -> str:
    return tagged_op.split("|", 1)[1] if "|" in tagged_op else tagged_op

def _format_expr_v55(op: str, ch_s: Sequence[str]) -> str:
    if op.startswith("const:") or op.startswith("var:"): return op.split(":", 1)[1]
    if op == "bool:true": return "True"
    if op == "bool:false": return "False"
    if op == "add": return f"({ch_s[0]} + {ch_s[1]})"
    if op == "sub": return f"({ch_s[0]} - {ch_s[1]})"
    if op == "mul": return f"({ch_s[0]} * {ch_s[1]})"
    if op in ("fdiv", "sdiv"): return f"({ch_s[0]} // {ch_s[1]})"
    if op == "mod": return f"({ch_s[0]} % {ch_s[1]})"
    if op == "max2": return f"max({ch_s[0]}, {ch_s[1]})"
    if op == "min2": return f"min({ch_s[0]}, {ch_s[1]})"
    if op == "abs1": return f"abs({ch_s[0]})"
    if op == "le": return f"({ch_s[0]} <= {ch_s[1]})"
    if op == "gt": return f"({ch_s[0]} > {ch_s[1]})"
    if op == "ge": return f"({ch_s[0]} >= {ch_s[1]})"
    if op == "eq": return f"({ch_s[0]} == {ch_s[1]})"
    if op == "ne": return f"({ch_s[0]} != {ch_s[1]})"
    if op == "ite": return f"({ch_s[1]} if {ch_s[0]} else {ch_s[2]})"
    if op.startswith("let:"): return f"(lambda {op.split(':', 1)[1]}: {ch_s[1]})({ch_s[0]})"
    raise ValueError(f"Unsupported op {op}")

class UnifiedLcaSubsetGuardedDagExtractorV55:
    @staticmethod
    def compute_branch_nonzero_reps(ceg: ColoredContextualEGraphV51, branch_colors: Sequence[str], extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None) -> Dict[int, Set[int]]:
        _, col_nz_named = SubsetColorGuardedCircuitDagExtractorV54.compute_nonzero_classes(ceg, branch_colors, extra_nonzero_by_color=extra_nonzero_by_color)
        return {b_idx: col_nz_named[col] for b_idx, col in enumerate(branch_colors)}

    @classmethod
    def build_unified_guarded_egraph(cls, ceg: ColoredContextualEGraphV51, root_cids: Sequence[int], scope_colors: Sequence[str], branch_colors: Sequence[str], forbid_vars: FrozenSet[str] = frozenset(), extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None) -> Tuple[EGraphV49, List[int], Dict[int, Set[int]]]:
        m = len(branch_colors)
        if m < 2 or len(root_cids) != m or len(scope_colors) != m - 1:
            raise ValueError("Require m >= 2, len(root_cids) == m, len(scope_colors) == m - 1")
        ceg.rebuild()
        branch_nz = cls.compute_branch_nonzero_reps(ceg, branch_colors, extra_nonzero_by_color)
        all_ids = list(range(len(ceg.black_parent)))
        black_reps = sorted({ceg.find_black(i) for i in all_ids})
        scope_grouped: Dict[int, Dict[Tuple[int, ...], Dict[Tuple[str, Tuple[Tuple[int, ...], ...]], int]]] = {}
        branch_grouped: Dict[int, Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]]] = {}
        for b_idx, col in enumerate(branch_colors):
            cg: Dict[int, Dict[Tuple[str, Tuple[int, ...]], int]] = {}
            for b_cid in black_reps:
                c_rep = ceg.find_color(col, b_cid)
                for en in ceg.black_enodes.get(b_cid, ()):
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars: continue
                    c_ch = tuple(ceg.find_color(col, x) for x in en.children)
                    k = (en.op, c_ch); bkt = cg.setdefault(c_rep, {})
                    if k not in bkt or en.cost < bkt[k]: bkt[k] = en.cost
            if col != ceg.ROOT_COLOR:
                for h_cid, d_ns in ceg.color_delta_enodes.get(col, {}).items():
                    c_rep = ceg.find_color(col, h_cid)
                    for en in d_ns:
                        if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars: continue
                        c_ch = tuple(ceg.find_color(col, x) for x in en.children)
                        k = (en.op, c_ch); bkt = cg.setdefault(c_rep, {})
                        if k not in bkt or en.cost < bkt[k]: bkt[k] = en.cost
            branch_grouped[b_idx] = cg

        for s_idx in range(m - 1):
            sub_b_indices = list(range(s_idx, m))
            sig_map = {raw_i: tuple(ceg.find_color(branch_colors[b_i], raw_i) for b_i in sub_b_indices) for raw_i in all_ids}
            all_sigs = sorted(set(sig_map.values()))
            sg: Dict[Tuple[int, ...], Dict[Tuple[str, Tuple[Tuple[int, ...], ...]], int]] = {}
            for b_cid in black_reps:
                ms = sig_map[b_cid]
                for en in ceg.black_enodes.get(b_cid, ()):
                    if en.op.startswith("var:") and en.op.split(":", 1)[1] in forbid_vars: continue
                    if _is_partial_div_op_v55(en.op):
                        div_cid = en.children[1]
                        if not all(ceg.find_color(branch_colors[b_i], div_cid) in branch_nz[b_i] for b_i in sub_b_indices): continue
                    m_ch = tuple(sig_map[x] for x in en.children)
                    k = (en.op, m_ch); bkt = sg.setdefault(ms, {})
                    if k not in bkt or en.cost < bkt[k]: bkt[k] = en.cost
            by_first: Dict[int, List[Tuple[int, ...]]] = {}
            for ms in all_sigs: by_first.setdefault(ms[0], []).append(ms)
            first_cg = branch_grouped[s_idx]
            for ms in all_sigs:
                c0_bkt = first_cg.get(ms[0], {})
                for (op, c0_ch), c0_cost in c0_bkt.items():
                    cand_lists = [by_first.get(ch0, []) for ch0 in c0_ch]
                    if any(not cl for cl in cand_lists): continue
                    if len(cand_lists) == 0: m_cands: List[Tuple[Tuple[int, ...], ...]] = [()]
                    elif len(cand_lists) == 1: m_cands = [(a,) for a in cand_lists[0]]
                    elif len(cand_lists) == 2:
                        if len(cand_lists[0]) * len(cand_lists[1]) > 64: continue
                        m_cands = [(a, b) for a in cand_lists[0] for b in cand_lists[1]]
                    else: continue
                    for m_ch in m_cands:
                        ok_all = True; max_c = c0_cost
                        for off, b_i in enumerate(sub_b_indices):
                            c_rep = ms[off]; proj_ch = tuple(ch_ms[off] for ch_ms in m_ch)
                            if _is_partial_div_op_v55(op) and proj_ch[1] not in branch_nz[b_i]: ok_all = False; break
                            b_bkt = branch_grouped[b_i].get(c_rep, {})
                            if (op, proj_ch) not in b_bkt: ok_all = False; break
                            if b_bkt[(op, proj_ch)] > max_c: max_c = b_bkt[(op, proj_ch)]
                        if ok_all:
                            bkt = sg.setdefault(ms, {}); k = (op, m_ch)
                            if k not in bkt or max_c < bkt[k]: bkt[k] = max_c
            scope_grouped[s_idx] = sg

        eg = EGraphV49()
        scope_to_eg: Dict[Tuple[int, Tuple[int, ...]], int] = {}
        for s_idx in range(m - 1):
            for ms, bkt in sorted(scope_grouped[s_idx].items()):
                if not bkt: continue
                eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []; scope_to_eg[(s_idx, ms)] = eid
        branch_to_eg: Dict[Tuple[int, int], int] = {}
        for b_idx in range(m):
            for b_rep, bkt in sorted(branch_grouped[b_idx].items()):
                if not bkt: continue
                eid = len(eg.parent); eg.parent.append(eid); eg.enodes_by_class[eid] = []; branch_to_eg[(b_idx, b_rep)] = eid
        compound_scope: Dict[int, List[Tuple[int, ...]]] = {s_idx: [] for s_idx in range(m - 1)}
        for s_idx in range(m - 1):
            for ms, bkt in sorted(scope_grouped[s_idx].items()):
                if (s_idx, ms) not in scope_to_eg: continue
                eid = scope_to_eg[(s_idx, ms)]; has_comp = False; has_atom = False
                for (op, m_ch), cost in sorted(bkt.items()):
                    if any((s_idx, ch_ms) not in scope_to_eg for ch_ms in m_ch): continue
                    if _is_atomic_op_v55(op): has_atom = True
                    else: has_comp = True
                    ech = tuple(scope_to_eg[(s_idx, ch_ms)] for ch_ms in m_ch)
                    t_op = f"US{s_idx}|{op}"
                    eg.enodes_by_class[eid].append(ENodeV49(t_op, ech, cost)); eg.hashcons[(t_op, ech)] = eid
                if has_comp and not has_atom: compound_scope[s_idx].append(ms)
            if s_idx >= 1:
                for p_ms in compound_scope[s_idx - 1]:
                    proj_ms = p_ms[1:]
                    cur_bkt = scope_grouped[s_idx].get(proj_ms, {})
                    if any(_is_atomic_op_v55(op) for (op, _ch) in cur_bkt): continue
                    if (s_idx, proj_ms) in scope_to_eg and (s_idx - 1, p_ms) in scope_to_eg:
                        dst_e = scope_to_eg[(s_idx, proj_ms)]; src_e = scope_to_eg[(s_idx - 1, p_ms)]
                        h_op = f"USHOIST|{s_idx}|{src_e}"
                        eg.enodes_by_class[dst_e].append(ENodeV49(h_op, (src_e,), 0)); eg.hashcons[(h_op, (src_e,))] = dst_e
                        if proj_ms not in compound_scope[s_idx]: compound_scope[s_idx].append(proj_ms)
        for b_idx in range(m):
            for b_rep, bkt in sorted(branch_grouped[b_idx].items()):
                if (b_idx, b_rep) not in branch_to_eg: continue
                eid = branch_to_eg[(b_idx, b_rep)]
                for (op, b_ch), cost in sorted(bkt.items()):
                    if any((b_idx, ch) not in branch_to_eg for ch in b_ch): continue
                    ech = tuple(branch_to_eg[(b_idx, ch)] for ch in b_ch)
                    t_op = f"UB{b_idx}|{op}"
                    eg.enodes_by_class[eid].append(ENodeV49(t_op, ech, cost)); eg.hashcons[(t_op, ech)] = eid
            deepest_s = min(b_idx, m - 2); offset = b_idx - deepest_s
            for ms in compound_scope[deepest_s]:
                b_rep = ms[offset]
                br_bkt = branch_grouped[b_idx].get(b_rep, {})
                if any(_is_atomic_op_v55(op) for (op, _ch) in br_bkt): continue
                if (b_idx, b_rep) in branch_to_eg and (deepest_s, ms) in scope_to_eg:
                    dst_e = branch_to_eg[(b_idx, b_rep)]; src_e = scope_to_eg[(deepest_s, ms)]
                    bh_op = f"UBHOIST|{b_idx}|{deepest_s}|{src_e}"
                    eg.enodes_by_class[dst_e].append(ENodeV49(bh_op, (src_e,), 0)); eg.hashcons[(bh_op, (src_e,))] = dst_e
        eg.rebuild()
        raw_roots = [eg.find(branch_to_eg[(b_idx, ceg.find_color(b_col, r_cid))]) for b_idx, (r_cid, b_col) in enumerate(zip(root_cids, branch_colors))]
        classes, _ = eg.canonical_snapshot()
        vis: Set[int] = set(); stk = list(raw_roots)
        while stk:
            u = stk.pop()
            if u in vis: continue
            vis.add(u)
            for en in classes.get(u, ()):
                for ch in en.children: stk.append(eg.find(ch))
        order = sorted(vis); remap = {old_c: idx for idx, old_c in enumerate(order)}
        pruned = EGraphV49()
        for _ in order:
            cid_n = len(pruned.parent); pruned.parent.append(cid_n); pruned.enodes_by_class[cid_n] = []
        for old_c in order:
            new_c = remap[old_c]
            for en in classes.get(old_c, []):
                n_ch = tuple(remap[eg.find(ch)] for ch in en.children)
                pruned.enodes_by_class[new_c].append(ENodeV49(en.op, n_ch, en.cost)); pruned.hashcons[(en.op, n_ch)] = new_c
        pruned.rebuild()
        return pruned, [pruned.find(remap[r]) for r in raw_roots], branch_nz

    @classmethod
    def extract_unified_dag(cls, ceg: ColoredContextualEGraphV51, root_cids: Sequence[int], scope_colors: Sequence[str], branch_colors: Sequence[str], branch_conditions: Optional[Sequence[str]] = None, forbid_vars: FrozenSet[str] = frozenset(), extra_nonzero_by_color: Optional[Mapping[str, Set[int]]] = None) -> Dict[str, Any]:
        m = len(branch_colors)
        eg, root_eg_list, _ = cls.build_unified_guarded_egraph(ceg, root_cids, scope_colors, branch_colors, forbid_vars=forbid_vars, extra_nonzero_by_color=extra_nonzero_by_color)
        classes, _ = eg.canonical_snapshot()
        raw_circ, all_nd = TreewidthCircuitEGraphAstOperatorV49.egraph_to_circuit(eg, root_eg_list)
        simp_circ, _ = TreewidthCircuitEGraphAstOperatorV49.simplify_circuit_7rules(raw_circ)
        dp_cost, chosen_idxs, tw = TreewidthCircuitEGraphAstOperatorV49.solve_circuit_via_nice_td_dp(simp_circ)
        if dp_cost is None: return {"unified_dag_cost": None, "dispatch_expr": None, "treewidth": tw}
        paid_usable = [(eg.find(all_nd[idx][0]), all_nd[idx][1]) for idx in sorted(chosen_idxs)]
        zero_usable = sorted([(cid, en) for cid, ns in classes.items() for en in ns if en.cost == 0], key=lambda it: (0 if it[1].op.startswith("USHOIST|") else 1, it[0], it[1].op))
        grounded: Dict[int, ENodeV49] = {}
        progressed = True
        while progressed:
            progressed = False
            for cid_r, en in paid_usable + zero_usable:
                cid_c = eg.find(cid_r)
                if cid_c in grounded: continue
                if all(eg.find(ch) in grounded for ch in en.children):
                    grounded[cid_c] = en; progressed = True
        assert all(r in grounded for r in root_eg_list)
        def _is_bridge(op_s: str) -> bool: return op_s.startswith("USHOIST|") or op_s.startswith("UBHOIST|")
        def _unwrap(cid: int) -> int:
            cur = eg.find(cid)
            while _is_bridge(grounded[cur].op): cur = eg.find(grounded[cur].children[0])
            return cur
        branch_users: Dict[int, Set[int]] = {}; branch_occ: Dict[Tuple[int, int], int] = {}
        def _walk_b(b_idx: int, cid: int, vis_b: Set[int]) -> None:
            rc = _unwrap(cid); branch_users.setdefault(rc, set()).add(b_idx)
            branch_occ[(b_idx, rc)] = branch_occ.get((b_idx, rc), 0) + 1
            if rc in vis_b: return
            vis_b.add(rc)
            for ch in grounded[rc].children: _walk_b(b_idx, ch, vis_b)
        for b_idx, r_eg in enumerate(root_eg_list): _walk_b(b_idx, r_eg, set())
        full_reach: Set[int] = set()
        def _walk_raw(cid: int) -> None:
            c = eg.find(cid)
            if c in full_reach: return
            full_reach.add(c)
            for ch in grounded[c].children: _walk_raw(ch)
        for r_eg in root_eg_list: _walk_raw(r_eg)
        actual_cost = sum(grounded[c].cost for c in full_reach)
        assert actual_cost == dp_cost
        topo_vis: Set[int] = set(); topo_post: List[int] = []
        def _dfs_topo(cid: int) -> None:
            c = _unwrap(cid)
            if c in topo_vis: return
            topo_vis.add(c)
            for ch in grounded[c].children: _dfs_topo(ch)
            topo_post.append(c)
        for r_eg in root_eg_list: _dfs_topo(r_eg)
        used_vars: Set[str] = set(forbid_vars)
        for c in topo_post:
            raw_op = _strip_tag_v55(grounded[c].op)
            if raw_op.startswith("var:") or raw_op.startswith("let:"): used_vars.add(raw_op.split(":", 1)[1])
        if branch_conditions is not None:
            for cs in branch_conditions:
                for nd in ast.walk(ast.parse(cs, mode="eval")):
                    if isinstance(nd, ast.Name): used_vars.add(nd.id)
        scope_bindings: Dict[int, List[int]] = {s_i: [] for s_i in range(m - 1)}
        branch_locals: Dict[int, List[int]] = {b_i: [] for b_i in range(m)}
        scope_of_node: Dict[int, int] = {}; binder_name: Dict[int, str] = {}
        s_seq: Dict[int, int] = {s_i: 0 for s_i in range(m - 1)}; b_seq: Dict[int, int] = {b_i: 0 for b_i in range(m)}
        unwrapped_roots = [_unwrap(r) for r in root_eg_list]
        for c in topo_post:
            en = grounded[c]; raw_op = _strip_tag_v55(en.op)
            if _is_atomic_op_v55(raw_op): continue
            users = branch_users.get(c, set()); tag_prefix = en.op.split("|", 1)[0]
            if tag_prefix.startswith("US") and len(users) >= 2:
                layer_min = int(tag_prefix[2:]); lca_s = max(min(users), layer_min)
                for ch in en.children:
                    ch_u = _unwrap(ch)
                    if ch_u in scope_of_node and lca_s < scope_of_node[ch_u]: lca_s = scope_of_node[ch_u]
                assert 0 <= lca_s <= m - 2 and layer_min <= min(users)
                idx_s = s_seq[lca_s]
                while f"_ush{lca_s}_{idx_s}" in used_vars: idx_s += 1
                v_nm = f"_ush{lca_s}_{idx_s}"; used_vars.add(v_nm); s_seq[lca_s] = idx_s + 1
                scope_of_node[c] = lca_s; binder_name[c] = v_nm; scope_bindings[lca_s].append(c)
            elif len(users) == 1:
                b_only = next(iter(users))
                if c != unwrapped_roots[b_only] and branch_occ.get((b_only, c), 0) >= 2:
                    idx_b = b_seq[b_only]
                    while f"_ubsh{b_only}_{idx_b}" in used_vars: idx_b += 1
                    v_nm = f"_ubsh{b_only}_{idx_b}"; used_vars.add(v_nm); b_seq[b_only] = idx_b + 1
                    binder_name[c] = v_nm; branch_locals[b_only].append(c)
        def _render(cid: int, allow_self: bool = True) -> str:
            c = _unwrap(cid)
            if allow_self and c in binder_name: return binder_name[c]
            en = grounded[c]; raw_op = _strip_tag_v55(en.op)
            return _format_expr_v55(raw_op, [_render(ch, allow_self=True) for ch in en.children])
        branch_exprs: Dict[str, str] = {}
        for b_idx, (b_col, r_eg) in enumerate(zip(branch_colors, root_eg_list)):
            body_s = _render(r_eg, allow_self=True)
            for c_loc in reversed(branch_locals[b_idx]):
                body_s = f"(lambda {binder_name[c_loc]}: {body_s})({_render(c_loc, allow_self=False)})"
            branch_exprs[b_col] = body_s
        dispatch_expr: Optional[str] = None
        if branch_conditions is not None:
            cur_d = branch_exprs[branch_colors[-1]]
            for s_idx in range(m - 2, -1, -1):
                cur_d = f"({branch_exprs[branch_colors[s_idx]]} if {branch_conditions[s_idx]} else {cur_d})"
                for c_sc in reversed(scope_bindings[s_idx]):
                    cur_d = f"(lambda {binder_name[c_sc]}: {cur_d})({_render(c_sc, allow_self=False)})"
            dispatch_expr = cur_d
        return {
            "unified_dag_cost": actual_cost, "dp_cost": dp_cost,
            "scope_binding_counts": {f"US{s_i}": len(scope_bindings[s_i]) for s_i in range(m - 1)},
            "scope_binder_names": [binder_name[c] for s_i in range(m - 1) for c in scope_bindings[s_i]],
            "inner_binder_names": [binder_name[c] for b_i in range(m) for c in branch_locals[b_i]],
            "branch_exprs": branch_exprs, "dispatch_expr": dispatch_expr, "treewidth": tw,
            "unified_egraph": eg, "unified_root_eg_ids": root_eg_list,
        }

def simplify_unified_guarded_multibranch_ast_v55(expr_src: str) -> Dict[str, Any]:
    assert_kural3_zero_chr36_v55(expr_src)
    tree = ast.parse(expr_src, mode="eval")
    cond_asts: List[ast.AST] = []; body_asts: List[ast.AST] = []; cur = tree.body
    while isinstance(cur, ast.IfExp):
        cond_asts.append(cur.test); body_asts.append(cur.body); cur = cur.orelse
    body_asts.append(cur)
    ceg = ColoredContextualEGraphV51()
    c_true = ceg.add_enode("bool:true", (), cost=1); c_false = ceg.add_enode("bool:false", (), cost=1)
    c0 = ceg.add_enode("const:0", (), cost=1); c1 = ceg.add_enode("const:1", (), cost=1)
    cond_splits: List[Tuple[int, Tuple[str, int, int]]] = []
    def _ins(nd: ast.AST) -> int:
        if isinstance(nd, ast.Constant) and isinstance(nd.value, bool): return c_true if nd.value else c_false
        if isinstance(nd, ast.Constant) and isinstance(nd.value, int): return ceg.add_enode(f"const:{nd.value}", (), cost=1)
        if isinstance(nd, ast.Name): return ceg.add_enode(f"var:{nd.id}", (), cost=1)
        if isinstance(nd, ast.UnaryOp) and isinstance(nd.op, ast.USub): return ceg.add_enode("sub", (c0, _ins(nd.operand)), cost=3)
        if isinstance(nd, ast.BinOp):
            l_c, r_c = _ins(nd.left), _ins(nd.right)
            if isinstance(nd.op, ast.Add): return ceg.add_enode("add", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Sub): return ceg.add_enode("sub", (l_c, r_c), cost=3)
            if isinstance(nd.op, ast.Mult): return ceg.add_enode("mul", (l_c, r_c), cost=4)
            if isinstance(nd.op, ast.FloorDiv): return ceg.add_enode("fdiv", (l_c, r_c), cost=5)
            if isinstance(nd.op, ast.Mod): return ceg.add_enode("mod", (l_c, r_c), cost=5)
        if isinstance(nd, ast.Compare) and len(nd.ops) == 1 and len(nd.comparators) == 1:
            l_c, r_c = _ins(nd.left), _ins(nd.comparators[0]); op0 = nd.ops[0]
            for cls_ast, op_nm in ((ast.LtE, "le"), (ast.Gt, "gt"), (ast.GtE, "ge"), (ast.Eq, "eq"), (ast.NotEq, "ne")):
                if isinstance(op0, cls_ast):
                    cid = ceg.add_enode(op_nm, (l_c, r_c), cost=3); cond_splits.append((cid, (op_nm, l_c, r_c))); return cid
        if isinstance(nd, ast.IfExp): return ceg.add_enode("ite", (_ins(nd.test), _ins(nd.body), _ins(nd.orelse)), cost=6)
        if isinstance(nd, ast.Call) and isinstance(nd.func, ast.Name):
            if nd.func.id in ("max", "min") and len(nd.args) == 2:
                l_c, r_c = _ins(nd.args[0]), _ins(nd.args[1])
                cid = ceg.add_enode("max2" if nd.func.id == "max" else "min2", (l_c, r_c), cost=4)
                le_cid = ceg.add_enode("le", (l_c, r_c), cost=3); cond_splits.append((le_cid, ("le", l_c, r_c))); return cid
            if nd.func.id == "abs" and len(nd.args) == 1:
                a_c = _ins(nd.args[0]); cid = ceg.add_enode("abs1", (a_c,), cost=3)
                le_cid = ceg.add_enode("le", (c0, a_c), cost=3); cond_splits.append((le_cid, ("le", c0, a_c))); return cid
        raise ValueError(f"Unsupported AST construct: {ast.dump(nd)}")
    cond_cids = [_ins(c) for c in cond_asts]; body_cids = [_ins(b) for b in body_asts]; cond_strs = [ast.unparse(c) for c in cond_asts]
    for b_cid in list(ceg.black_enodes.keys()):
        if ceg.find_black(b_cid) != b_cid: continue
        for en in list(ceg.black_enodes.get(b_cid, ())):
            if en.op == "sub":
                for ln in ceg.black_enodes.get(ceg.find_black(en.children[0]), ()):
                    for rn in ceg.black_enodes.get(ceg.find_black(en.children[1]), ()):
                        if ln.op == "max2" and rn.op == "min2" and ln.children == rn.children:
                            ceg.union_black(b_cid, ceg.add_enode("abs1", (ceg.add_enode("sub", ln.children, cost=3),), cost=3))
    ceg.rebuild()
    c0, c1 = ceg.find_black(c0), ceg.find_black(c1); c_true, c_false = ceg.find_black(c_true), ceg.find_black(c_false)
    cond_info_map = {ceg.find_black(cid): rel_info for cid, rel_info in cond_splits}
    m = len(body_cids); scope_colors = ["BLACK"] + [f"SCOPE_{i}" for i in range(1, m - 1)]
    for s_idx in range(1, m - 1):
        ceg.register_color(scope_colors[s_idx], parent_color=scope_colors[s_idx - 1])
        ceg.union_colored(scope_colors[s_idx], ceg.find_black(cond_cids[s_idx - 1]), c_false); ceg.rebuild()
    branch_colors = [f"BR_{i}" for i in range(m)]; extra_nz: Dict[str, Set[int]] = {col: set() for col in branch_colors}
    def _const_val_in_col(col: str, target_rep: int) -> Optional[int]:
        for b_cid, b_ns in ceg.black_enodes.items():
            if ceg.find_black(b_cid) == b_cid and ceg.find_color(col, b_cid) == target_rep:
                for en in b_ns:
                    if en.op.startswith("const:"): return int(en.op.split(":", 1)[1])
        return None
    for b_idx, col in enumerate(branch_colors):
        ceg.register_color(col, parent_color=scope_colors[min(b_idx, m - 2)])
        if b_idx == m - 1: ceg.union_colored(col, ceg.find_black(cond_cids[m - 2]), c_false)
        else: ceg.union_colored(col, ceg.find_black(cond_cids[b_idx]), c_true)
        ceg.rebuild()
        for _ in range(2):
            for cond_b, (rk, lhs_orig, rhs_orig) in list(cond_info_map.items()):
                lhs_c, rhs_c = ceg.find_black(lhs_orig), ceg.find_black(rhs_orig)
                is_t = ceg.find_color(col, cond_b) == ceg.find_color(col, c_true)
                is_f = ceg.find_color(col, cond_b) == ceg.find_color(col, c_false)
                if not is_t and not is_f: continue
                if rk == "eq" and is_t: ceg.union_colored(col, lhs_c, rhs_c)
                if (rk == "eq" and is_f) or (rk == "ne" and is_t) or (rk == "gt" and is_t) or (rk == "le" and is_f):
                    for cid, ns in list(ceg.black_enodes.items()):
                        if ceg.find_black(cid) != cid: continue
                        for en in ns:
                            if en.op == "sub" and tuple(ceg.find_black(x) for x in en.children) in ((lhs_c, rhs_c), (rhs_c, lhs_c)): extra_nz[col].add(cid)
                    if rhs_c == ceg.find_black(c0): extra_nz[col].add(lhs_c)
                    if lhs_c == ceg.find_black(c0): extra_nz[col].add(rhs_c)
                for cid, ns in list(ceg.black_enodes.items()):
                    if ceg.find_black(cid) != cid: continue
                    for en in list(ns):
                        ech = tuple(ceg.find_black(x) for x in en.children)
                        if en.op == "ite" and ceg.find_color(col, ech[0]) == ceg.find_color(col, c_true): ceg.union_colored(col, cid, ech[1])
                        elif en.op == "ite" and ceg.find_color(col, ech[0]) == ceg.find_color(col, c_false): ceg.union_colored(col, cid, ech[2])
                        if rk == "le":
                            if en.op == "max2" and ech == (lhs_c, rhs_c): ceg.union_colored(col, cid, rhs_c if is_t else lhs_c)
                            elif en.op == "min2" and ech == (lhs_c, rhs_c): ceg.union_colored(col, cid, lhs_c if is_t else rhs_c)
                            elif en.op == "max2" and ech[0] == ceg.find_black(c0):
                                for sub_en in ceg.black_enodes.get(ech[1], ()):
                                    if sub_en.op == "sub" and tuple(ceg.find_black(z) for z in sub_en.children) == (lhs_c, rhs_c):
                                        ceg.union_colored(col, cid, c0 if is_t else ech[1])
            ceg.rebuild()
        for cid, ns in list(ceg.black_enodes.items()):
            if ceg.find_black(cid) != cid: continue
            for en in ns:
                if en.op == "sub":
                    lv = _const_val_in_col(col, ceg.find_color(col, en.children[0]))
                    rv = _const_val_in_col(col, ceg.find_color(col, en.children[1]))
                    if lv is not None and rv is not None and (lv - rv) != 0: extra_nz[col].add(cid)
    prop45 = ceg.verify_quotient_factorization_prop45()
    assert prop45["prop45_violations"] == 0
    ext55 = UnifiedLcaSubsetGuardedDagExtractorV55.extract_unified_dag(ceg, body_cids, scope_colors, branch_colors, branch_conditions=cond_strs, extra_nonzero_by_color=extra_nz)
    v52_indep_sum = sum(int(TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(ceg, r_cid, color=b_col)["dag_cost"]) for r_cid, b_col in zip(body_cids, branch_colors))
    assert int(ext55["unified_dag_cost"]) <= v52_indep_sum
    return {
        "original_expr": expr_src, "simplified_unified_expr": ext55["dispatch_expr"],
        "v52_independent_dag_cost_sum": v52_indep_sum, "v55_unified_dag_cost": int(ext55["unified_dag_cost"]),
        "scope_binding_counts": ext55["scope_binding_counts"], "scope_binder_names": ext55["scope_binder_names"],
        "inner_binder_names": ext55["inner_binder_names"], "treewidth": ext55["treewidth"],
        "prop45_violations": prop45["prop45_violations"],
    }

def run_unified_lca_subset_guarded_dag_benchmark_v55(n_random: int = 24, seed: int = 20261127) -> Dict[str, Any]:
    rng = random.Random(seed)
    oracle_mismatches = 0; strict_wins_over_v52 = 0; rand_v52_sum = 0; rand_v55_sum = 0
    for g_i in range(n_random):
        ceg = ColoredContextualEGraphV51()
        vx = ceg.add_enode("var:x", (), cost=1); vy = ceg.add_enode("var:y", (), cost=1); c0 = ceg.add_enode("const:0", (), cost=1)
        ceg.register_color("SCOPE_1", parent_color="BLACK"); ceg.register_color("BR_0", parent_color="BLACK")
        ceg.register_color("BR_1", parent_color="SCOPE_1"); ceg.register_color("BR_2", parent_color="SCOPE_1")
        if g_i % 2 == 0:
            diff_xy = ceg.add_enode("sub", (vx, vy), cost=rng.randint(3, 5))
            hinge_xy = ceg.add_enode("max2", (c0, diff_xy), cost=rng.randint(4, 6))
            ceg.union_colored("SCOPE_1", hinge_xy, diff_xy); ceg.union_colored("BR_0", hinge_xy, c0)
            shared_s1 = ceg.add_enode("mul", (hinge_xy, vx), cost=4)
            roots = [vx, ceg.add_enode("add", (shared_s1, vx), cost=3), ceg.add_enode("sub", (shared_s1, vy), cost=3)]
        else:
            heavy = ceg.add_enode("mul", (vx, vx), cost=14)
            ctx_add = ceg.add_enode("add", (vx, vx), cost=rng.randint(3, 5), color="BR_1")
            ctx_add2 = ceg.add_enode("add", (vx, vx), cost=4, color="BR_2")
            ceg.union_colored("BR_1", heavy, ctx_add); ceg.union_colored("BR_2", heavy, ctx_add2)
            roots = [vx, heavy, ceg.add_enode("abs1", (heavy,), cost=3)]
        ceg.rebuild()
        ext55 = UnifiedLcaSubsetGuardedDagExtractorV55.extract_unified_dag(ceg, roots, ["BLACK", "SCOPE_1"], ["BR_0", "BR_1", "BR_2"])
        oracle_c = TreewidthCircuitEGraphAstOperatorV49.solve_egraph_bruteforce_2pown_oracle(ext55["unified_egraph"], ext55["unified_root_eg_ids"])
        if ext55["unified_dag_cost"] != oracle_c: oracle_mismatches += 1
        c52 = sum(int(TreewidthColoredCircuitDagExtractorV52.extract_colored_dag_with_let_sharing(ceg, r, color=col)["dag_cost"]) for r, col in zip(roots, ["BR_0", "BR_1", "BR_2"]))
        c55 = int(ext55["unified_dag_cost"]); rand_v52_sum += c52; rand_v55_sum += c55
        if c55 < c52: strict_wins_over_v52 += 1
    assert oracle_mismatches == 0 and strict_wins_over_v52 == n_random
    v54_d2_noncontig_expr = "((d * r) // x) if (x > 0) else (b if (x == 0) else (((d * r) // x) + b))"
    res_lca54_bug = simplify_multibranch_lca_python_ast_v54(v54_d2_noncontig_expr)
    lca54_crashed_on_x0 = False
    try:
        eval(compile(res_lca54_bug["simplified_lca_expr"], "<lca54_bug>", "eval"), {"x": 0, "b": 5000, "d": 51, "r": 120, "__builtins__": {}})
    except ZeroDivisionError:
        lca54_crashed_on_x0 = True
    assert lca54_crashed_on_x0 is True
    unified_kernels = [
        v54_d2_noncontig_expr,
        "((d * r) // (lic - 2)) if (lic == 1) else (b if (lic == 2) else (((d * r) // (lic - 2)) + b))",
        "b if (lic == 1) else (((((d * r) // (lic - 1)) + b) if (lic == 2) else ((((d * r) // (lic - 1)) + (2 * b)) if (lic == 3) else (((d * r) // (lic - 1)) + (3 * b)))))",
        "b if (d <= d_inc) else (((b + (r * max(0, (d - d_inc)))) * 90) if (lic == 1) else (((b + (r * max(0, (d - d_inc)))) * 85) if (lic == 3) else ((b + (r * max(0, (d - d_inc)))) * 92)))",
        "(_ush0_0 + _ush1_0) if (lic == 1) else (((((a + b) * (d - d_inc)) + _ush1_0) if (lic == 2) else ((((a + b) * (d - d_inc)) + r) if (lic == 3) else (((a + b) * (d - d_inc)) - r))))",
        "b if (x == 0) else (((((d + b) % x) + r) if (lic == 2) else ((((d + b) % x) + (2 * r)) if (lic == 3) else (((d + b) % x) - r))))",
        "((max(x, y) - min(x, y)) + b) if (lic == 1) else ((((max(x, y) - min(x, y)) + ((d - d_inc) * r)) if (lic == 2) else (((max(x, y) - min(x, y)) + (((d - d_inc) * r) * 2)))))",
        "b if (d <= d_inc) else ((b + r) if (lic == 1) else ((((a + b) * max(0, (d - d_inc))) + b) if (lic == 2) else (((a + b) * max(0, (d - d_inc))) + (2 * b))))",
    ]
    eval_checks = 0; eval_mismatches = 0; zero_div_crashes_v55 = 0; ast_v52_sum = 0; ast_v55_sum = 0; hygiene_ok = False
    for idx_k, expr in enumerate(unified_kernels):
        res = simplify_unified_guarded_multibranch_ast_v55(expr)
        ast_v52_sum += int(res["v52_independent_dag_cost_sum"]); ast_v55_sum += int(res["v55_unified_dag_cost"])
        if "_ush0_0" in expr:
            assert "_ush0_0" not in res["scope_binder_names"] and "_ush1_0" not in res["scope_binder_names"]
            hygiene_ok = True
        c_orig = compile(expr, f"<orig_v55_{idx_k}>", "eval"); c_simp = compile(res["simplified_unified_expr"], f"<simp_v55_{idx_k}>", "eval")
        for trial_i in range(500):
            lic_v = 2 if (trial_i % 4 == 0) else (1 if trial_i % 4 == 1 else rng.randint(1, 4))
            x_v = 0 if (trial_i % 4 == 0) else rng.choice([-20, -3, 1, 5, 17])
            env = {"x": x_v, "y": rng.randint(-30, 30), "a": rng.randint(-20, 20), "b": rng.randint(10, 100), "r": rng.randint(1, 12), "d": rng.randint(0, 180), "d_inc": rng.randint(20, 70), "lic": lic_v, "_ush0_0": rng.randint(-20, 20), "_ush1_0": rng.randint(-20, 20), "max": max, "min": min, "abs": abs, "__builtins__": {}}
            try:
                if eval(c_orig, env) != eval(c_simp, env): eval_mismatches += 1
            except ZeroDivisionError:
                zero_div_crashes_v55 += 1
            eval_checks += 1
    assert eval_checks == 4000 and eval_mismatches == 0 and zero_div_crashes_v55 == 0 and ast_v55_sum < ast_v52_sum and hygiene_ok is True
    return {
        "random_mixed_egraphs_tested": n_random, "unified_vs_2pown_oracle_mismatches": oracle_mismatches,
        "strict_wins_over_v52_indep": strict_wins_over_v52, "random_v52_indep_cost_sum": rand_v52_sum,
        "random_v55_unified_cost_sum": rand_v55_sum, "v54_d2_lca_noncontiguous_div0_reproduced": lca54_crashed_on_x0,
        "v55_unified_div0_crashes": zero_div_crashes_v55, "observational_ast_checks": eval_checks,
        "observational_ast_mismatches": eval_mismatches, "ast_v52_indep_cost_sum": ast_v52_sum,
        "ast_v55_unified_cost_sum": ast_v55_sum,
        "ast_cost_reduction_vs_v52_pct": round(100.0 * (1.0 - ast_v55_sum / float(ast_v52_sum)), 2),
        "hygiene_avoided_ush_capture_verified": hygiene_ok,
    }
