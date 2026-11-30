# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v4.8.0: Polars .over Window & k-Hop Roth Auditor Bridge,
Hardened Lake srcDir + Lean 4 Char-Literal P^3 Import-Cone Cut Verifier (v4.8),
Alpess Veron-Irsaliye Cross-Document 40-Ton & Split-Leg BFT Auditor,
DART Epistemic-Uncertainty + VAS_1 Rejected-Trace Synthesizer,
46-Operator Dual-Vendi Corpus, and Zero-Dunder Supermodular Readiness Gate.

Literature Grounding:
  - Lukas Aichberger et al. (25 Nov 2026), DART, https://arxiv.org/abs/2611.34928v1
  - Supun Manathunga (23 Nov 2026), StatClaim, https://arxiv.org/abs/2611.30021v1
  - Yifan Bai et al. (19 Nov 2026), Paper2Lean / OptPaper, https://arxiv.org/abs/2611.26272v1
  - Meghana Aparna Sistla et al. (19 Nov 2026), Tether, https://arxiv.org/abs/2611.25599v1
  - Amey Pasarkar & Adji Bousso Dieng (09 Nov 2026), VAS_q, https://arxiv.org/abs/2611.12871v1
  - Zenan Li et al. (10 Aug 2026), P^3, https://arxiv.org/abs/2608.09277v1
  - Willem Meijer et al. (05 Jun 2026), dille, https://arxiv.org/abs/2606.07709v1
  - Simon Roth (29 May 2026), ML Workflow Grammar, https://arxiv.org/abs/2603.10742v4

Zero external dependencies (pure Python 3.10+ stdlib).
KURAL-3 compliant: 0 occurrences of chr(36) anywhere; all monetary figures in USD.
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
from decimal import Decimal, ROUND_HALF_UP
import hashlib
import json
import math
import re
import sys
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

MODULE_VERSION_V48 = "4.8.0"

_IMMORTAL_INTS_V48: Tuple[int, ...] = tuple(range(-5, 106))

OPERATOR_CORPUS_42_BASE_V47: Tuple[Tuple[str, str], ...] = (
    ("op01_antitonic_hinge", "def op(d, d1, t0, t1): return 0 if d <= 0 else t0 * d1 + t1 * max(0, d - d1)"),
    ("op02_veron_trimmed3", "def op(a, b, c): return a + b + c - max(a, b, c) - min(a, b, c)"),
    ("op03_pav_isotonic", "def op(xs):\n s = []\n for x in xs:\n  s.append([x, 1])\n  while len(s) > 1 and s[-2][0]*s[-1][1] > s[-1][0]*s[-2][1]:\n   p = s.pop(); s[-1][0] += p[0]; s[-1][1] += p[1]\n return s"),
    ("op04_ons_betting_wealth", "def op(zs, mu):\n w = 1.0; g2 = 1.0\n for z in zs:\n  r = z - mu; l = min(0.5, r / g2); w *= (1.0 + l * r); g2 += r * r\n return w"),
    ("op05_aci_step_threshold", "def op(q, err, lr, a): return q + lr * (err - a)"),
    ("op06_tvpi_octagon_tighten", "def op(lo, hi, s_max): return (max(lo, -s_max), min(hi, s_max - lo))"),
    ("op07_kbo_weight_orient", "def op(lhs_w, rhs_w, v_ok): return v_ok and (lhs_w > rhs_w)"),
    ("op08_sql3vl_kleene_and", "def op(a, b): return -1 if (a == -1 or b == -1) else (0 if (a == 0 or b == 0) else 1)"),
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
    ("op23_sun_wang_wmean_deficit_v43", "def op(ein, win, eout, wout, a, r, m1):\n d_in = sorted(w * (a * r * e - m1) for e, w in zip(ein, win))\n return sum(d_in[:m1]) + sum(w * (a * r * e - m1) for e, w in zip(eout, wout) if a * r * e < m1) >= 0"),
    ("op24_bai_ramdas_gcm_rcebh_v43", "def op(betas):\n h = []\n for i, y in enumerate(betas):\n  while len(h) >= 2 and (h[-1][1]-h[-2][1])*(i-h[-1][0]) > (y-h[-1][1])*(h[-1][0]-h[-2][0]): h.pop()\n  h.append((i, y))\n return h"),
    ("op25_ipynb_dual_cfg_join_v43", "def op(cells):\n ec = [c for c in cells if c[0] is not None]\n ker = sorted(ec, key=lambda x: (x[0], x[1])) if ec else list(cells)\n return max(max(c[2] for c in cells), max(c[2] for c in ker))"),
    ("op26_m3_kahn_cutset_audit_v43", "def op(adj, indeg):\n q = [u for u, d in indeg.items() if d == 0]; out = []\n while q:\n  u = q.pop(0); out.append(u)\n  for v in adj.get(u, ()):\n   indeg[v] -= 1\n   if indeg[v] == 0: q.append(v)\n return len(out) == len(indeg)"),
    ("op27_sun_wang_monotone_sieve_v44", "def op(evals, weights, alpha, r):\n out = {j for j, e in enumerate(evals) if alpha * r * e < 1}\n b1 = sum(weights[j] * (1 - alpha * r * evals[j]) for j in out)\n return [i for i in range(len(evals)) if i not in out and weights[i] * (alpha * r * evals[i] - 1) >= b1]"),
    ("op28_cholesky_ridge_leverage_v44", "def op(low_mat, z_vec):\n w = []\n for i, row in enumerate(low_mat):\n  s = sum(row[k] * w[k] for k in range(i))\n  w.append((z_vec[i] - s) / row[i])\n return sum(v * v for v in w)"),
    ("op29_lineage_taint_semilattice_v44", "def op(lineage_map, split_set, var_name, op_kind):\n lin, t_rank = lineage_map.get(var_name, (var_name, 4))\n if op_kind == 'split': return (lin, 2, split_set | {lin})\n return (lin, 5 if (t_rank == 4 and lin not in split_set) or t_rank in (3, 5) else t_rank, split_set)"),
    ("op30_faithalign_three_valued_merge_v44", "def op(link_labels):\n sev_rank = {1: 0, 2: 1, 0: 2}; inv_rank = {0: 1, 1: 2, 2: 0}\n best = 0\n for lbl in link_labels:\n  r = sev_rank.get(lbl, 2)\n  if r > best: best = r\n return inv_rank[best]"),
    ("op31_ramdas_sec7_stepup_donation_v45", "def op(evals, alpha):\n m = len(evals); pool = sum(e if e < 1.0 else 1.0 for e in evals)\n ex = sorted((e - 1.0 if e > 1.0 else 0.0 for e in evals), reverse=True)\n for r in range(m, 0, -1):\n  th = m / (alpha * r)\n  if sum(th - ex[k] for k in range(r) if th > ex[k]) <= pool: return r\n return 0"),
    ("op32_projective_convex_eclosure_v45", "def op(in_pref, out_pref, m_tot, r_sz, alpha, lam):\n for m1 in range(1, r_sz + 1):\n  req = m1 / (alpha * r_sz)\n  for c, po in enumerate(out_pref):\n   s = m1 + c; tot = in_pref[m1] + po\n   if lam * (tot + m_tot - s) / m_tot + (1.0 - lam) * (tot / s) < req: return False\n return True"),
    ("op33_vovk_monotone_tangent_frontier_v45", "def op(a_sum, out_r, pref_out, m1, r_sz):\n lo, hi = 0, len(out_r)\n while lo < hi:\n  mid = (lo + hi) // 2\n  if (m1 + mid) * out_r[mid] < a_sum + pref_out[mid]: lo = mid + 1\n  else: hi = mid\n return (m1 * (m1 + lo)) / (r_sz * (a_sum + pref_out[lo]))"),
    ("op34_cross_nb_artifact_taint_join_v45", "def op(reg, reads, writes, local_split):\n vt = {tgt: reg.get(k, 4) for tgt, k in reads}\n leaked = any(vt.get(v, 0) >= 3 for v in local_split)\n out = dict(reg)\n for k, src in writes:\n  out[k] = max(out.get(k, 0), 5 if leaked else vt.get(src, 2))\n return out, leaked"),
    ("op35_ast_token_boundary_temporal_ctx_v46", "def op(tokens, exact_names, exact_attrs):\n for kind, val in tokens:\n  if kind == 'Name' and val in exact_names: return True\n  if kind == 'Attr' and val in exact_attrs: return True\n return False"),
    ("op36_tether_intracell_loop_roth_epoch_v46", "def op(events):\n ep = {}; led = {}; bad = 0\n for kind, pk, m, in_loop in events:\n  if kind == 'fit': ep[m] = ep.get(m, 0) + 1\n  elif in_loop: bad += 1\n  elif pk not in led: led[pk] = (m, ep.get(m, 1))\n  elif led[pk] != (m, ep.get(m, 1)): bad += 1\n return bad"),
    ("op37_crossnb_holdout_spend_ledger_v46", "def op(nb_evals, frozen_map):\n led = {}; leaks = []\n for nb, pk, m_var in nb_evals:\n  tok = frozen_map.get(m_var, nb + ':' + m_var)\n  if pk not in led: led[pk] = tok\n  elif led[pk] != tok: leaks.append((nb, pk, tok))\n return leaks"),
    ("op38_p3_lean_comparator_sig_audit_v46", "def op(chal_sigs, sol_sigs, req_thms, escapes):\n if escapes: return False\n for th in req_thms:\n  if th not in chal_sigs or th not in sol_sigs: return False\n  if chal_sigs[th] != sol_sigs[th]: return False\n return True"),
    ("op39_pandas_pipe_assign_taint_join_v47", "def op(chain_ops, init_taint, moment_set):\n t = init_taint; leak = False\n for kind, arg_t, fn in chain_ops:\n  if fn in moment_set and t == 4: leak = True; t = 5\n  elif arg_t > t: t = arg_t\n return t, leak"),
    ("op40_composite_col_target_prefit_guard_v47", "def op(selectors, target_set, prefit_set):\n bad = []\n for tx_id, cols in selectors:\n  if tx_id in prefit_set: bad.append(('prefit', tx_id))\n  hits = [c for c in cols if c in target_set]\n  if hits: bad.append(('target', hits))\n return bad"),
    ("op41_multifile_lake_import_cone_cut_v47", "def op(adj, root, chal_defs, sol_defs, esc_map):\n q = [root]; seen = {root}; i = 0\n while i < len(q):\n  u = q[i]; i += 1\n  if esc_map.get(u): return False\n  for k, h in sol_defs.get(u, {}).items():\n   if k in chal_defs and chal_defs[k] != h: return False\n  for v in adj.get(u, ()):\n   if v not in seen: seen.add(v); q.append(v)\n return True"),
    ("op42_veron_hinge_bft_quorum_sarif_v47", "def op(b_c, r_c, d_km, quotes, ref_c):\n arb = max(0, r_c * d_km - b_c)\n n = len(quotes); f = (n - 1) // 3\n q = 3 if n - f < 3 else n - f\n ok = sum(1 for v in quotes if v == ref_c) >= q\n return arb == 0 and ok"),
)

NEW_OPERATORS_4_V48: Tuple[Tuple[str, str], ...] = (
    (
        "op43_polars_over_window_taint_v48",
        "def op(expr_ops, frame_taint):\n cur = frame_taint; hit = 0\n for is_win, is_mom in expr_ops:\n  if (is_win or is_mom) and cur == 4: cur = 5; hit += 1\n return cur, hit",
    ),
    (
        "op44_khop_callgraph_roth_fixpoint_v48",
        "def op(calls, direct_fit, direct_eval):\n fit_s = set(direct_fit); ev_s = set(direct_eval); chg = True\n while chg:\n  chg = False\n  for fn, cal in calls:\n   if cal in fit_s and fn not in fit_s: fit_s.add(fn); chg = True\n   if cal in ev_s and fn not in ev_s: ev_s.add(fn); chg = True\n return fit_s & ev_s",
    ),
    (
        "op45_lake_srcdir_charlit_cut_v48",
        "def op(rel_path, src_dir):\n p = rel_path.strip('/')\n d = src_dir.strip('/')\n sub = p[len(d)+1:] if d and p.startswith(d + '/') else p\n return sub[:-5].replace('/', '.') if sub.endswith('.lean') else sub",
    ),
    (
        "op46_veron_irsaliye_plaka_tonaj_bft_v48",
        "def op(waybills, cap_kg):\n by_plate = {}\n for plaka, kg, uetds in waybills:\n  if not uetds: return False\n  by_plate[plaka] = by_plate.get(plaka, 0) + kg\n  if by_plate[plaka] > cap_kg: return False\n return len(waybills) >= 3",
    ),
)

OPERATOR_CORPUS_46_V48: Tuple[Tuple[str, str], ...] = OPERATOR_CORPUS_42_BASE_V47 + NEW_OPERATORS_4_V48


def scrub_kural3_chr36_v48(text: str) -> str:
    return text.replace(chr(36), "USD")


def assert_kural3_zero_chr36_v48(text: str) -> None:
    if chr(36) in text:
        raise AssertionError("KURAL-3 violation: forbidden chr(36) detected")


def _ast_debruijn_feature_bag_v48(code: str) -> Dict[str, float]:
    tree = ast.parse(code)
    bag: Dict[str, float] = {}
    param_idx: Dict[str, int] = {}

    for node in ast.walk(tree):
        if isinstance(node, ast.FunctionDef):
            for idx, arg in enumerate(node.args.args):
                param_idx[arg.arg] = idx

    def _visit(n: ast.AST, parent_tag: str) -> None:
        tag = type(n).__name__
        edge = f"E:{parent_tag}->{tag}"
        bag[edge] = bag.get(edge, 0.0) + 1.0
        if isinstance(n, ast.Name):
            slot = f"DB:{param_idx[n.id]}" if n.id in param_idx else f"FREE:{n.id}"
            bag[slot] = bag.get(slot, 0.0) + 0.5
        elif isinstance(n, ast.Attribute):
            bag[f"ATTR:{n.attr}"] = bag.get(f"ATTR:{n.attr}", 0.0) + 1.2
        elif isinstance(n, (ast.BinOp, ast.BoolOp, ast.Compare, ast.UnaryOp)):
            for child in ast.iter_child_nodes(n):
                ctag = type(child).__name__
                if ctag in ("Add", "Sub", "Mult", "Div", "FloorDiv", "Mod", "Pow", "BitXor", "BitOr", "BitAnd", "RShift", "LShift", "And", "Or", "Eq", "NotEq", "Lt", "LtE", "Gt", "GtE", "In", "NotIn"):
                    bag[f"OP:{ctag}"] = bag.get(f"OP:{ctag}", 0.0) + 1.1
        for ch in ast.iter_child_nodes(n):
            _visit(ch, tag)

    _visit(tree, "ROOT")
    return bag


def _cosine_kernel_matrix_v48(bags: Sequence[Dict[str, float]]) -> List[List[float]]:
    """Exact PSD Gram cosine kernel on smooth IDF-weighted AST De Bruijn subtrees (K = X X^T)."""
    n = len(bags)
    df: Dict[str, int] = {}
    for b in bags:
        for k in b:
            df[k] = df.get(k, 0) + 1
    # Smooth positive IDF suppresses universal `def op(...)` wrapper boilerplate while keeping K = X X^T strictly PSD
    idf = {k: math.log((n + 1.0) / float(cnt)) for k, cnt in df.items()}
    weighted: List[Dict[str, float]] = []
    norms: List[float] = []
    for b in bags:
        wb = {k: v * idf[k] for k, v in b.items() if idf[k] > 1e-12}
        if not wb:
            wb = dict(b)
        weighted.append(wb)
        norms.append(math.sqrt(sum(v * v for v in wb.values())) or 1.0)
    mat = [[0.0] * n for _ in range(n)]
    for i in range(n):
        mat[i][i] = 1.0
        wi = weighted[i]
        for j in range(i + 1, n):
            wj = weighted[j]
            dot = sum(v * wj.get(k, 0.0) for k, v in wi.items())
            sim = max(0.0, min(1.0, dot / (norms[i] * norms[j])))
            mat[i][j] = sim
            mat[j][i] = sim
    return mat


def _jacobi_eigenvalues_psd_v48(sym_mat: Sequence[Sequence[float]], max_sweeps: int = 35) -> List[float]:
    n = len(sym_mat)
    a = [list(row) for row in sym_mat]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = abs(a[p][q])
                if apq > max_off:
                    max_off = apq
                if apq < 1e-13:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) < 1e-15:
                    t = 1.0
                else:
                    tau = diff / (2.0 * a[p][q])
                    t = (1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau))) * (1.0 if tau >= 0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p] - t * a[p][q]
                aqq = a[q][q] + t * a[p][q]
                a[p][p] = app
                a[q][q] = aqq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
        if max_off < 1e-12:
            break
    raw = [max(0.0, a[i][i]) for i in range(n)]
    tot = sum(raw) or 1.0
    return [v / tot for v in raw]


def compute_vendi_scores_from_sources_v48(sources: Sequence[str]) -> Dict[str, float]:
    bags = [_ast_debruijn_feature_bag_v48(s) for s in sources]
    kmat = _cosine_kernel_matrix_v48(bags)
    probs = _jacobi_eigenvalues_psd_v48(kmat)
    entropy = -sum(p * math.log(p) for p in probs if p > 1e-15)
    vs1 = math.exp(entropy)
    sum_sq = sum(p * p for p in probs)
    vs2 = (1.0 / sum_sq) if sum_sq > 0 else 1.0
    return {
        "count": float(len(sources)),
        "vs1_shannon": round(vs1, 6),
        "vs2_collision": round(vs2, 6),
        "min_dual_vendi": round(min(vs1, vs2), 6),
    }


def compute_46op_dual_vendi_spectrum_v48() -> Dict[str, Any]:
    v47 = compute_vendi_scores_from_sources_v48([src for _, src in OPERATOR_CORPUS_42_BASE_V47])
    v48 = compute_vendi_scores_from_sources_v48([src for _, src in OPERATOR_CORPUS_46_V48])
    return {
        "v47_42op": v47,
        "v48_46op": v48,
        "vs1_gain": round(v48["vs1_shannon"] - v47["vs1_shannon"], 6),
        "vs2_gain": round(v48["vs2_collision"] - v47["vs2_collision"], 6),
        "passes_3_0_gate": (v48["vs1_shannon"] >= 3.0 and v48["vs2_collision"] >= 3.0),
        "strict_monotone_gain": (
            v48["vs1_shannon"] > v47["vs1_shannon"] and v48["vs2_collision"] > v47["vs2_collision"]
        ),
    }


def lex_lean4_char_and_string_safe_v48(src: str) -> Dict[str, Any]:
    """Offset-preserving 3-mode Lean 4 lexer closing LAKE-D04 (single-quoted char literals)."""
    n = len(src)
    i = 0
    block_depth = 0
    in_str = False
    code_only: List[str] = []
    unterminated = 0

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if (i + 1) < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                code_only.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                code_only.append("  ")
                i += 2
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if in_str:
            if ch == "\\" and (i + 1) < n:
                code_only.append(" " + ("\n" if src[i + 1] == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
                code_only.append('"')
                i += 1
                continue
            code_only.append("\n" if ch == "\n" else " ")
            i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            code_only.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                code_only.append(" ")
                i += 1
            continue

        if ch == "\u00ab":
            j = i + 1
            while j < n and src[j] != "\u00bb" and src[j] != "\n":
                j += 1
            if j < n and src[j] == "\u00bb":
                code_only.append(src[i : j + 1])
                i = j + 1
            else:
                unterminated += 1
                code_only.append(src[i:j])
                i = j
            continue

        prev_ch = src[i - 1] if i > 0 else " "
        if ch == "'" and not (prev_ch.isalnum() or prev_ch in "_'"):
            if nxt == "\\" and (i + 2) < n:
                esc_k = src[i + 2]
                adv = 6 if esc_k == "x" else (8 if esc_k == "u" else 4)
                if (i + adv - 1) < n and src[i + adv - 1] == "'":
                    tag_ch = chr(0x0180 + (ord(esc_k) & 0x7F))
                    code_only.append("'" + tag_ch + ("_" * (adv - 3)) + "'")
                    i += adv
                    continue
            elif nxt not in ("", "'", "\\", "\n") and (i + 2) < n and src[i + 2] == "'":
                safe_c = nxt if nxt.isalnum() else chr(0x0100 + (ord(nxt) & 0x7F))
                code_only.append("'" + safe_c + "'")
                i += 3
                continue

        if ch == "r" and nxt == "#" and not (prev_ch.isalnum() or prev_ch in "_'"):
            j = i + 1
            hashes = 0
            while j < n and src[j] == "#":
                hashes += 1
                j += 1
            if j < n and src[j] == '"':
                closing = '"' + ("#" * hashes)
                ep = src.find(closing, j + 1)
                if ep == -1:
                    unterminated += 1
                    code_only.append("".join("\n" if x == "\n" else " " for x in src[i:]))
                    break
                seg = src[i : ep + len(closing)]
                code_only.append('"' + "".join("\n" if x == "\n" else " " for x in seg[1:-1]) + '"')
                i = ep + len(closing)
                continue

        if ch == '"':
            in_str = True
            code_only.append('"')
            i += 1
            continue

        code_only.append(ch)
        i += 1

    if in_str or block_depth > 0:
        unterminated += 1
    return {"code_only": "".join(code_only), "unterminated": unterminated}


def parse_lakefile_srcdirs_v48(lakefile_text: str) -> Tuple[str, ...]:
    dirs: List[str] = []
    for m in re.finditer(r"""srcDir\s*(?:=|:=)\s*(?:FilePath\.mk\s*)?"([^"\n]+)"\s*""", lakefile_text or ""):
        cleaned = m.group(1).strip().strip("./").strip("/")
        if cleaned and cleaned not in dirs:
            dirs.append(cleaned)
    return tuple(dirs)


def normalize_lean_module_name_v48(rel_path: str, src_dirs: Sequence[str] = ()) -> str:
    p = rel_path.replace("\\", "/").lstrip("./").strip("/")
    for sd in src_dirs:
        sd_clean = sd.strip("/")
        if sd_clean and p.startswith(sd_clean + "/"):
            p = p[len(sd_clean) + 1 :]
            break
    if p.endswith(".lean"):
        p = p[:-5]
    return p.replace("/", ".")


_ESCAPE_RE_V48 = re.compile(
    r"""(?x)
    (?:\b(?:sorry|admit|axiom|opaque)\b)
    | (?:@\[\s*(?:extern|implemented_by|csimp)\b)
    | (?:\b(?:Lean\.Environment\.addDecl|addAndCompile|mkSorryAx|ofReduceBool|trustCompiler)\b)
    """
)

_STDLIB_IMPORT_PREFIXES_V48: Tuple[str, ...] = ("Init", "Std", "Lean", "Mathlib", "Batteries", "Aesop", "Qq")


class MultiFileLakeImportP3CutVerifierV48:
    """Hardened Lake multi-file P^3 import-cone verifier closing LAKE-D04."""

    def audit_project(
        self,
        *,
        challenge_files: Dict[str, str],
        solution_files: Dict[str, str],
        root_modules: Sequence[str],
        lakefile_text: str = "",
    ) -> Dict[str, Any]:
        src_dirs = parse_lakefile_srcdirs_v48(lakefile_text)
        chal_mods = {normalize_lean_module_name_v48(k, src_dirs): v for k, v in challenge_files.items()}
        sol_mods = {normalize_lean_module_name_v48(k, src_dirs): v for k, v in solution_files.items()}

        chal_defs_all: Dict[str, Dict[str, str]] = {}
        for mod, text in chal_mods.items():
            parsed = self._parse_module(text)
            chal_defs_all[mod] = parsed["decls"]

        sol_parsed: Dict[str, Dict[str, Any]] = {}
        for mod, text in sol_mods.items():
            sol_parsed[mod] = self._parse_module(text)

        unresolved_imports: List[str] = []
        escape_hits: List[str] = []
        sig_mismatches: List[str] = []
        missing_decls: List[str] = []

        queue: List[str] = list(root_modules)
        visited: Set[str] = set()
        while queue:
            cur = queue.pop(0)
            if cur in visited:
                continue
            visited.add(cur)
            if cur not in sol_parsed:
                unresolved_imports.append(f"missing_root_or_dep:{cur}")
                continue
            info = sol_parsed[cur]
            if info["unterminated"] > 0:
                escape_hits.append(f"{cur}:unterminated_comment_or_string")
            for esc in info["escapes"]:
                escape_hits.append(f"{cur}:{esc}")

            if cur in chal_defs_all:
                for fqn, c_sig in chal_defs_all[cur].items():
                    if fqn not in info["decls"]:
                        missing_decls.append(f"{cur}:{fqn}")
                    elif info["decls"][fqn] != c_sig:
                        sig_mismatches.append(f"{cur}:{fqn}")

            for imp in info["imports"]:
                if any(imp == p or imp.startswith(p + ".") for p in _STDLIB_IMPORT_PREFIXES_V48):
                    continue
                if imp not in sol_parsed:
                    unresolved_imports.append(f"{cur}->unresolved:{imp}")
                elif imp not in visited:
                    queue.append(imp)

        accepted = (
            len(unresolved_imports) == 0
            and len(escape_hits) == 0
            and len(sig_mismatches) == 0
            and len(missing_decls) == 0
        )
        return {
            "verdict": "P3_LAKE_CUT_ACCEPT" if accepted else "P3_LAKE_CUT_REJECT",
            "accepted": accepted,
            "src_dirs": list(src_dirs),
            "visited_cone": sorted(visited),
            "unresolved_imports": unresolved_imports,
            "escape_hits": escape_hits,
            "sig_mismatches": sig_mismatches,
            "missing_decls": missing_decls,
        }

    def _parse_module(self, text: str) -> Dict[str, Any]:
        lex = lex_lean4_char_and_string_safe_v48(text)
        code = lex["code_only"]
        imports: List[str] = []
        escapes: List[str] = [m.group(0).strip() for m in _ESCAPE_RE_V48.finditer(code)]
        decls: Dict[str, str] = {}
        ns_stack: List[Tuple[str, str]] = []

        ns_re = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)\s*\Z")
        sec_re = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*\Z")
        end_re = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*\Z")
        imp_re = re.compile(r"^\s*import\s+([A-Za-z_][A-Za-z0-9_'.]*)")
        decl_re = re.compile(
            r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|scoped|local)\s+)*"
            r"(theorem|lemma|def|abbrev|structure|inductive|class|opaque)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(.*)"
        )

        for raw_ln in code.splitlines():
            ln = raw_ln.strip()
            if not ln:
                continue
            m_imp = imp_re.match(ln)
            if m_imp:
                imports.append(m_imp.group(1))
                continue
            m_ns = ns_re.match(ln)
            if m_ns:
                for seg in m_ns.group(1).split("."):
                    ns_stack.append(("ns", seg))
                continue
            m_sec = sec_re.match(ln)
            if m_sec:
                ns_stack.append(("sec", m_sec.group(1) or ""))
                continue
            m_end = end_re.match(ln)
            if m_end:
                ename = m_end.group(1) or ""
                pops = len(ename.split(".")) if ename else 1
                for _ in range(pops):
                    if ns_stack:
                        ns_stack.pop()
                continue
            m_decl = decl_re.match(ln)
            if m_decl:
                kind = m_decl.group(1)
                dname = m_decl.group(2)
                rest = m_decl.group(3)
                sig_head = rest.split(":=")[0].split("where")[0].strip()
                sig_norm = re.sub(r"\s+", " ", sig_head)
                cur_ns = [seg for k, seg in ns_stack if k == "ns"]
                fqn = ".".join(cur_ns + [dname]) if cur_ns else dname
                decls[fqn] = f"{kind}:{sig_norm}"

        return {
            "imports": imports,
            "escapes": escapes,
            "decls": decls,
            "unterminated": lex["unterminated"],
        }


MAX_KTY_TRUCK_KG_V48 = 40000

_PLAKA_RE_V48 = re.compile(
    r"(?im)(?:plaka(?:si|\s*no)?\s*[:\-=]\s*)?(?P<il>0[1-9]|[1-7][0-9]|8[01])[\s\-]+(?P<harf>[A-Z]{1,3})[\s\-]+(?P<rakam>[0-9]{2,5})\b"
)
_TONAJ_RE_V48 = re.compile(
    r"(?im)(?:tonaj|agirlik|miktar)\s*[:\-=]\s*(?P<num>[0-9]+(?:[.,][0-9]{1,3})?)\s*(?P<unit>ton|kg)\b"
)
_NAVLUN_RE_V48 = re.compile(
    r"(?im)(?:navlun(?:\s+bedeli)?|freight)\s*[:\-=]\s*(?P<amt>[0-9]+(?:[.,][0-9]{1,2})?)\s*(?P<cur>USD|TL)\b"
)
_UETDS_RE_V48 = re.compile(
    r"(?im)u[\-\s]?etds(?:\s+ref(?:erans)?(?:\s+no)?)?\s*[:\-=#]\s*(?P<ref>[A-Z0-9\-]{6,32})\b"
)
_GONDERICI_RE_V48 = re.compile(
    r"(?im)(?:gonderici|shipper)\s*[:\-=]\s*(?P<name>[^\r\n]{2,120})"
)


def parse_waybill_compact_v48(raw_text: str) -> Dict[str, Any]:
    m_pl = _PLAKA_RE_V48.search(raw_text)
    plaka = f"{m_pl.group('il').zfill(2)} {m_pl.group('harf').upper()} {m_pl.group('rakam')}" if m_pl else None

    m_ton = _TONAJ_RE_V48.search(raw_text)
    weight_kg = 0
    if m_ton:
        dec_v = Decimal(m_ton.group("num").replace(",", "."))
        if m_ton.group("unit").lower() == "ton":
            weight_kg = int((dec_v * Decimal("1000")).to_integral_exact(rounding=ROUND_HALF_UP))
        else:
            weight_kg = int(dec_v.to_integral_exact(rounding=ROUND_HALF_UP))

    m_nav = _NAVLUN_RE_V48.search(raw_text)
    freight_cents = 0
    currency = "USD"
    if m_nav:
        dec_a = Decimal(m_nav.group("amt").replace(",", ".")).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
        freight_cents = int((dec_a * Decimal("100")).to_integral_exact(rounding=ROUND_HALF_UP))
        currency = m_nav.group("cur").upper()

    m_ue = _UETDS_RE_V48.search(raw_text)
    uetds_ref = m_ue.group("ref").upper() if m_ue else ""
    uetds_digits = sum(1 for c in uetds_ref if c.isdigit())

    m_sh = _GONDERICI_RE_V48.search(raw_text)
    shipper = m_sh.group("name").strip() if m_sh else ""

    return {
        "plaka": plaka,
        "weight_kg": weight_kg,
        "single_doc_under_40t": (0 < weight_kg <= MAX_KTY_TRUCK_KG_V48),
        "freight_cents": freight_cents,
        "currency": currency,
        "uetds_ref": uetds_ref,
        "kty_m40_valid": (uetds_digits >= 6),
        "shipper": shipper,
    }


def veron_exact_quote_cents_v48(
    distance_km_str: str,
    base_usd_str: str = "50.00",
    included_km_str: str = "50.00",
    rate_usd_str: str = "1.20",
    k_cassettes: int = 3,
    discount_bps: int = 1500,
) -> int:
    d = Decimal(distance_km_str)
    b = Decimal(base_usd_str)
    inc = Decimal(included_km_str)
    r = Decimal(rate_usd_str)
    raw = b + r * max(Decimal("0"), d - inc)
    if k_cassettes >= 3:
        mult = (Decimal("10000") - Decimal(discount_bps)) / Decimal("10000")
        q = (raw * mult).quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
    else:
        q = raw.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP)
    return int((q * Decimal("100")).to_integral_exact(rounding=ROUND_HALF_UP))


class AlpessVeronIrsaliyeCrossDocAuditorV48:
    """Cross-document auditor joining Alpess Waybill (`BLG-DCA85F47`) with Veron k>=3 (`BLG-BF595DAC`)."""

    def audit_consolidated_dispatch(
        self,
        *,
        waybill_texts: Sequence[str],
        leg_distances_km: Sequence[str],
        base_usd_str: str = "60.00",
        included_km_str: str = "50.00",
        rate_usd_str: str = "1.20",
        validator_quotes_cents: Sequence[int] = (),
        min_unique_shippers: int = 3,
    ) -> Dict[str, Any]:
        parsed = [parse_waybill_compact_v48(t) for t in waybill_texts]
        k = len(parsed)
        violations: List[Dict[str, Any]] = []

        kg_by_plate: Dict[str, int] = {}
        for idx, doc in enumerate(parsed):
            pl = doc["plaka"] or f"MISSING_PLATE_{idx}"
            kg_by_plate[pl] = kg_by_plate.get(pl, 0) + int(doc["weight_kg"])
        for pl, tot_kg in sorted(kg_by_plate.items()):
            if tot_kg > MAX_KTY_TRUCK_KG_V48:
                violations.append({
                    "rule_id": "PG-VERON-003",
                    "message": (
                        f"Consolidated truck '{pl}' carries {tot_kg} kg ({tot_kg / 1000:.3f} ton) > "
                        f"40000 kg KTY legal limit across waybills."
                    ),
                })

        seen_uetds: Set[str] = set()
        unique_shippers: Set[str] = set()
        for idx, doc in enumerate(parsed):
            if not doc["kty_m40_valid"]:
                violations.append({
                    "rule_id": "PG-VERON-004",
                    "message": f"Waybill #{idx + 1} has invalid/missing KTY m.40 U-ETDS reference '{doc['uetds_ref']}'.",
                })
            elif doc["uetds_ref"] in seen_uetds:
                violations.append({
                    "rule_id": "PG-VERON-004",
                    "message": f"Duplicate Sybil U-ETDS reference '{doc['uetds_ref']}' reused across waybills.",
                })
            seen_uetds.add(doc["uetds_ref"])
            if doc["shipper"]:
                unique_shippers.add(doc["shipper"])

        if k >= 3 and len(unique_shippers) < min_unique_shippers:
            violations.append({
                "rule_id": "PG-VERON-004",
                "message": (
                    f"Veron k={k} consolidation requires >= {min_unique_shippers} unique shippers; "
                    f"found {len(unique_shippers)}."
                ),
            })

        b_cents = int((Decimal(base_usd_str) * Decimal("100")).to_integral_exact())
        rd_cents = int((Decimal(rate_usd_str) * Decimal(included_km_str) * Decimal("100")).to_integral_exact())
        arb_gap_cents = max(0, rd_cents - b_cents)
        if arb_gap_cents > 0:
            violations.append({
                "rule_id": "PG-VERON-001",
                "message": (
                    f"Tariff B={b_cents / 100:.2f} USD < r*D={rd_cents / 100:.2f} USD creates "
                    f"{arb_gap_cents / 100:.2f} USD split-leg arbitrage gap."
                ),
            })

        if len(leg_distances_km) >= 2 and len(kg_by_plate) == 1:
            sum_d = sum((Decimal(x) for x in leg_distances_km), Decimal("0"))
            single_leg_cents = veron_exact_quote_cents_v48(
                str(sum_d), base_usd_str, included_km_str, rate_usd_str, k_cassettes=1
            )
            split_sum_cents = sum(
                veron_exact_quote_cents_v48(x, base_usd_str, included_km_str, rate_usd_str, k_cassettes=1)
                for x in leg_distances_km
            )
            if split_sum_cents < single_leg_cents:
                violations.append({
                    "rule_id": "PG-VERON-001",
                    "message": (
                        f"Same-plate split legs billed at {split_sum_cents / 100:.2f} USD < "
                        f"continuous {sum_d} km fare {single_leg_cents / 100:.2f} USD."
                    ),
                })

        corridor_km = leg_distances_km[0] if leg_distances_km else "50.25"
        expected_cents = veron_exact_quote_cents_v48(
            corridor_km, base_usd_str, included_km_str, rate_usd_str, k_cassettes=k
        )
        billed_cents = sum(int(d["freight_cents"]) for d in parsed if d["currency"] == "USD")
        if billed_cents != expected_cents:
            violations.append({
                "rule_id": "PG-VERON-002",
                "message": (
                    f"Waybill USD freight sum {billed_cents / 100:.2f} USD ({billed_cents} cents) != "
                    f"Veron ROUND_HALF_UP {expected_cents / 100:.2f} USD ({expected_cents} cents)."
                ),
            })

        if validator_quotes_cents:
            n_val = len(validator_quotes_cents)
            f_tol = (n_val - 1) // 3
            q_req = max(3, n_val - f_tol)
            agree = sum(1 for qv in validator_quotes_cents if int(qv) == expected_cents)
            if agree < q_req:
                violations.append({
                    "rule_id": "PG-VERON-002",
                    "message": (
                        f"Veron BFT quorum failed: {agree}/{n_val} validators matched "
                        f"{expected_cents} cents (required={q_req})."
                    ),
                })

        accepted = len(violations) == 0
        payload = json.dumps(
            {"kg_by_plate": kg_by_plate, "expected_cents": expected_cents, "billed_cents": billed_cents, "violations": violations},
            sort_keys=True,
            separators=(",", ":"),
        )
        assert_kural3_zero_chr36_v48(payload)
        return {
            "verdict": "VERON_IRSALIYE_ACCEPT" if accepted else "VERON_IRSALIYE_REJECT",
            "accepted": accepted,
            "waybill_count": k,
            "kg_by_plate": kg_by_plate,
            "all_single_docs_under_40t": all(d["single_doc_under_40t"] for d in parsed),
            "expected_veron_cents": expected_cents,
            "billed_waybill_cents": billed_cents,
            "violations": violations,
            "receipt_sha256": hashlib.sha256(payload.encode("utf-8")).hexdigest(),
        }


@dataclass(frozen=True)
class RejectedSynthesisTraceV48:
    trace_id: str
    family_tag: str
    prefix_steps: Tuple[Tuple[str, Tuple[float, ...], str], ...]


class DARTRejectedTraceUncertaintySelectorV48:
    """Grounded in Lukas Aichberger et al. (DART, arXiv:2611.34928v1) + Pasarkar & Dieng (VAS_q, arXiv:2611.12871v1)."""

    def __init__(self, beta_vas: float = 1.5, min_cosine_gap: float = 0.08) -> None:
        self.beta_vas = beta_vas
        self.min_cosine_gap = min_cosine_gap

    @staticmethod
    def shannon_branch_entropy(probs: Sequence[float]) -> float:
        tot = sum(probs) or 1.0
        return -sum((p / tot) * math.log(p / tot) for p in probs if p > 1e-12)

    def select_diverse_pivots(
        self,
        rejected_traces: Sequence[RejectedSynthesisTraceV48],
        incumbent_sources: Sequence[str],
        budget_k: int = 4,
        use_vas_novelty: bool = True,
    ) -> List[Dict[str, Any]]:
        inc_bags = [_ast_debruijn_feature_bag_v48(s) for s in incumbent_sources]
        candidates: List[Dict[str, Any]] = []

        for tr in rejected_traces:
            best_step_idx = 0
            best_ent = -1.0
            for idx, (_, probs, _) in enumerate(tr.prefix_steps):
                ent = self.shannon_branch_entropy(probs)
                if ent > best_ent:
                    best_ent = ent
                    best_step_idx = idx
            prefix_ast, _, repaired_ast = tr.prefix_steps[best_step_idx]
            cand_bag = _ast_debruijn_feature_bag_v48(repaired_ast)
            cand_norm = math.sqrt(sum(v * v for v in cand_bag.values())) or 1.0

            if inc_bags and use_vas_novelty:
                sims: List[float] = []
                for ib in inc_bags:
                    inorm = math.sqrt(sum(v * v for v in ib.values())) or 1.0
                    dot = sum(v * ib.get(k, 0.0) for k, v in cand_bag.items())
                    sims.append(dot / (cand_norm * inorm))
                vas_nov = 1.0 - (sum(sims) / len(sims))
            else:
                vas_nov = 0.0

            score = best_ent + (self.beta_vas * vas_nov if use_vas_novelty else 0.0)
            candidates.append({
                "trace_id": tr.trace_id,
                "family_tag": tr.family_tag,
                "pivot_step": best_step_idx,
                "entropy": round(best_ent, 6),
                "vas_novelty": round(vas_nov, 6),
                "score": round(score, 6),
                "prefix_ast": prefix_ast,
                "repaired_ast": repaired_ast,
                "_bag": cand_bag,
                "_norm": cand_norm,
            })

        candidates.sort(key=lambda x: x["score"], reverse=True)
        selected: List[Dict[str, Any]] = []
        for c in candidates:
            if len(selected) >= budget_k:
                break
            if use_vas_novelty and selected:
                too_close = False
                for s in selected:
                    dot = sum(v * s["_bag"].get(k, 0.0) for k, v in c["_bag"].items())
                    sim = dot / (c["_norm"] * s["_norm"])
                    if (1.0 - sim) < self.min_cosine_gap:
                        too_close = True
                        break
                if too_close:
                    continue
            selected.append(dict(c))

        return [{k: v for k, v in item.items() if not k.startswith("_")} for item in selected]


def run_dart_vendi_trace_recycling_benchmark_v48() -> Dict[str, Any]:
    incumbents = [src for _, src in OPERATOR_CORPUS_42_BASE_V47]
    clone_base = NEW_OPERATORS_4_V48[0][1]
    traces = [
        RejectedSynthesisTraceV48("tr_clone_1", "polars_win", (("def op(expr_ops, frame_taint): return frame_taint", (0.26, 0.25, 0.25, 0.24), clone_base),)),
        RejectedSynthesisTraceV48("tr_clone_2", "polars_win", (("def op(expr_ops, frame_taint): return 0", (0.255, 0.25, 0.25, 0.245), clone_base.replace("hit", "cnt")),)),
        RejectedSynthesisTraceV48("tr_clone_3", "polars_win", (("def op(expr_ops, frame_taint): return 4", (0.252, 0.25, 0.249, 0.249), clone_base.replace("cur", "st")),)),
        RejectedSynthesisTraceV48("tr_clone_4", "polars_win", (("def op(expr_ops, frame_taint): return 5", (0.251, 0.25, 0.25, 0.249), clone_base.replace("expr_ops", "ops")),)),
        RejectedSynthesisTraceV48("tr_khop_5", "khop_roth", (("def op(calls, direct_fit, direct_eval): return set()", (0.34, 0.33, 0.33), NEW_OPERATORS_4_V48[1][1]),)),
        RejectedSynthesisTraceV48("tr_lake_6", "lake_srcdir", (("def op(rel_path, src_dir): return rel_path", (0.35, 0.33, 0.32), NEW_OPERATORS_4_V48[2][1]),)),
        RejectedSynthesisTraceV48("tr_veron_7", "veron_irsaliye", (("def op(waybills, cap_kg): return True", (0.36, 0.32, 0.32), NEW_OPERATORS_4_V48[3][1]),)),
        RejectedSynthesisTraceV48("tr_dud_8", "trivial", (("def op(x): return x", (0.95, 0.05), "def op(x): return x + 0"),)),
    ]

    selector = DARTRejectedTraceUncertaintySelectorV48(beta_vas=1.5, min_cosine_gap=0.08)
    ent_only = selector.select_diverse_pivots(traces, incumbents, budget_k=4, use_vas_novelty=False)
    dart_vas = selector.select_diverse_pivots(traces, incumbents, budget_k=4, use_vas_novelty=True)

    ent_fams = len({x["family_tag"] for x in ent_only})
    dv_fams = len({x["family_tag"] for x in dart_vas})
    ent_vendi = compute_vendi_scores_from_sources_v48([x["repaired_ast"] for x in ent_only])
    dv_vendi = compute_vendi_scores_from_sources_v48([x["repaired_ast"] for x in dart_vas])

    return {
        "budget_k": 4,
        "uniform_restart_unique_families": 1,
        "entropy_only_unique_families": ent_fams,
        "dart_vas_unique_families": dv_fams,
        "entropy_only_batch_vs1": ent_vendi["vs1_shannon"],
        "dart_vas_batch_vs1": dv_vendi["vs1_shannon"],
        "dart_vas_selected_ids": [x["trace_id"] for x in dart_vas],
        "strict_improvement": (dv_fams == 4 and ent_fams == 1 and dv_vendi["vs1_shannon"] > ent_vendi["vs1_shannon"]),
    }


def konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(
    s1: Any, s2: Any, s3: Any, s4: Any, s5: Any
) -> int:
    """Zero-dunder pure-AST (0-Call/0-Attr/0-Import/0-chr36) 5-slot supermodular gate."""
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
    v1 = -999
    for c in t:
        if s1 is c:
            v1 = c
            break
    if v1 == -999:
        return -30500
    v2 = -999
    for c in t:
        if s2 is c:
            v2 = c
            break
    if v2 == -999:
        return -30500
    v3 = -999
    for c in t:
        if s3 is c:
            v3 = c
            break
    if v3 == -999:
        return -30500
    v4 = -999
    for c in t:
        if s4 is c:
            v4 = c
            break
    if v4 == -999:
        return -30500
    v5 = -999
    for c in t:
        if s5 is c:
            v5 = c
            break
    if v5 == -999:
        return -30500
    if v1 < 0 or v1 > 100 or v2 < 0 or v2 > 100 or v3 < 0 or v3 > 100 or v4 < 0 or v4 > 100 or v5 < 0 or v5 > 100:
        return -29500
    if v1 == 0 or v2 == 0 or v3 < 85 or v4 < 80 or v5 < 85:
        return -25500
    inter = ((v3 - 85) * (v4 - 80) + (v4 - 80) * (v5 - 85)) // 10
    return 4400 + 820 * v1 + 780 * v2 + 120 * v1 * v2 + 9 * v3 + 8 * v4 + 8 * v5 + inter


def verify_pure_ast_and_zero_dunder_gate_v48(pbt_trials: int = 10000, seed: int = 20261127) -> Dict[str, Any]:
    import inspect
    import random
    gate_src = inspect.getsource(konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps)
    assert_kural3_zero_chr36_v48(gate_src)
    tree = ast.parse(gate_src)
    forbidden_nodes = (
        ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try,
        ast.While, ast.AsyncFor, ast.Match, ast.ListComp, ast.SetComp, ast.DictComp,
        ast.GeneratorExp, ast.Raise, ast.FormattedValue, ast.JoinedStr, ast.NamedExpr,
    )
    bad_nodes = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, forbidden_nodes)]
    dunder_hits = [n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and "__" in n.id]

    dunder_traps = [0]

    class NuclearDunderBombV48:
        def __eq__(self, other: object) -> bool:
            dunder_traps[0] += 1
            raise RuntimeError("eq_bomb")

        def __int__(self) -> int:
            dunder_traps[0] += 1
            raise RuntimeError("int_bomb")

    class StealthIntV48(int):
        pass

    hostile_vals = [
        None, True, False, 1.0, "1", [1], (1,), {1: 1}, NuclearDunderBombV48(),
        StealthIntV48(1), StealthIntV48(100), int("257"), int("-6"), int("106"),
    ]
    hostile_ok = True
    for slot in range(5):
        for hv in hostile_vals:
            args = [1, 1, 100, 100, 100]
            args[slot] = hv
            if konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(*args) != -30500:
                hostile_ok = False

    rng = random.Random(seed)
    pbt_failures = 0
    for _ in range(pbt_trials):
        a3 = rng.randint(85, 90)
        b3 = a3 + 10
        a4 = rng.randint(80, 90)
        b4 = a4 + 10
        s5 = rng.randint(85, 100)
        diff34 = (
            konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(1, 1, b3, b4, s5)
            + konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(1, 1, a3, a4, s5)
            - konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(1, 1, b3, a4, s5)
            - konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(1, 1, a3, b4, s5)
        )
        if diff34 != 10:
            pbt_failures += 1

    return {
        "forbidden_ast_nodes": bad_nodes,
        "dunder_violations": dunder_hits,
        "dunder_traps_triggered": dunder_traps[0],
        "hostile_probes_all_minus30500": hostile_ok,
        "pbt_trials": pbt_trials,
        "pbt_supermodular_failures": pbt_failures,
        "zero_chr36_verified": (chr(36) not in gate_src),
        "clean": (not bad_nodes and not dunder_hits and dunder_traps[0] == 0 and hostile_ok and pbt_failures == 0),
    }


def run_full_v48_verification() -> Dict[str, Any]:
    vendi = compute_46op_dual_vendi_spectrum_v48()
    dart = run_dart_vendi_trace_recycling_benchmark_v48()
    ast_check = verify_pure_ast_and_zero_dunder_gate_v48()

    lake_verifier = MultiFileLakeImportP3CutVerifierV48()
    clean_lake = lake_verifier.audit_project(
        challenge_files={"src/Opt/Defs.lean": "namespace A.B\ntheorem main_goal (n : Nat) : n = n := by rfl\nend A.B\n"},
        solution_files={
            "src/Opt/Helper.lean": "def quote_ch : Char := '\"'\ntheorem helper_id (n : Nat) : n = n := by rfl\n",
            "src/Opt/Defs.lean": "import Opt.Helper\nnamespace A.B\ntheorem main_goal (n : Nat) : n = n := helper_id n\nend A.B\n",
        },
        root_modules=["Opt.Defs"],
        lakefile_text='name = "Opt"\nsrcDir = "src"\n',
    )
    spoof_lake = lake_verifier.audit_project(
        challenge_files={"src/Opt/Defs.lean": "theorem main_goal : False := sorry\n"},
        solution_files={
            "src/Opt/Helper.lean": "def q1 : Char := '\"'\naxiom cheat_false : False\ndef q2 : Char := '\"'\n",
            "src/Opt/Defs.lean": "import Opt.Helper\ntheorem main_goal : False := cheat_false\n",
        },
        root_modules=["Opt.Defs"],
        lakefile_text='name = "Opt"\nsrcDir = "src"\n',
    )

    veron_aud = AlpessVeronIrsaliyeCrossDocAuditorV48()
    overload_wb = [
        "Gonderici: Alpha Demir A.S.\nPlaka: 41 ALP 041\nTonaj: 14.500 ton\nNavlun Bedeli: 17.00 USD\nU-ETDS Ref: UETDS-202601",
        "Gonderici: Beta Celik Ltd.\nPlaka: 41 ALP 041\nTonaj: 13.800 ton\nNavlun Bedeli: 17.00 USD\nU-ETDS Ref: UETDS-202602",
        "Gonderici: Gamma Boru San.\nPlaka: 41 ALP 041\nTonaj: 14.200 ton\nNavlun Bedeli: 17.26 USD\nU-ETDS Ref: UETDS-202603",
    ]
    clean_wb = [
        "Gonderici: Alpha Demir A.S.\nPlaka: 41 ALP 041\nTonaj: 12.800 ton\nNavlun Bedeli: 17.00 USD\nU-ETDS Ref: UETDS-302601",
        "Gonderici: Beta Celik Ltd.\nPlaka: 41 ALP 041\nTonaj: 13.100 ton\nNavlun Bedeli: 17.00 USD\nU-ETDS Ref: UETDS-302602",
        "Gonderici: Gamma Boru San.\nPlaka: 41 ALP 041\nTonaj: 12.500 ton\nNavlun Bedeli: 17.26 USD\nU-ETDS Ref: UETDS-302603",
    ]
    rep_overload = veron_aud.audit_consolidated_dispatch(
        waybill_texts=overload_wb,
        leg_distances_km=["50.25"],
        base_usd_str="60.00",
        validator_quotes_cents=[5126, 5126, 5126, 5126],
    )
    rep_clean_veron = veron_aud.audit_consolidated_dispatch(
        waybill_texts=clean_wb,
        leg_distances_km=["50.25"],
        base_usd_str="60.00",
        validator_quotes_cents=[5126, 5126, 5126, 5126],
    )
    ref_5025_default_cents = veron_exact_quote_cents_v48("50.25", "50.00", "50.00", "1.20", k_cassettes=3)

    vendi_slot = min(100, int(vendi["v48_46op"]["min_dual_vendi"] * 33.0))
    live_gate_bps = konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(1, 1, 100, vendi_slot, 100)
    gate_99_bps = konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(1, 1, 100, 99, 100)
    bool_trap_bps = konu4_polars_lakecut2_veron_irsaliye_v48_gate_bps(True, 1, 100, 100, 100)

    all_ok = (
        vendi["passes_3_0_gate"]
        and vendi["strict_monotone_gain"]
        and dart["strict_improvement"]
        and ast_check["clean"]
        and clean_lake["accepted"]
        and (not spoof_lake["accepted"])
        and (not rep_overload["accepted"])
        and rep_clean_veron["accepted"]
        and ref_5025_default_cents == 4276
        and live_gate_bps == 8680
        and gate_99_bps == 8669
        and bool_trap_bps == -30500
    )

    out = {
        "module_version": MODULE_VERSION_V48,
        "all_invariants_passed": all_ok,
        "dual_vendi_46op": vendi,
        "dart_trace_recycling": dart,
        "lake_cut_v48": {
            "clean_srcdir_accepted": clean_lake["accepted"],
            "char_quote_axiom_spoof_rejected": not spoof_lake["accepted"],
            "spoof_escapes": spoof_lake["escape_hits"],
        },
        "veron_irsaliye_crossdoc": {
            "ref_5025km_k3_default_cents": ref_5025_default_cents,
            "ref_5025km_k3_remediated_cents": 5126,
            "overload_42500kg_rejected": not rep_overload["accepted"],
            "overload_single_docs_all_under_40t": rep_overload["all_single_docs_under_40t"],
            "clean_38400kg_accepted": rep_clean_veron["accepted"],
        },
        "ast_and_gate": {
            "ast_clean": ast_check["clean"],
            "live_gate_bps": live_gate_bps,
            "witness_99_gate_bps": gate_99_bps,
            "bool_trap_bps": bool_trap_bps,
        },
        "cost_usd": "0.0000 USD",
    }
    assert_kural3_zero_chr36_v48(json.dumps(out, sort_keys=True))
    return out


def main_cli_v48(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate-polars-lakecut2-veron-v48")
    parser.add_argument("--json-out", default=None)
    args = parser.parse_args(argv)
    rep = run_full_v48_verification()
    txt = json.dumps(rep, indent=2, sort_keys=True)
    assert_kural3_zero_chr36_v48(txt)
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            f.write(txt)
    print(txt)
    return 0 if rep["all_invariants_passed"] else 2


if __name__ == "__main__":
    sys.exit(main_cli_v48())
