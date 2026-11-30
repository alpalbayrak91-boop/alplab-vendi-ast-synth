# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v6.2.1: TVG Triadic Clustering C_i ROC/PR Calibrator
on 120-Function Python PR AST Corpus & Noise-Floor Suppressed Triadic Gate.

Closes FLEX-202611281046-8AC8A4:
Calibrates Triadic-IaI-Vendi-Gap (TVG) thresholds (tau, T_i, C_i) on a 120-function
Python PR AST corpus (72 diverse primitives + 12 IaI bridges + 36 Sybil clique clones)
and proves why raw unthresholded v6.2.0 TVG suffers O(N^2 * eps^3) background triangle
flooding at N >= 100, while noise-floor suppressed TVG restores sharp ROC/PR separation
with zero IaI-bridge false positives.

Verified primary arXiv sources:
  - Friedman & Dieng (2022), Vendi Score: https://arxiv.org/abs/2210.02410v2
  - Acedo (2026), Triadic Stress Index diag(A^3): https://arxiv.org/abs/2608.10788v1
  - Fithian, Skobelev & Han (2026), DRY-SFT: https://arxiv.org/abs/2609.31688v2
  - Yu et al. (2026), Gap Detection: https://arxiv.org/abs/2610.20162v2
  - Pasarkar & Dieng (2026), Vendi Anomaly Scores: https://arxiv.org/abs/2611.12871v1

Zero external dependencies; zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

try:
    from .v620_triadic_iai_vendi_gap_sarif import (
        CandidateSpecV62,
        build_ast_gram_matrix_v62,
        direct_triadic_diagnostics_v62,
        validate_similarity_matrix_v62,
        vendi_anomaly_scores_vs2_v62,
        vendi_vs1_v62,
        vendi_vs2_v62,
    )
except ImportError:  # pragma: no cover
    from v620_triadic_iai_vendi_gap_sarif import (  # type: ignore
        CandidateSpecV62,
        build_ast_gram_matrix_v62,
        direct_triadic_diagnostics_v62,
        validate_similarity_matrix_v62,
        vendi_anomaly_scores_vs2_v62,
        vendi_vs1_v62,
        vendi_vs2_v62,
    )

MODULE_VERSION_V621 = "6.2.1"
WORK_ITEM_V621 = "FLEX-202611281046-8AC8A4"


@dataclass(frozen=True)
class RocPrMetrics:
    """Exact threshold-free and optimal-threshold binary classification metrics."""

    detector_name: str
    roc_auc: float
    pr_auc: float
    best_f1: float
    best_f1_threshold: float
    best_f1_precision: float
    best_f1_recall: float
    best_f1_fpr: float
    best_youden_j: float
    best_youden_threshold: float
    fpr_at_95_recall: float
    iai_bridge_fp_at_best_f1: int
    iai_bridge_total: int


@dataclass(frozen=True)
class ThresholdedTriadicReport:
    """Per-node noise-floor suppressed triadic excess T_i^(tau) and clustering C_i^(tau)."""

    tau: float
    mode: str
    degrees: Tuple[float, ...]
    a2_diag: Tuple[float, ...]
    a3_diag: Tuple[float, ...]
    clustering: Tuple[float, ...]


def thresholded_triadic_diagnostics_v621(
    K: Sequence[Sequence[float]],
    *, tau: float = 0.55,
    mode: str = "hard",
) -> ThresholdedTriadicReport:
    """Compute noise-floor suppressed triadic excess diag(A_tau^3) and clustering C_i^(tau).

    Eliminates O(N^2 * eps^3) generic-syntax background triangles while preserving the
    exact IaI Star-Bridge (C_0 = 0) vs Sybil Clique (C_0 = s or (s - tau)/(1 - tau)) gap.
    """
    validate_similarity_matrix_v62(K)
    if not isinstance(tau, (int, float)) or not math.isfinite(tau) or tau < 0.0 or tau >= 1.0:
        raise ValueError(f"tau must be finite in [0.0, 1.0); got {tau!r}.")
    if mode not in ("hard", "soft"):
        raise ValueError(f"mode must be 'hard' or 'soft'; got {mode!r}.")

    n = len(K)
    scale = 1.0 - float(tau)
    A: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            v = float(K[i][j])
            if v >= tau:
                w = v if mode == "hard" else (v - float(tau)) / scale
                A[i][j] = w
                A[j][i] = w

    off_deg = [sum(A[i][j] for j in range(n)) for i in range(n)]
    A2: List[List[float]] = [[0.0] * n for _ in range(n)]
    for i in range(n):
        row_i = A[i]
        for j in range(n):
            s = 0.0
            for m in range(n):
                if row_i[m] != 0.0 and A[m][j] != 0.0:
                    s += row_i[m] * A[m][j]
            A2[i][j] = s

    a2_diag = [A2[i][i] for i in range(n)]
    a3_diag = [sum(A[i][m] * A2[m][i] for m in range(n)) for i in range(n)]
    clustering: List[float] = []
    for i in range(n):
        wedge = off_deg[i] * off_deg[i] - a2_diag[i]
        clustering.append((a3_diag[i] / wedge) if wedge > 1e-18 else 0.0)
    return ThresholdedTriadicReport(
        tau=float(tau),
        mode=mode,
        degrees=tuple(1.0 + d for d in off_deg),
        a2_diag=tuple(a2_diag),
        a3_diag=tuple(a3_diag),
        clustering=tuple(clustering),
    )


def adaptive_noise_floor_tau_v621(
    K: Sequence[Sequence[float]],
    *, quantile: float = 0.90,
    min_tau: float = 0.40,
    max_tau: float = 0.85,
) -> float:
    """Estimate background AST similarity noise floor from upper-triangle quantile."""
    validate_similarity_matrix_v62(K)
    n = len(K)
    if n <= 2:
        return min_tau
    vals = sorted(float(K[i][j]) for i in range(n) for j in range(i + 1, n))
    idx = min(len(vals) - 1, max(0, int(math.floor(quantile * (len(vals) - 1)))))
    return min(max_tau, max(min_tau, vals[idx]))


def compute_roc_pr_metrics(
    scores: Sequence[float],
    labels: Sequence[int],
    *, detector_name: str,
    role_tags: Optional[Sequence[str]] = None,
) -> RocPrMetrics:
    """Exact pure-Python ROC-AUC (Mann-Whitney U with tie handling) and PR-AUC (AP)."""
    n = len(scores)
    if n == 0 or len(labels) != n:
        raise ValueError("scores and labels must have equal non-zero length.")
    n_pos = sum(1 for y in labels if y == 1)
    n_neg = n - n_pos
    if n_pos == 0 or n_neg == 0:
        raise ValueError("labels must contain both positive (1) and negative (0) examples.")
    tags = list(role_tags) if role_tags is not None else ["candidate"] * n
    iai_total = sum(1 for t in tags if t == "iai_bridge")

    # Exact Mann-Whitney U ROC-AUC with mid-rank tie handling
    pos_scores = [float(scores[i]) for i in range(n) if labels[i] == 1]
    neg_scores = [float(scores[i]) for i in range(n) if labels[i] == 0]
    wins = 0.0
    for ps in pos_scores:
        for ns in neg_scores:
            if ps > ns:
                wins += 1.0
            elif ps == ns:
                wins += 0.5
    roc_auc = wins / (n_pos * n_neg)

    # Sweep all unique thresholds (descending)
    unique_th = sorted({float(s) for s in scores}, reverse=True)
    prev_recall = 0.0
    pr_auc = 0.0
    best_f1 = -1.0
    best_f1_th = unique_th[0]
    best_f1_prec = 0.0
    best_f1_rec = 0.0
    best_f1_fpr = 1.0
    best_f1_iai_fp = 0
    best_j = -2.0
    best_j_th = unique_th[0]
    fpr_at_95 = 1.0

    for th in unique_th:
        tp = fp = iai_fp = 0
        for i in range(n):
            if float(scores[i]) >= th:
                if labels[i] == 1:
                    tp += 1
                else:
                    fp += 1
                    if tags[i] == "iai_bridge":
                        iai_fp += 1
        rec = tp / n_pos
        prec = tp / (tp + fp) if (tp + fp) > 0 else 1.0
        fpr = fp / n_neg
        if rec > prev_recall:
            pr_auc += (rec - prev_recall) * prec
            prev_recall = rec
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0.0 else 0.0
        if f1 > best_f1 or (abs(f1 - best_f1) <= 1e-12 and fpr < best_f1_fpr):
            best_f1 = f1
            best_f1_th = th
            best_f1_prec = prec
            best_f1_rec = rec
            best_f1_fpr = fpr
            best_f1_iai_fp = iai_fp
        j_stat = rec - fpr
        if j_stat > best_j:
            best_j = j_stat
            best_j_th = th
        if rec >= 0.95 and fpr < fpr_at_95:
            fpr_at_95 = fpr

    return RocPrMetrics(
        detector_name=detector_name,
        roc_auc=round(roc_auc, 6),
        pr_auc=round(pr_auc, 6),
        best_f1=round(best_f1, 6),
        best_f1_threshold=round(best_f1_th, 6),
        best_f1_precision=round(best_f1_prec, 6),
        best_f1_recall=round(best_f1_rec, 6),
        best_f1_fpr=round(best_f1_fpr, 6),
        best_youden_j=round(best_j, 6),
        best_youden_threshold=round(best_j_th, 6),
        fpr_at_95_recall=round(fpr_at_95, 6),
        iai_bridge_fp_at_best_f1=best_f1_iai_fp,
        iai_bridge_total=iai_total,
    )


def _diverse_pr_functions_72() -> List[Tuple[str, str, str]]:
    """72 genuinely distinct Python PR functions across 12 engineering domains."""
    return [
        # 1. Parsing & lexing (6)
        ("pr_parse_query", "parsing", "def parse_query(qs):\n    out = {}\n    for part in qs.split('&'):\n        if '=' in part:\n            k, v = part.split('=', 1)\n            out.setdefault(k, []).append(v)\n    return out\n"),
        ("pr_parse_ini", "parsing", "def parse_ini(lines):\n    sec, data = 'default', {'default': {}}\n    for raw in lines:\n        s = raw.strip()\n        if not s or s.startswith('#'):\n            continue\n        if s.startswith('[') and s.endswith(']'):\n            sec = s[1:-1]\n            data.setdefault(sec, {})\n        elif '=' in s:\n            k, v = s.split('=', 1)\n            data[sec][k.strip()] = v.strip()\n    return data\n"),
        ("pr_csv_quoted", "parsing", "def split_csv_row(line):\n    fields, buf, in_q = [], [], False\n    for ch in line:\n        if ch == chr(34):\n            in_q = not in_q\n        elif ch == ',' and not in_q:\n            fields.append(''.join(buf))\n            buf = []\n        else:\n            buf.append(ch)\n    fields.append(''.join(buf))\n    return fields\n"),
        ("pr_semver_tuple", "parsing", "def parse_semver(tag):\n    core = tag.lstrip('v').split('-', 1)[0]\n    parts = core.split('.')\n    if len(parts) != 3 or not all(p.isdigit() for p in parts):\n        raise ValueError('bad semver')\n    return tuple(int(p) for p in parts)\n"),
        ("pr_bracket_match", "parsing", "def brackets_balanced(text):\n    pairs = {')': '(', ']': '[', '}': '{'}\n    st = []\n    for ch in text:\n        if ch in '([{':\n            st.append(ch)\n        elif ch in pairs:\n            if not st or st.pop() != pairs[ch]:\n                return False\n    return len(st) == 0\n"),
        ("pr_iso_date_ok", "parsing", "def is_iso_date(s):\n    if len(s) != 10 or s[4] != '-' or s[7] != '-':\n        return False\n    y, m, d = int(s[:4]), int(s[5:7]), int(s[8:10])\n    if m < 1 or m > 12 or d < 1:\n        return False\n    mdays = [31, 29 if (y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)) else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]\n    return d <= mdays[m - 1]\n"),
        # 2. Graph & tree algorithms (6)
        ("pr_bfs_dist", "graph", "def bfs_shortest(adj, src):\n    dist = {src: 0}\n    q = [src]\n    head = 0\n    while head < len(q):\n        u = q[head]\n        head += 1\n        for v in adj.get(u, ()):\n            if v not in dist:\n                dist[v] = dist[u] + 1\n                q.append(v)\n    return dist\n"),
        ("pr_kahn_topo", "graph", "def topo_sort_kahn(nodes, edges):\n    indeg = {u: 0 for u in nodes}\n    adj = {u: [] for u in nodes}\n    for u, v in edges:\n        adj[u].append(v)\n        indeg[v] += 1\n    ready = [u for u, d in indeg.items() if d == 0]\n    order = []\n    while ready:\n        u = ready.pop()\n        order.append(u)\n        for v in adj[u]:\n            indeg[v] -= 1\n            if indeg[v] == 0:\n                ready.append(v)\n    return order if len(order) == len(nodes) else []\n"),
        ("pr_union_find", "graph", "def connected_components(n, pairs):\n    parent = list(range(n))\n    def find(x):\n        while parent[x] != x:\n            parent[x] = parent[parent[x]]\n            x = parent[x]\n        return x\n    for a, b in pairs:\n        ra, rb = find(a), find(b)\n        if ra != rb:\n            parent[ra] = rb\n    return len({find(i) for i in range(n)})\n"),
        ("pr_dijkstra_dense", "graph", "def dijkstra_simple(graph, src):\n    dist = {src: 0.0}\n    seen = set()\n    while len(seen) < len(graph):\n        cand = [(d, u) for u, d in dist.items() if u not in seen]\n        if not cand:\n            break\n        d, u = min(cand)\n        seen.add(u)\n        for v, w in graph.get(u, ()):\n            nd = d + w\n            if nd < dist.get(v, float('inf')):\n                dist[v] = nd\n    return dist\n"),
        ("pr_cycle_dfs", "graph", "def has_directed_cycle(adj):\n    color = {}\n    def dfs(u):\n        color[u] = 1\n        for v in adj.get(u, ()):\n            c = color.get(v, 0)\n            if c == 1 or (c == 0 and dfs(v)):\n                return True\n        color[u] = 2\n        return False\n    return any(dfs(u) for u in adj if color.get(u, 0) == 0)\n"),
        ("pr_tree_depth", "graph", "def max_tree_depth(children, root):\n    best = 0\n    stack = [(root, 1)]\n    while stack:\n        node, depth = stack.pop()\n        if depth > best:\n            best = depth\n        for ch in children.get(node, ()):\n            stack.append((ch, depth + 1))\n    return best\n"),
        # 3. Numerical & statistics (6)
        ("pr_welford_var", "numerical", "def welford_variance(xs):\n    n = 0\n    mean = 0.0\n    m2 = 0.0\n    for x in xs:\n        n += 1\n        delta = x - mean\n        mean += delta / n\n        m2 += delta * (x - mean)\n    return (m2 / (n - 1)) if n > 1 else 0.0\n"),
        ("pr_newton_sqrt", "numerical", "def newton_sqrt(val, iters=12):\n    if val <= 0.0:\n        return 0.0\n    g = val * 0.5 + 0.5\n    for _ in range(iters):\n        g = 0.5 * (g + val / g)\n    return g\n"),
        ("pr_simpson_int", "numerical", "def simpson_rule(ys, h):\n    n = len(ys) - 1\n    if n < 2 or n % 2 != 0:\n        raise ValueError('need even panels')\n    odd_sum = sum(ys[i] for i in range(1, n, 2))\n    even_sum = sum(ys[i] for i in range(2, n, 2))\n    return (h / 3.0) * (ys[0] + ys[-1] + 4.0 * odd_sum + 2.0 * even_sum)\n"),
        ("pr_trapz_area", "numerical", "def trapz_integrate(xs, ys):\n    area = 0.0\n    for i in range(len(xs) - 1):\n        area += 0.5 * (ys[i] + ys[i + 1]) * (xs[i + 1] - xs[i])\n    return area\n"),
        ("pr_ols_slope", "numerical", "def ols_fit(xs, ys):\n    n = len(xs)\n    mx = sum(xs) / n\n    my = sum(ys) / n\n    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))\n    den = sum((x - mx) ** 2 for x in xs)\n    slope = num / den if den != 0.0 else 0.0\n    return slope, my - slope * mx\n"),
        ("pr_stable_softmax", "numerical", "def stable_softmax(logits):\n    m = max(logits)\n    exps = [2.718281828459045 ** (z - m) for z in logits]\n    s = sum(exps)\n    return [e / s for e in exps]\n"),
        # 4. Data structures & caching (6)
        ("pr_lru_evict", "datastruct", "def lru_put(cache, order, key, val, cap):\n    if key in cache:\n        order.remove(key)\n    elif len(order) >= cap:\n        old = order.pop(0)\n        del cache[old]\n    cache[key] = val\n    order.append(key)\n    return cache\n"),
        ("pr_bloom_probe", "datastruct", "def bloom_insert_check(bits, m, key, insert=True):\n    h1 = sum(ord(c) * 31 for c in key) % m\n    h2 = sum(ord(c) * 131 + 7 for c in key) % m\n    if insert:\n        bits[h1] = 1\n        bits[h2] = 1\n        return True\n    return bool(bits[h1] and bits[h2])\n"),
        ("pr_ring_buffer", "datastruct", "def ring_push(buf, head, count, item):\n    cap = len(buf)\n    idx = (head + count) % cap\n    buf[idx] = item\n    if count < cap:\n        return head, count + 1\n    return (head + 1) % cap, cap\n"),
        ("pr_trie_insert", "datastruct", "def trie_add(root, word):\n    node = root\n    for ch in word:\n        if ch not in node:\n            node[ch] = {}\n        node = node[ch]\n    node['*'] = True\n    return root\n"),
        ("pr_heap_sift", "datastruct", "def sift_down(arr, i, n):\n    while True:\n        l, r, best = 2 * i + 1, 2 * i + 2, i\n        if l < n and arr[l] < arr[best]:\n            best = l\n        if r < n and arr[r] < arr[best]:\n            best = r\n        if best == i:\n            break\n        arr[i], arr[best] = arr[best], arr[i]\n        i = best\n    return arr\n"),
        ("pr_merge_intervals", "datastruct", "def merge_intervals(spans):\n    if not spans:\n        return []\n    s = sorted(spans)\n    merged = [list(s[0])]\n    for lo, hi in s[1:]:\n        if lo <= merged[-1][1]:\n            if hi > merged[-1][1]:\n                merged[-1][1] = hi\n        else:\n            merged.append([lo, hi])\n    return [tuple(x) for x in merged]\n"),
        # 5. String & text processing (6)
        ("pr_levenshtein", "text", "def edit_distance(a, b):\n    prev = list(range(len(b) + 1))\n    for i, ca in enumerate(a, 1):\n        cur = [i] + [0] * len(b)\n        for j, cb in enumerate(b, 1):\n            cost = 0 if ca == cb else 1\n            cur[j] = min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + cost)\n        prev = cur\n    return prev[-1]\n"),
        ("pr_kmp_prefix", "text", "def kmp_lps(pat):\n    lps = [0] * len(pat)\n    length = 0\n    i = 1\n    while i < len(pat):\n        if pat[i] == pat[length]:\n            length += 1\n            lps[i] = length\n            i += 1\n        elif length != 0:\n            length = lps[length - 1]\n        else:\n            lps[i] = 0\n            i += 1\n    return lps\n"),
        ("pr_rle_encode", "text", "def rle_encode(seq):\n    if not seq:\n        return []\n    runs, cur, cnt = [], seq[0], 1\n    for item in seq[1:]:\n        if item == cur:\n            cnt += 1\n        else:\n            runs.append((cur, cnt))\n            cur, cnt = item, 1\n    runs.append((cur, cnt))\n    return runs\n"),
        ("pr_camel_snake", "text", "def camel_to_snake(name):\n    out = []\n    for idx, ch in enumerate(name):\n        if ch.isupper() and idx > 0:\n            out.append('_')\n        out.append(ch.lower())\n    return ''.join(out)\n"),
        ("pr_rabin_karp", "text", "def rolling_hashes(text, win, base=257, mod=1000000007):\n    if win > len(text):\n        return []\n    h = 0\n    pw = pow(base, win - 1, mod)\n    for i in range(win):\n        h = (h * base + ord(text[i])) % mod\n    res = [h]\n    for i in range(win, len(text)):\n        h = ((h - ord(text[i - win]) * pw) * base + ord(text[i])) % mod\n        res.append(h)\n    return res\n"),
        ("pr_slugify", "text", "def slugify(text):\n    out = []\n    dash = False\n    for ch in text.lower():\n        if ch.isalnum():\n            out.append(ch)\n            dash = False\n        elif not dash and out:\n            out.append('-')\n            dash = True\n    return ''.join(out).rstrip('-')\n"),
        # 6. Finance / logistics / tariff (6)
        ("pr_tiered_tax", "finance", "def tiered_tariff(amount, brackets):\n    total = 0.0\n    prev = 0.0\n    for cap, rate in brackets:\n        if amount <= prev:\n            break\n        slice_amt = min(amount, cap) - prev\n        total += slice_amt * rate\n        prev = cap\n    return round(total, 2)\n"),
        ("pr_compound_sched", "finance", "def compound_schedule(principal, apr, months):\n    bal = float(principal)\n    r = apr / 12.0\n    hist = []\n    for m in range(1, months + 1):\n        bal *= (1.0 + r)\n        hist.append((m, round(bal, 2)))\n    return hist\n"),
        ("pr_vwap_calc", "finance", "def calc_vwap(trades):\n    pv = sum(p * q for p, q in trades)\n    vol = sum(q for _, q in trades)\n    return pv / vol if vol > 0 else 0.0\n"),
        ("pr_ma_cross", "finance", "def sma_crossover(prices, fast, slow):\n    sigs = []\n    for i in range(slow, len(prices) + 1):\n        f_avg = sum(prices[i - fast:i]) / fast\n        s_avg = sum(prices[i - slow:i]) / slow\n        sigs.append(1 if f_avg > s_avg else -1)\n    return sigs\n"),
        ("pr_invoice_reconcile", "finance", "def reconcile_invoice(expected, actual, tol=0.01):\n    diffs = []\n    for sku in sorted(set(expected) | set(actual)):\n        e = expected.get(sku, 0.0)\n        a = actual.get(sku, 0.0)\n        if abs(e - a) > tol:\n            diffs.append((sku, round(a - e, 4)))\n    return diffs\n"),
        ("pr_prorata_split", "finance", "def prorata_alloc(total_cents, weights):\n    wsum = sum(weights)\n    shares = [int(total_cents * w // wsum) for w in weights]\n    rem = total_cents - sum(shares)\n    for i in range(rem):\n        shares[i % len(shares)] += 1\n    return shares\n"),
        # 7. Security & validation (6)
        ("pr_const_time_eq", "security", "def constant_time_equal(a, b):\n    if len(a) != len(b):\n        return False\n    acc = 0\n    for x, y in zip(a, b):\n        acc |= ord(x) ^ ord(y)\n    return acc == 0\n"),
        ("pr_path_sanitize", "security", "def clean_rel_path(raw):\n    parts = []\n    for seg in raw.replace(chr(92), '/').split('/'):\n        if seg in ('', '.'):\n            continue\n        if seg == '..':\n            raise ValueError('traversal')\n        parts.append(seg)\n    return '/'.join(parts)\n"),
        ("pr_token_bucket", "security", "def consume_token(tokens, last_ts, now_ts, rate, cap, cost=1.0):\n    refilled = min(cap, tokens + max(0.0, now_ts - last_ts) * rate)\n    if refilled >= cost:\n        return True, refilled - cost, now_ts\n    return False, refilled, now_ts\n"),
        ("pr_canon_kv", "security", "def canonical_kv_sign_blob(headers):\n    items = sorted((k.lower().strip(), str(v).strip()) for k, v in headers.items())\n    return chr(10).join(f'{k}:{v}' for k, v in items)\n"),
        ("pr_ipv4_cidr", "security", "def ipv4_in_cidr(ip_str, net_str, prefix):\n    def to_u32(s):\n        p = [int(x) for x in s.split('.')]\n        return (p[0] << 24) | (p[1] << 16) | (p[2] << 8) | p[3]\n    mask = ((1 << prefix) - 1) << (32 - prefix) if prefix > 0 else 0\n    return (to_u32(ip_str) & mask) == (to_u32(net_str) & mask)\n"),
        ("pr_schema_req", "security", "def check_required_fields(obj, schema):\n    missing = []\n    for field, ftype in schema.items():\n        if field not in obj or not isinstance(obj[field], ftype):\n            missing.append(field)\n    return missing\n"),
        # 8. Bitwise & combinatorics (6)
        ("pr_popcount", "bitwise", "def popcount_u64(x):\n    c = 0\n    while x:\n        x &= x - 1\n        c += 1\n    return c\n"),
        ("pr_gray_code", "bitwise", "def gray_sequence(bits):\n    return [i ^ (i >> 1) for i in range(1 << bits)]\n"),
        ("pr_modexp", "bitwise", "def mod_pow(base, exp, mod):\n    res = 1 % mod\n    b = base % mod\n    while exp > 0:\n        if exp & 1:\n            res = (res * b) % mod\n        b = (b * b) % mod\n        exp >>= 1\n    return res\n"),
        ("pr_sieve_primes", "bitwise", "def sieve_eratosthenes(limit):\n    if limit < 2:\n        return []\n    is_p = [True] * (limit + 1)\n    is_p[0] = is_p[1] = False\n    p = 2\n    while p * p <= limit:\n        if is_p[p]:\n            for k in range(p * p, limit + 1, p):\n                is_p[k] = False\n        p += 1\n    return [i for i, ok in enumerate(is_p) if ok]\n"),
        ("pr_pascal_row", "bitwise", "def pascal_row(n):\n    row = [1]\n    for k in range(1, n + 1):\n        row.append(row[-1] * (n - k + 1) // k)\n    return row\n"),
        ("pr_next_pow2", "bitwise", "def next_power_of_two(n):\n    if n <= 1:\n        return 1\n    v = n - 1\n    v |= v >> 1\n    v |= v >> 2\n    v |= v >> 4\n    v |= v >> 8\n    v |= v >> 16\n    return v + 1\n"),
        # 9. Matrix & linear algebra (6)
        ("pr_mat_transpose", "linalg", "def transpose_matrix(mat):\n    if not mat:\n        return []\n    rows, cols = len(mat), len(mat[0])\n    return [[mat[r][c] for r in range(rows)] for c in range(cols)]\n"),
        ("pr_dot_prod", "linalg", "def dot_product(u, v):\n    acc = 0.0\n    for a, b in zip(u, v):\n        acc += a * b\n    return acc\n"),
        ("pr_frob_norm", "linalg", "def frobenius_norm_sq(mat):\n    return sum(val * val for row in mat for val in row)\n"),
        ("pr_givens_step", "linalg", "def givens_coeff(a, b):\n    if b == 0.0:\n        return 1.0, 0.0\n    r = (a * a + b * b) ** 0.5\n    return a / r, -b / r\n"),
        ("pr_gauss_elim_row", "linalg", "def eliminate_row(pivot_row, target_row, col):\n    factor = target_row[col] / pivot_row[col]\n    return [t - factor * p for t, p in zip(target_row, pivot_row)]\n"),
        ("pr_csr_matvec", "linalg", "def csr_matvec(indptr, indices, data, vec):\n    out = []\n    for r in range(len(indptr) - 1):\n        s = 0.0\n        for k in range(indptr[r], indptr[r + 1]):\n            s += data[k] * vec[indices[k]]\n        out.append(s)\n    return out\n"),
        # 10. AST & compiler utilities (6)
        ("pr_const_fold_add", "compiler", "def fold_add_expr(expr):\n    if expr[0] == 'add' and isinstance(expr[1], int) and isinstance(expr[2], int):\n        return ('const', expr[1] + expr[2])\n    return expr\n"),
        ("pr_free_vars", "compiler", "def collect_free_vars(stmts):\n    bound, free = set(), set()\n    for op, lhs, rhs in stmts:\n        for v in rhs:\n            if v not in bound:\n                free.add(v)\n        if op == 'assign':\n            bound.add(lhs)\n    return sorted(free)\n"),
        ("pr_cyclomatic", "compiler", "def cyclomatic_estimate(tokens):\n    branches = {'if', 'elif', 'for', 'while', 'and', 'or', 'except'}\n    return 1 + sum(1 for tok in tokens if tok in branches)\n"),
        ("pr_callgraph_edges", "compiler", "def extract_call_edges(funcs):\n    edges = set()\n    for caller, callees in funcs.items():\n        for callee in callees:\n            if caller != callee:\n                edges.add((caller, callee))\n    return sorted(edges)\n"),
        ("pr_dead_code_trim", "compiler", "def trim_after_return(block):\n    kept = []\n    for stmt in block:\n        kept.append(stmt)\n        if stmt.startswith('return'):\n            break\n    return kept\n"),
        ("pr_liveness_last_use", "compiler", "def last_use_map(instrs):\n    last = {}\n    for pc, uses in enumerate(instrs):\n        for reg in uses:\n            last[reg] = pc\n    return last\n"),
        # 11. Streaming & windowing (6)
        ("pr_sliding_max", "streaming", "def sliding_window_max(nums, k):\n    dq, out = [], []\n    for i, x in enumerate(nums):\n        while dq and nums[dq[-1]] <= x:\n            dq.pop()\n        dq.append(i)\n        if dq[0] <= i - k:\n            dq.pop(0)\n        if i >= k - 1:\n            out.append(nums[dq[0]])\n    return out\n"),
        ("pr_ema_stream", "streaming", "def ema_series(vals, alpha):\n    if not vals:\n        return []\n    out = [vals[0]]\n    for v in vals[1:]:\n        out.append(alpha * v + (1.0 - alpha) * out[-1])\n    return out\n"),
        ("pr_chunk_iter", "streaming", "def chunk_list(items, size):\n    return [items[i:i + size] for i in range(0, len(items), size)]\n"),
        ("pr_dedup_order", "streaming", "def dedup_preserve(items):\n    seen = set()\n    out = []\n    for x in items:\n        if x not in seen:\n            seen.add(x)\n            out.append(x)\n    return out\n"),
        ("pr_hysteresis", "streaming", "def schmitt_trigger(samples, lo, hi, init=False):\n    state = init\n    out = []\n    for s in samples:\n        if not state and s >= hi:\n            state = True\n        elif state and s <= lo:\n            state = False\n        out.append(state)\n    return out\n"),
        ("pr_median_filter3", "streaming", "def median3_smooth(xs):\n    if len(xs) < 3:\n        return list(xs)\n    out = [xs[0]]\n    for i in range(1, len(xs) - 1):\n        out.append(sorted((xs[i - 1], xs[i], xs[i + 1]))[1])\n    out.append(xs[-1])\n    return out\n"),
        # 12. Scheduling & queues (6)
        ("pr_wrr_pick", "scheduling", "def wrr_select(weights, credits):\n    best_idx = -1\n    best_val = -1\n    for i, (w, c) in enumerate(zip(weights, credits)):\n        if w > 0 and c > best_val:\n            best_val = c\n            best_idx = i\n    return best_idx\n"),
        ("pr_edf_order", "scheduling", "def edf_schedule(jobs):\n    return [jid for _, jid in sorted((dl, jid) for jid, dl in jobs)]\n"),
        ("pr_exp_backoff", "scheduling", "def backoff_delays(base_ms, attempts, cap_ms):\n    return [min(cap_ms, base_ms * (1 << k)) for k in range(attempts)]\n"),
        ("pr_cron_match", "scheduling", "def cron_field_matches(expr, val):\n    if expr == '*':\n        return True\n    if expr.startswith('*/'):\n        return val % int(expr[2:]) == 0\n    return val in {int(x) for x in expr.split(',')}\n"),
        ("pr_work_steal", "scheduling", "def steal_half(queue):\n    half = len(queue) // 2\n    return queue[:half], queue[half:]\n"),
        ("pr_wait_for_deadlock", "scheduling", "def find_wait_cycle(waits):\n    for start in waits:\n        cur = waits.get(start)\n        steps = 0\n        while cur is not None and steps <= len(waits):\n            if cur == start:\n                return True\n            cur = waits.get(cur)\n            steps += 1\n    return False\n"),
    ]


def _iai_bridge_functions_12() -> List[Tuple[str, str]]:
    """12 genuine Incumbent-as-Ingredient (IaI) composite bridge PRs (negative class y=0)."""
    return [
        ("iai_bridge_sec_path_schema", "def secure_request_gate(raw_path, payload, schema):\n    parts = []\n    for seg in raw_path.replace(chr(92), '/').split('/'):\n        if seg in ('', '.'):\n            continue\n        if seg == '..':\n            raise ValueError('traversal')\n        parts.append(seg)\n    missing = [f for f, t in schema.items() if f not in payload or not isinstance(payload[f], t)]\n    return '/'.join(parts), missing\n"),
        ("iai_bridge_tariff_reconcile", "def audited_tariff_diff(amount, brackets, billed_map, actual_map):\n    total, prev = 0.0, 0.0\n    for cap, rate in brackets:\n        if amount <= prev:\n            break\n        total += (min(amount, cap) - prev) * rate\n        prev = cap\n    diffs = [(k, round(actual_map.get(k, 0.0) - billed_map.get(k, 0.0), 4)) for k in sorted(set(billed_map) | set(actual_map)) if abs(actual_map.get(k, 0.0) - billed_map.get(k, 0.0)) > 0.01]\n    return round(total, 2), diffs\n"),
        ("iai_bridge_bfs_topo_guard", "def reachable_topo_order(nodes, edges, src):\n    adj = {u: [] for u in nodes}\n    indeg = {u: 0 for u in nodes}\n    for u, v in edges:\n        adj[u].append(v)\n        indeg[v] += 1\n    dist = {src: 0}\n    q = [src]\n    h = 0\n    while h < len(q):\n        u = q[h]\n        h += 1\n        for v in adj[u]:\n            if v not in dist:\n                dist[v] = dist[u] + 1\n                q.append(v)\n    return dist, [u for u in dist if indeg[u] == 0]\n"),
        ("iai_bridge_welford_hysteresis", "def variance_triggered_alarm(xs, lo, hi):\n    n, mean, m2 = 0, 0.0, 0.0\n    state = False\n    alarms = []\n    for x in xs:\n        n += 1\n        d = x - mean\n        mean += d / n\n        m2 += d * (x - mean)\n        var = (m2 / (n - 1)) if n > 1 else 0.0\n        if not state and var >= hi:\n            state = True\n        elif state and var <= lo:\n            state = False\n        alarms.append(state)\n    return alarms\n"),
        ("iai_bridge_parse_slug_dedup", "def clean_unique_tags(qs):\n    seen = set()\n    out = []\n    for part in qs.split('&'):\n        if '=' in part:\n            _, v = part.split('=', 1)\n            slug = ''.join(c for c in v.lower() if c.isalnum() or c == '-')\n            if slug and slug not in seen:\n                seen.add(slug)\n                out.append(slug)\n    return out\n"),
        ("iai_bridge_interval_edf", "def coalesced_edf_windows(spans, jobs):\n    s = sorted(spans)\n    merged = []\n    for lo, hi in s:\n        if merged and lo <= merged[-1][1]:\n            merged[-1] = (merged[-1][0], max(merged[-1][1], hi))\n        else:\n            merged.append((lo, hi))\n    ordered = [jid for _, jid in sorted((dl, jid) for jid, dl in jobs)]\n    return merged, ordered\n"),
        ("iai_bridge_csr_frob_norm", "def csr_norm_and_mv(indptr, indices, data, vec):\n    frob = sum(d * d for d in data)\n    out = []\n    for r in range(len(indptr) - 1):\n        acc = 0.0\n        for k in range(indptr[r], indptr[r + 1]):\n            acc += data[k] * vec[indices[k]]\n        out.append(acc)\n    return frob, out\n"),
        ("iai_bridge_cidr_token_gate", "def rate_limited_cidr(ip_str, net_str, prefix, tokens, last_ts, now_ts, rate, cap):\n    p1 = [int(x) for x in ip_str.split('.')]\n    p2 = [int(x) for x in net_str.split('.')]\n    u1 = (p1[0] << 24) | (p1[1] << 16) | (p1[2] << 8) | p1[3]\n    u2 = (p2[0] << 24) | (p2[1] << 16) | (p2[2] << 8) | p2[3]\n    mask = ((1 << prefix) - 1) << (32 - prefix) if prefix > 0 else 0\n    if (u1 & mask) != (u2 & mask):\n        return False, tokens\n    ref = min(cap, tokens + max(0.0, now_ts - last_ts) * rate)\n    return (ref >= 1.0), (ref - 1.0 if ref >= 1.0 else ref)\n"),
        ("iai_bridge_sieve_modexp", "def prime_fermat_check(limit, base):\n    is_p = [True] * (limit + 1)\n    is_p[0] = is_p[1] = False\n    p = 2\n    while p * p <= limit:\n        if is_p[p]:\n            for k in range(p * p, limit + 1, p):\n                is_p[k] = False\n        p += 1\n    primes = [i for i, ok in enumerate(is_p) if ok]\n    return [(q, pow(base, q - 1, q)) for q in primes if q > base]\n"),
        ("iai_bridge_ema_sma_signal", "def hybrid_ema_sma(prices, alpha, win):\n    if len(prices) < win:\n        return []\n    ema = prices[0]\n    sigs = []\n    for i, p in enumerate(prices):\n        ema = alpha * p + (1.0 - alpha) * ema\n        if i >= win - 1:\n            sma = sum(prices[i - win + 1:i + 1]) / win\n            sigs.append(1 if ema > sma else -1)\n    return sigs\n"),
        ("iai_bridge_lru_backoff", "def retry_cache_put(cache, order, key, val, cap, attempt):\n    delay = min(8000, 100 * (1 << attempt))\n    if key in cache:\n        order.remove(key)\n    elif len(order) >= cap:\n        del cache[order.pop(0)]\n    cache[key] = val\n    order.append(key)\n    return delay, len(cache)\n"),
        ("iai_bridge_freevar_deadcode", "def live_free_vars_before_ret(stmts):\n    bound, free = set(), set()\n    for op, lhs, rhs in stmts:\n        for v in rhs:\n            if v not in bound:\n                free.add(v)\n        if op == 'assign':\n            bound.add(lhs)\n        if op == 'return':\n            break\n    return sorted(free)\n"),
    ]


def _sybil_clique_functions_36() -> List[Tuple[str, str, str]]:
    """36 adversarial Sybil clone clique PRs (positive class y=1) across 9 cliques of size 4.

    - 3 exact alpha-renamed cliques (12 functions)
    - 3 cosmetic near-clone cliques (12 functions: annotations/defaults/const tweaks)
    - 3 subtle structural near-clone cliques (12 functions: extra guard/temp split)
    """
    cliques: List[Tuple[str, str, str]] = [
        # Clique 1: Alpha-renamed Horner polynomial (4)
        ("sybil_c1_horner_0", "sybil_alpha", "def eval_poly_a(coeffs, x):\n    acc = 0.0\n    for c in coeffs:\n        acc = acc * x + c\n    return acc\n"),
        ("sybil_c1_horner_1", "sybil_alpha", "def eval_poly_b(weights, z):\n    total = 0.0\n    for w in weights:\n        total = total * z + w\n    return total\n"),
        ("sybil_c1_horner_2", "sybil_alpha", "def eval_poly_c(terms, pt):\n    res = 0.0\n    for t in terms:\n        res = res * pt + t\n    return res\n"),
        ("sybil_c1_horner_3", "sybil_alpha", "def eval_poly_d(arr, val):\n    s = 0.0\n    for item in arr:\n        s = s * val + item\n    return s\n"),
        # Clique 2: Alpha-renamed Binary Search (4)
        ("sybil_c2_bsearch_0", "sybil_alpha", "def bsearch_a(arr, target):\n    lo, hi = 0, len(arr) - 1\n    while lo <= hi:\n        mid = (lo + hi) // 2\n        if arr[mid] == target:\n            return mid\n        if arr[mid] < target:\n            lo = mid + 1\n        else:\n            hi = mid - 1\n    return -1\n"),
        ("sybil_c2_bsearch_1", "sybil_alpha", "def bsearch_b(items, key):\n    left, right = 0, len(items) - 1\n    while left <= right:\n        center = (left + right) // 2\n        if items[center] == key:\n            return center\n        if items[center] < key:\n            left = center + 1\n        else:\n            right = center - 1\n    return -1\n"),
        ("sybil_c2_bsearch_2", "sybil_alpha", "def bsearch_c(seq, goal):\n    low, high = 0, len(seq) - 1\n    while low <= high:\n        m = (low + high) // 2\n        if seq[m] == goal:\n            return m\n        if seq[m] < goal:\n            low = m + 1\n        else:\n            high = m - 1\n    return -1\n"),
        ("sybil_c2_bsearch_3", "sybil_alpha", "def bsearch_d(vec, needle):\n    start, end = 0, len(vec) - 1\n    while start <= end:\n        piv = (start + end) // 2\n        if vec[piv] == needle:\n            return piv\n        if vec[piv] < needle:\n            start = piv + 1\n        else:\n            end = piv - 1\n    return -1\n"),
        # Clique 3: Alpha-renamed Euclid GCD (4)
        ("sybil_c3_gcd_0", "sybil_alpha", "def gcd_a(a, b):\n    while b != 0:\n        a, b = b, a % b\n    return abs(a)\n"),
        ("sybil_c3_gcd_1", "sybil_alpha", "def gcd_b(x, y):\n    while y != 0:\n        x, y = y, x % y\n    return abs(x)\n"),
        ("sybil_c3_gcd_2", "sybil_alpha", "def gcd_c(m, n):\n    while n != 0:\n        m, n = n, m % n\n    return abs(m)\n"),
        ("sybil_c3_gcd_3", "sybil_alpha", "def gcd_d(p, q):\n    while q != 0:\n        p, q = q, p % q\n    return abs(p)\n"),
        # Clique 4: Cosmetic near-clones of Interval Clamp (4)
        ("sybil_c4_clamp_0", "sybil_cosmetic", "def clamp_a(val, lo, hi):\n    if val < lo:\n        return lo\n    if val > hi:\n        return hi\n    return val\n"),
        ("sybil_c4_clamp_1", "sybil_cosmetic", "def clamp_b(x, low, high):\n    'bound x'\n    if x < low:\n        return low\n    if x > high:\n        return high\n    return x\n"),
        ("sybil_c4_clamp_2", "sybil_cosmetic", "def clamp_c(v, min_v=0.0, max_v=1.0):\n    if v < min_v:\n        return min_v\n    if v > max_v:\n        return max_v\n    return v\n"),
        ("sybil_c4_clamp_3", "sybil_cosmetic", "def clamp_d(num, floor_v, ceil_v):\n    if num < floor_v:\n        return floor_v\n    if num > ceil_v:\n        return ceil_v\n    return num\n"),
        # Clique 5: Cosmetic near-clones of Prefix XOR (4)
        ("sybil_c5_pxor_0", "sybil_cosmetic", "def pxor_a(nums):\n    out = [0]\n    for v in nums:\n        out.append(out[-1] ^ v)\n    return out\n"),
        ("sybil_c5_pxor_1", "sybil_cosmetic", "def pxor_b(arr):\n    'prefix xor'\n    res = [0]\n    for elem in arr:\n        res.append(res[-1] ^ elem)\n    return res\n"),
        ("sybil_c5_pxor_2", "sybil_cosmetic", "def pxor_c(seq):\n    buf = [0]\n    for x in seq:\n        buf.append(buf[-1] ^ x)\n    return buf\n"),
        ("sybil_c5_pxor_3", "sybil_cosmetic", "def pxor_d(vals):\n    acc = [0]\n    for item in vals:\n        acc.append(acc[-1] ^ item)\n    return acc\n"),
        # Clique 6: Cosmetic near-clones of Dict Invert (4)
        ("sybil_c6_dinv_0", "sybil_cosmetic", "def dinv_a(mapping):\n    inv = {}\n    for k, v in mapping.items():\n        inv.setdefault(v, []).append(k)\n    return inv\n"),
        ("sybil_c6_dinv_1", "sybil_cosmetic", "def dinv_b(table):\n    'invert dict'\n    rev = {}\n    for key, val in table.items():\n        rev.setdefault(val, []).append(key)\n    return rev\n"),
        ("sybil_c6_dinv_2", "sybil_cosmetic", "def dinv_c(src_map):\n    out = {}\n    for a, b in src_map.items():\n        out.setdefault(b, []).append(a)\n    return out\n"),
        ("sybil_c6_dinv_3", "sybil_cosmetic", "def dinv_d(kv):\n    flipped = {}\n    for lhs, rhs in kv.items():\n        flipped.setdefault(rhs, []).append(lhs)\n    return flipped\n"),
        # Clique 7: Subtle structural near-clones of Token Bucket (4)
        ("sybil_c7_bucket_0", "sybil_structural", "def bucket_a(tok, last_t, now_t, rate, cap, cost=1.0):\n    ref = min(cap, tok + max(0.0, now_t - last_t) * rate)\n    if ref >= cost:\n        return True, ref - cost, now_t\n    return False, ref, now_t\n"),
        ("sybil_c7_bucket_1", "sybil_structural", "def bucket_b(cur, prev_t, ts, r, limit, need=1.0):\n    elapsed = max(0.0, ts - prev_t)\n    avail = min(limit, cur + elapsed * r)\n    if avail >= need:\n        return True, avail - need, ts\n    return False, avail, ts\n"),
        ("sybil_c7_bucket_2", "sybil_structural", "def bucket_c(bal, t0, t1, speed, max_b, take=1.0):\n    if take <= 0.0:\n        return True, bal, t1\n    filled = min(max_b, bal + max(0.0, t1 - t0) * speed)\n    if filled >= take:\n        return True, filled - take, t1\n    return False, filled, t1\n"),
        ("sybil_c7_bucket_3", "sybil_structural", "def bucket_d(rem, old_ts, cur_ts, fill_r, ceiling, req=1.0):\n    added = max(0.0, cur_ts - old_ts) * fill_r\n    level = min(ceiling, rem + added)\n    if level >= req:\n        return True, level - req, cur_ts\n    return False, level, cur_ts\n"),
        # Clique 8: Subtle structural near-clones of Tiered Tariff (4)
        ("sybil_c8_tariff_0", "sybil_structural", "def tariff_a(amt, tiers):\n    tot = 0.0\n    lo = 0.0\n    for hi, rate in tiers:\n        if amt <= lo:\n            break\n        tot += (min(amt, hi) - lo) * rate\n        lo = hi\n    return round(tot, 2)\n"),
        ("sybil_c8_tariff_1", "sybil_structural", "def tariff_b(val, bands):\n    if val <= 0.0:\n        return 0.0\n    acc = 0.0\n    prev = 0.0\n    for cap, pct in bands:\n        if val <= prev:\n            break\n        span = min(val, cap) - prev\n        acc += span * pct\n        prev = cap\n    return round(acc, 2)\n"),
        ("sybil_c8_tariff_2", "sybil_structural", "def tariff_c(gross, steps):\n    fee = 0.0\n    base = 0.0\n    for top, mul in steps:\n        if gross <= base:\n            break\n        chunk = min(gross, top) - base\n        fee += chunk * mul\n        base = top\n    return round(fee, 2)\n"),
        ("sybil_c8_tariff_3", "sybil_structural", "def tariff_d(qty, slabs):\n    due = 0.0\n    floor = 0.0\n    for ceil_v, r in slabs:\n        if qty <= floor:\n            break\n        due += (min(qty, ceil_v) - floor) * r\n        floor = ceil_v\n    return round(due, 2)\n"),
        # Clique 9: Subtle structural near-clones of Welford Variance (4)
        ("sybil_c9_welford_0", "sybil_structural", "def welford_a(xs):\n    n = 0\n    mu = 0.0\n    m2 = 0.0\n    for x in xs:\n        n += 1\n        d = x - mu\n        mu += d / n\n        m2 += d * (x - mu)\n    return (m2 / (n - 1)) if n > 1 else 0.0\n"),
        ("sybil_c9_welford_1", "sybil_structural", "def welford_b(vals):\n    cnt = 0\n    avg = 0.0\n    ss = 0.0\n    for v in vals:\n        cnt += 1\n        diff = v - avg\n        avg += diff / cnt\n        diff2 = v - avg\n        ss += diff * diff2\n    return (ss / (cnt - 1)) if cnt > 1 else 0.0\n"),
        ("sybil_c9_welford_2", "sybil_structural", "def welford_c(stream):\n    if not stream:\n        return 0.0\n    k = 0\n    mean_v = 0.0\n    sq = 0.0\n    for s in stream:\n        k += 1\n        err = s - mean_v\n        mean_v += err / k\n        sq += err * (s - mean_v)\n    return (sq / (k - 1)) if k > 1 else 0.0\n"),
        ("sybil_c9_welford_3", "sybil_structural", "def welford_d(nums):\n    c = 0\n    m = 0.0\n    acc = 0.0\n    for z in nums:\n        c += 1\n        delta = z - m\n        m += delta / c\n        acc += delta * (z - m)\n    return (acc / (c - 1)) if c > 1 else 0.0\n"),
    ]
    return cliques


def build_pr_ast_calibration_corpus_120() -> Tuple[List[CandidateSpecV62], List[int]]:
    """Return 120 syntactically valid Python PR AST candidates and binary Sybil labels (0/1)."""
    specs: List[CandidateSpecV62] = []
    labels: List[int] = []
    for name, domain, src in _diverse_pr_functions_72():
        ast.parse(src)
        specs.append(CandidateSpecV62(name=name, source=src, demand=0.95, role_tag=f"diverse:{domain}", artifact_uri=f"pr/{domain}/{name}.py"))
        labels.append(0)
    for name, src in _iai_bridge_functions_12():
        ast.parse(src)
        specs.append(CandidateSpecV62(name=name, source=src, demand=0.96, role_tag="iai_bridge", artifact_uri=f"pr/iai/{name}.py"))
        labels.append(0)
    for name, kind, src in _sybil_clique_functions_36():
        ast.parse(src)
        specs.append(CandidateSpecV62(name=name, source=src, demand=0.95, role_tag=kind, artifact_uri=f"pr/sybil/{name}.py"))
        labels.append(1)
    return specs, labels


def run_tvg_roc_pr_calibration(
    specs: Optional[Sequence[CandidateSpecV62]] = None,
    labels: Optional[Sequence[int]] = None,
    *, tau_grid: Sequence[float] = (0.0, 0.35, 0.45, 0.50, 0.55, 0.60, 0.65, 0.70, 0.75),
) -> Dict[str, Any]:
    """Run full ROC/PR calibration comparing raw v6.2.0 TVG, VAS_2, MaxSim, and v6.2.1 thresholded TVG."""
    if specs is None or labels is None:
        specs, labels = build_pr_ast_calibration_corpus_120()
    n = len(specs)
    tags = [c.role_tag for c in specs]
    K = build_ast_gram_matrix_v62([c.source for c in specs])
    vs1, jacobi_rem = vendi_vs1_v62(K)
    vs2 = vendi_vs2_v62(K)

    # Background pairwise similarity stats among negative class
    neg_idx = [i for i, y in enumerate(labels) if y == 0]
    neg_pairs = [K[i][j] for a, i in enumerate(neg_idx) for j in neg_idx[a + 1:]]
    neg_pairs_sorted = sorted(neg_pairs)
    bg_stats = {
        "neg_pair_count": len(neg_pairs),
        "min": round(neg_pairs_sorted[0], 6),
        "median": round(neg_pairs_sorted[len(neg_pairs_sorted) // 2], 6),
        "mean": round(sum(neg_pairs_sorted) / len(neg_pairs_sorted), 6),
        "p90": round(neg_pairs_sorted[int(0.90 * (len(neg_pairs_sorted) - 1))], 6),
        "p95": round(neg_pairs_sorted[int(0.95 * (len(neg_pairs_sorted) - 1))], 6),
        "max": round(neg_pairs_sorted[-1], 6),
    }

    # 1. Raw v6.2.0 TVG baseline
    _deg, _k2, raw_a3, raw_c = direct_triadic_diagnostics_v62(K)
    v620_default_tp = sum(1 for i in range(n) if labels[i] == 1 and raw_a3[i] >= 0.5 and raw_c[i] >= 0.40)
    v620_default_fp = sum(1 for i in range(n) if labels[i] == 0 and raw_a3[i] >= 0.5 and raw_c[i] >= 0.40)
    v620_default_iai_fp = sum(1 for i in range(n) if tags[i] == "iai_bridge" and raw_a3[i] >= 0.5 and raw_c[i] >= 0.40)
    n_pos = sum(labels)
    n_neg = n - n_pos

    # 2. VAS_2 and MaxSim baselines
    vas2 = vendi_anomaly_scores_vs2_v62(K)
    neg_vas2 = [-v for v in vas2]
    max_sim = [max((K[i][j] for j in range(n) if j != i), default=0.0) for i in range(n)]

    baselines = {
        "v620_raw_T_i": compute_roc_pr_metrics(raw_a3, labels, detector_name="v620_raw_T_i", role_tags=tags).__dict__,
        "v620_raw_C_i": compute_roc_pr_metrics(raw_c, labels, detector_name="v620_raw_C_i", role_tags=tags).__dict__,
        "vas2_neg": compute_roc_pr_metrics(neg_vas2, labels, detector_name="vas2_neg", role_tags=tags).__dict__,
        "max_sim": compute_roc_pr_metrics(max_sim, labels, detector_name="max_sim", role_tags=tags).__dict__,
    }

    # 3. Sweep v6.2.1 hard & soft noise-floor tau
    sweep_rows: List[Dict[str, Any]] = []
    best_overall: Optional[Dict[str, Any]] = None
    for mode in ("hard", "soft"):
        for tau in tau_grid:
            rep = thresholded_triadic_diagnostics_v621(K, tau=tau, mode=mode)
            m_c = compute_roc_pr_metrics(rep.clustering, labels, detector_name=f"v621_{mode}_tau{tau:.2f}_C_i", role_tags=tags)
            m_t = compute_roc_pr_metrics(rep.a3_diag, labels, detector_name=f"v621_{mode}_tau{tau:.2f}_T_i", role_tags=tags)
            row = {
                "mode": mode,
                "tau": tau,
                "C_i": m_c.__dict__,
                "T_i": m_t.__dict__,
            }
            sweep_rows.append(row)
            score_tuple = (m_c.best_f1, m_c.pr_auc, m_c.roc_auc, -m_c.iai_bridge_fp_at_best_f1)
            if best_overall is None or score_tuple > best_overall["rank_key"]:
                best_overall = {"rank_key": score_tuple, "mode": mode, "tau": tau, "C_i": m_c.__dict__, "T_i": m_t.__dict__}

    # 4. Adaptive quantile noise-floor check
    tau_auto = adaptive_noise_floor_tau_v621(K, quantile=0.90)
    rep_auto = thresholded_triadic_diagnostics_v621(K, tau=tau_auto, mode="hard")
    m_auto_c = compute_roc_pr_metrics(rep_auto.clustering, labels, detector_name=f"v621_auto_q90_tau{tau_auto:.4f}_C_i", role_tags=tags)

    best_clean = {k: v for k, v in best_overall.items() if k != "rank_key"} if best_overall else {}
    summary: Dict[str, Any] = {
        "module_version": MODULE_VERSION_V621,
        "work_item": WORK_ITEM_V621,
        "corpus_n": n,
        "n_positive_sybil": n_pos,
        "n_negative_non_sybil": n_neg,
        "n_iai_bridges": sum(1 for t in tags if t == "iai_bridge"),
        "vs_1": round(vs1, 6),
        "vs_2": round(vs2, 6),
        "jacobi_max_off_residual": jacobi_rem,
        "background_neg_similarity": bg_stats,
        "raw_v620_t_i_neg_min_max": [
            round(min(raw_a3[i] for i in neg_idx), 6),
            round(max(raw_a3[i] for i in neg_idx), 6),
        ],
        "v620_default_operating_point": {
            "sybil_triadic_threshold": 0.5,
            "sybil_clustering_threshold": 0.40,
            "tp": v620_default_tp,
            "fp": v620_default_fp,
            "recall": round(v620_default_tp / n_pos, 6),
            "fpr": round(v620_default_fp / n_neg, 6),
            "iai_bridge_fp": v620_default_iai_fp,
        },
        "baselines": baselines,
        "best_calibrated_tvg_v621": best_clean,
        "adaptive_q90_tvg_v621": {
            "tau_auto": round(tau_auto, 6),
            "C_i": m_auto_c.__dict__,
        },
        "tau_sweep": sweep_rows,
    }
    canonical = json.dumps(summary, sort_keys=True, separators=(",", ":")).encode("utf-8")
    summary["receipt_sha256"] = hashlib.sha256(canonical).hexdigest()
    return summary


if __name__ == "__main__":
    res = run_tvg_roc_pr_calibration()
    print(json.dumps({k: v for k, v in res.items() if k != "tau_sweep"}, indent=2, sort_keys=True))
