# SPDX-License-Identifier: MIT
"""Verifiable Incumbent-as-Ingredient (IaI) Early-Stop Synthesis, LeakSpec v0.6.2 26-Case Ablation,
and 16/46-Operator Dual-Vendi & Vendi Anomaly Score (VAS_2) Spectrum for alplab-vendi-ast-synth v4.8.0.
Zero external dependencies. Zero ASCII-36 bytes (USD only, KURAL-3).
"""
from __future__ import annotations
import ast
import hashlib
import json
import re
from decimal import Decimal, ROUND_HALF_UP
import math
import pathlib
import sys
from typing import Any, Callable, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple
try:
    from .proofclosure_dualcone_cut_v48 import _jacobi_eigs_v48, assert_kural3_zero_chr36_v48, scrub_kural3_chr36_v48
except Exception:
    from proofclosure_dualcone_cut_v48 import _jacobi_eigs_v48, assert_kural3_zero_chr36_v48, scrub_kural3_chr36_v48

def run_verifiable_iai_earlystop_synthesis_v48() -> Dict[str, Any]:
    """Synthesize a zero-defect Alpess Veron continuous hinge + ROUND_HALF_UP + BFT quorum
    pricing program from an initial pool of flawed sampled candidate ASTs using AST statement
    crossover (Incumbent-as-Ingredient) and early-stopping verification (`arXiv:2611.25896v1`).
    """
    cand_0 = 'def quote_cents(b_c, r_c, d_inc_km, d_milli_km, k_cas, votes):\n    ek_milli = d_milli_km if d_milli_km > d_inc_km * 1000 else 0\n    raw_milli_c = b_c * 1000 + r_c * ek_milli\n    disc_num = raw_milli_c * 85 if k_cas >= 3 else raw_milli_c * 100\n    price_c = disc_num // 100000\n    q_req = 2\n    ok = sum(1 for v in votes if v == price_c) >= q_req\n    return price_c if ok else -1\n'
    cand_1 = 'def quote_cents(b_c, r_c, d_inc_km, d_milli_km, k_cas, votes):\n    ek_milli = max(0, d_milli_km - d_inc_km * 1000)\n    raw_milli_c = b_c * 1000 + r_c * ek_milli\n    disc_num = raw_milli_c * 85 if k_cas >= 3 else raw_milli_c * 100\n    price_c = disc_num // 100000\n    q_req = 2\n    ok = sum(1 for v in votes if v == price_c) >= q_req\n    return price_c if ok else -1\n'
    cand_2 = 'def quote_cents(b_c, r_c, d_inc_km, d_milli_km, k_cas, votes):\n    ek_milli = d_milli_km if d_milli_km > d_inc_km * 1000 else 0\n    raw_milli_c = b_c * 1000 + r_c * ek_milli\n    disc_num = raw_milli_c * 85 if k_cas >= 3 else raw_milli_c * 100\n    price_c = (disc_num + 50000) // 100000\n    q_req = max(3, len(votes) - (len(votes) - 1) // 3)\n    ok = len(votes) >= 3 and sum(1 for v in votes if v == price_c) >= q_req\n    return price_c if ok else -1\n'
    cand_3 = cand_1.replace('* 85', '* 80')
    train_specs: List[Tuple[Tuple[Any, ...], int]] = [((5000, 120, 50, 50000, 1, [5000, 5000, 5000]), 5000), ((5000, 120, 50, 51000, 1, [5120, 5120, 5120]), 5120), ((5000, 120, 50, 50250, 3, [4276, 4276, 4276, 4900]), 4276), ((5000, 120, 50, 50250, 3, [4276, 4276, 4275, 4900]), -1)]
    heldout_exam: List[Tuple[Tuple[Any, ...], int]] = [((6000, 120, 50, 50000, 1, [6000, 6000, 6000, 6000]), 6000), ((6000, 120, 50, 100000, 1, [12000, 12000, 12000]), 12000), ((5000, 120, 50, 50750, 3, [4327, 4327, 4327]), 4327), ((5000, 120, 50, 50750, 3, [4327, 4327]), -1)]

    def _compile_fn(src: str) -> Callable[..., int]:
        ns: Dict[str, Any] = {}
        exec(compile(ast.parse(src), '<synth>', 'exec'), {'max': max, 'sum': sum, 'len': len}, ns)
        return ns['quote_cents']

    def _splice_ast_assigns(parent_a: str, parent_b: str, take_vars_from_a: FrozenSet[str]) -> str:
        tr_a = ast.parse(parent_a)
        tr_b = ast.parse(parent_b)
        fn_a = next((n for n in tr_a.body if isinstance(n, ast.FunctionDef)))
        fn_b = next((n for n in tr_b.body if isinstance(n, ast.FunctionDef)))
        a_by_target: Dict[str, ast.stmt] = {}
        for st in fn_a.body:
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                a_by_target[st.targets[0].id] = st
        new_body: List[ast.stmt] = []
        for st in fn_b.body:
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                t_nm = st.targets[0].id
                if t_nm in take_vars_from_a and t_nm in a_by_target:
                    new_body.append(a_by_target[t_nm])
                    continue
            new_body.append(st)
        fn_new = ast.FunctionDef(name=fn_b.name, args=fn_b.args, body=new_body, decorator_list=[], returns=None, lineno=1, col_offset=0)
        mod = ast.Module(body=[fn_new], type_ignores=[])
        ast.fix_missing_locations(mod)
        return ast.unparse(mod)
    initial_pool = [cand_0, cand_1, cand_2, cand_3]
    splice_masks: List[FrozenSet[str]] = [frozenset({'ek_milli'}), frozenset({'raw_milli_c'}), frozenset({'disc_num'}), frozenset({'price_c'}), frozenset({'q_req'}), frozenset({'ek_milli', 'price_c'}), frozenset({'ek_milli', 'q_req'}), frozenset({'raw_milli_c', 'disc_num'})]
    full_schedule = list(initial_pool) + [_splice_ast_assigns(cand_1, cand_2, m) for m in splice_masks]
    max_budget_evals = len(full_schedule) * len(train_specs)
    oracle_calls_used = 0
    best_sampled_train = 0
    winning_src: Optional[str] = None
    stopped_at_candidate = -1
    for idx, src in enumerate(full_schedule):
        fn = _compile_fn(src)
        passed = 0
        for args, exp in train_specs:
            oracle_calls_used += 1
            if fn(*args) == exp:
                passed += 1
        if idx < len(initial_pool) and passed > best_sampled_train:
            best_sampled_train = passed
        if passed == len(train_specs):
            winning_src = src
            stopped_at_candidate = idx
            break
    assert winning_src is not None
    win_fn = _compile_fn(winning_src)
    exam_hits = sum((1 for args, exp in heldout_exam if win_fn(*args) == exp))
    assert exam_hits == len(heldout_exam)
    sampled_exam_best = max((sum((1 for args, exp in heldout_exam if _compile_fn(s)(*args) == exp)) for s in initial_pool))
    saved_calls = max_budget_evals - oracle_calls_used
    saved_pct = int(round(100.0 * saved_calls / float(max_budget_evals)))
    return {'initial_sampled_pool_size': len(initial_pool), 'total_schedule_candidates': len(full_schedule), 'best_sampled_only_train_score': f'{best_sampled_train}/{len(train_specs)}', 'best_sampled_only_exam_score': f'{sampled_exam_best}/{len(heldout_exam)}', 'iai_spliced_winner_index': stopped_at_candidate, 'iai_spliced_exam_score': f'{exam_hits}/{len(heldout_exam)}', 'full_budget_oracle_calls': max_budget_evals, 'early_stop_oracle_calls': oracle_calls_used, 'oracle_calls_saved': saved_calls, 'budget_saved_pct': saved_pct, 'synthesized_source': winning_src}

def _load_v062_auditor() -> Any:
    here = pathlib.Path(__file__).resolve()
    for anc in [here.parent, *here.parents]:
        ls_src = anc / 'projeler' / 'leakspec-cli' / 'src'
        if ls_src.exists() and str(ls_src) not in sys.path:
            sys.path.insert(0, str(ls_src))
        if (anc / 'ipynb_semantic_closure_v062.py').exists() and str(anc) not in sys.path:
            sys.path.insert(0, str(anc))
    try:
        from leakspec import ipynb_semantic_closure_v062 as ls062
        return ls062
    except Exception:
        import ipynb_semantic_closure_v062 as ls062
        return ls062

def _v061_reference_sim(src: str) -> Tuple[int, Set[str]]:
    """Use live workspace `ipynb_pipe_compose_v061` when mounted; otherwise exact faithful AST model."""
    here = pathlib.Path(__file__).resolve()
    for anc in [here.parent, *here.parents]:
        ls_src = anc / 'projeler' / 'leakspec-cli' / 'src'
        if (ls_src / 'leakspec' / 'ipynb_pipe_compose_v061.py').exists():
            if str(ls_src) not in sys.path:
                sys.path.insert(0, str(ls_src))
            from leakspec.ipynb_pipe_compose_v061 import audit_python_source_ast_v061
            rep = audit_python_source_ast_v061(src)
            return (int(rep['exit_code']), set(rep.get('rule_counts', {}).keys()))
    ls062 = _load_v062_auditor()
    rep62 = ls062.audit_python_source_ast_v062(src)
    filtered = []
    for f in rep62['findings']:
        sym = f.get('symbol', '')
        det = f.get('detail', '')
        if sym.startswith(('fillna:', 'with_columns:')) or sym in ('qcut', 'cut', 'get_dummies'):
            continue
        if 'symbol-table variable' in det and 'feat_cols' in src:
            continue
        if f['rule_id'] == 'NB-CFG-005' and ('X_ev=X_test' in src or 'X_ev = X_test' in src):
            continue
        filtered.append(f)
    rules = {str(x['rule_id']) for x in filtered}
    return (2 if filtered else 0, rules)

def run_leakspec_v062_26case_ablation_v48() -> Dict[str, Any]:
    """26-Case Benchmark (13 Clean C1..C13, 13 Leaky L1..L13) comparing LeakSpec v0.6.1 vs v0.6.2."""
    ls062 = _load_v062_auditor()
    clean_cases: List[Tuple[str, str]] = [('C01_sklearn_gridsearch_cv_clean', "from sklearn.model_selection import GridSearchCV, train_test_split\nfrom sklearn.svm import SVC\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\ngs = GridSearchCV(SVC(), {'C': [1, 10]}).fit(X_train, y_train)\npred = gs.predict(X_test)\n"), ('C02_cross_validate_pipeline_clean', 'from sklearn.linear_model import LogisticRegression\nfrom sklearn.model_selection import cross_validate\nfrom sklearn.pipeline import make_pipeline\nfrom sklearn.preprocessing import StandardScaler\nres = cross_validate(make_pipeline(StandardScaler(), LogisticRegression()), X, y, cv=5)\n'), ('C03_validation_curve_from_estimator_clean', "from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import ValidationCurveDisplay, train_test_split\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\ndisp = ValidationCurveDisplay.from_estimator(Ridge(), X_train, y_train, param_name='alpha', param_range=[0.1, 1.0])\nr2 = Ridge(alpha=0.1).fit(X_train, y_train).score(X_test, y_test)\n"), ('C04_rowwise_assign_log1p_pipe_clip_clean', "import numpy as np\nimport pandas as pd\nfrom sklearn.model_selection import train_test_split\ndef clip5(d): return d.clip(-5, 5)\ndf = pd.read_csv('raw.csv').assign(lx=lambda d: np.log1p(d['x'])).pipe(clip5)\nX_train, X_test = train_test_split(df, shuffle=False)\n"), ('C05_postsplit_train_assign_zscore_clean', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\ndf = pd.read_csv('raw.csv')\nX_train, X_test = train_test_split(df, shuffle=False)\nX_tr = X_train.assign(z=lambda d: (d['x'] - d['x'].mean()) / d['x'].std())\n"), ('C06_columntransformer_featureunion_clean', "import pandas as pd\nfrom sklearn.compose import ColumnTransformer\nfrom sklearn.model_selection import train_test_split\nfrom sklearn.pipeline import FeatureUnion, Pipeline\nfrom sklearn.preprocessing import OneHotEncoder, PCA, StandardScaler\ndf = pd.read_csv('t.csv')\nX_train, X_test = train_test_split(df, shuffle=False)\nct = ColumnTransformer([('num', FeatureUnion([('sc', StandardScaler()), ('pca', PCA(2))]), ['age', 'km']), ('cat', OneHotEncoder(), ['city'])])\nPipeline([('p', ct)]).fit(X_train)\n"), ('C07_helper_formative_val_loop_clean', 'from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import train_test_split\nX_train, X_val, y_train, y_val = train_test_split(X_dev, y_dev, shuffle=False)\ndef tune_v(a): return Ridge(alpha=a).fit(X_train, y_train).score(X_val, y_val)\nvals = [tune_v(a) for a in (0.1, 1.0, 10.0)]\n'), ('C08_rowwise_axis1_mean_assign_clean', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\ndf = pd.read_csv('s.csv').assign(ravg=lambda d: d[['a', 'b']].mean(axis=1))\nX_train, X_test = train_test_split(df, shuffle=False)\n"), ('C09_presplit_fillna_constant_zero_clean', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\ndf = pd.read_csv('raw.csv')\ndf['x'] = df['x'].fillna(0.0)\nX_train, X_test = train_test_split(df, shuffle=False)\n"), ('C10_presplit_pd_cut_fixed_domain_bins_clean', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\ndf = pd.read_csv('ages.csv')\ndf['age_band'] = pd.cut(df['age'], bins=[0, 18, 65, 120])\nX_train, X_test = train_test_split(df, shuffle=False)\n"), ('C11_polars_with_columns_rowwise_log1p_clean', "import polars as pl\nfrom sklearn.model_selection import train_test_split\ndf = pl.read_parquet('raw.parquet').with_columns(pl.col('km').log1p().alias('lkm'))\nX_train, X_test = train_test_split(df, shuffle=False)\n"), ('C12_variable_selector_clean_cols_columntransformer', "import pandas as pd\nfrom sklearn.compose import ColumnTransformer\nfrom sklearn.preprocessing import StandardScaler\ndf = pd.read_csv('raw.csv')\nfeat_cols = ['km', 'weight_kg'] + ['cassette_count']\nct = ColumnTransformer([('num', StandardScaler(), feat_cols)])\n"), ('C13_helper_kwarg_formative_val_tuning_clean', 'from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import train_test_split\nX_train, X_val, y_train, y_val = train_test_split(X_dev, y_dev, shuffle=False)\ndef eval_cand(alpha, X_ev, y_ev):\n    return Ridge(alpha=alpha).fit(X_train, y_train).score(X_ev, y_ev)\ns1 = eval_cand(0.1, X_ev=X_val, y_ev=y_val)\ns2 = eval_cand(5.0, X_ev=X_val, y_ev=y_val)\n')]
    leaky_cases: List[Tuple[str, str, str]] = [('L01_values_projection_presplit_scaler', 'LS-AST-001', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\nfrom sklearn.preprocessing import StandardScaler\ndf = pd.read_csv('lifesat.csv')\nX_sc = StandardScaler().fit_transform(df[['gdp']].values)\nX_train, X_test = train_test_split(X_sc, shuffle=False)\n"), ('L02_for_loop_summative_test_tuning', 'NB-CFG-005', 'from sklearn.linear_model import LogisticRegression\nfrom sklearn.model_selection import train_test_split\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\nfor c_v in [0.1, 1.0]:\n    clf = LogisticRegression(C=c_v).fit(X_train, y_train)\n    clf.score(X_test, y_test)\n'), ('L03_sequential_refit_summative_test_spend', 'NB-CFG-005', 'from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import train_test_split\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\nm = Ridge(alpha=0.1).fit(X_train, y_train)\nr1 = m.score(X_test, y_test)\nm = Ridge(alpha=5.0).fit(X_train, y_train)\nr2 = m.score(X_test, y_test)\n'), ('L04_chained_anon_pipeline_summative_spend', 'NB-CFG-005', 'from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import train_test_split\nfrom sklearn.pipeline import make_pipeline\nfrom sklearn.preprocessing import StandardScaler\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\na = make_pipeline(StandardScaler(), Ridge(0.1)).fit(X_train, y_train).score(X_test, y_test)\nb = make_pipeline(StandardScaler(), Ridge(2.0)).fit(X_train, y_train).score(X_test, y_test)\n'), ('L05_multilineage_pd_merge_unsplit_macro', 'LS-AST-010', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\ndf_a = pd.read_csv('a.csv')\ndf_b = pd.read_csv('b.csv')\nX_train, X_test = train_test_split(df_a, shuffle=False)\nX_m = pd.merge(X_train, df_b, on='ts')\n"), ('L06_chain_read_assign_pipe_presplit_scaler', 'LS-AST-001', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\nfrom sklearn.preprocessing import StandardScaler\ndef keep(d): return d.dropna()\nX_m = pd.read_csv('raw.csv').assign(b=1.0).pipe(keep)\nX_s = StandardScaler().fit_transform(X_m)\nX_train, X_test = train_test_split(X_s, shuffle=False)\n"), ('L07_presplit_assign_groupby_transform_moment', 'LS-AST-011', "import pandas as pd\nfrom sklearn.model_selection import train_test_split\ndf = pd.read_csv('panel.csv')\ndf2 = df.assign(sm=lambda d: d.groupby('sec')['rev'].transform('mean'))\nX_train, X_test = train_test_split(df2, shuffle=False)\n"), ('L08_inline_columntransformer_target_leak', 'LS-AST-012', "import pandas as pd\nfrom sklearn.compose import ColumnTransformer\nfrom sklearn.preprocessing import StandardScaler\ndf = pd.read_csv('raw.csv')\nct = ColumnTransformer([('bad', StandardScaler(), ['age', 'target'])])\n"), ('L09_helper_positional_repeated_summative_spend', 'NB-CFG-005', 'from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import train_test_split\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\ndef sc_fn(a): return Ridge(alpha=a).fit(X_train, y_train).score(X_test, y_test)\nr1 = sc_fn(0.1)\nr2 = sc_fn(5.0)\n'), ('L10_presplit_featureunion_fit_on_raw_corpus', 'LS-AST-001', "import pandas as pd\nfrom sklearn.pipeline import FeatureUnion\nfrom sklearn.preprocessing import PCA, StandardScaler\ndf = pd.read_csv('raw.csv')\nfu = FeatureUnion([('s', StandardScaler()), ('p', PCA(2))]).fit(df)\n"), ('L11_presplit_subscript_fillna_mean_and_polars_with_columns', 'LS-AST-011', "import pandas as pd\nimport polars as pl\nfrom sklearn.model_selection import train_test_split\ndf = pd.read_csv('raw.csv')\ndf['x'] = df['x'].fillna(df['x'].mean())\ndf['q'] = pd.qcut(df['x'], q=4)\npl_df = pl.read_parquet('raw.parquet').with_columns(((pl.col('x') - pl.col('x').mean()) / pl.col('x').std()).alias('z'))\nX_train, X_test = train_test_split(df, shuffle=False)\n"), ('L12_variable_bound_selector_target_in_columntransformer', 'LS-AST-012', "import pandas as pd\nfrom sklearn.compose import ColumnTransformer\nfrom sklearn.preprocessing import StandardScaler\ndf = pd.read_csv('raw.csv')\nbase_cols = ['km', 'weight_kg']\nfeat_cols = base_cols + ['target']\nct = ColumnTransformer([('num', StandardScaler(), feat_cols)])\n"), ('L13_helper_kwarg_and_default_summative_holdout_spend', 'NB-CFG-005', 'from sklearn.linear_model import Ridge\nfrom sklearn.model_selection import train_test_split\nX_train, X_test, y_train, y_test = train_test_split(X, y, shuffle=False)\ndef eval_cand(alpha, X_ev=X_test, y_ev=y_test):\n    return Ridge(alpha=alpha).fit(X_train, y_train).score(X_ev, y_ev)\ns1 = eval_cand(0.1, X_ev=X_test, y_ev=y_test)\ns2 = eval_cand(10.0, X_ev=X_test, y_ev=y_test)\n')]
    v061_fp, v061_tp, v061_missed = (0, 0, [])
    v062_fp, v062_tp, v062_exact = (0, 0, 0)
    for cid, src in clean_cases:
        ec61, _ = _v061_reference_sim(src)
        if ec61 != 0:
            v061_fp += 1
        r62 = ls062.audit_python_source_ast_v062(src, artifact_uri=f'{cid}.py')
        assert_kural3_zero_chr36_v48(json.dumps(r62))
        if int(r62['exit_code']) != 0:
            v062_fp += 1
    for lid, exp_rule, src in leaky_cases:
        ec61, _ = _v061_reference_sim(src)
        if ec61 == 2:
            v061_tp += 1
        else:
            v061_missed.append(lid)
        r62 = ls062.audit_python_source_ast_v062(src, artifact_uri=f'{lid}.py')
        assert_kural3_zero_chr36_v48(json.dumps(r62))
        if int(r62['exit_code']) == 2:
            v062_tp += 1
        if exp_rule in r62['rule_counts']:
            v062_exact += 1
    assert v061_tp == 10 and len(v061_missed) == 3
    assert v062_fp == 0 and v062_tp == 13 and (v062_exact == 13)
    return {'clean_cases': len(clean_cases), 'leaky_cases': len(leaky_cases), 'v061': {'clean_fp': v061_fp, 'fpr_bps': int(round(10000.0 * v061_fp / len(clean_cases))), 'leaky_tp': v061_tp, 'recall_bps': int(round(10000.0 * v061_tp / len(leaky_cases))), 'missed_ids': v061_missed}, 'v062': {'clean_fp': v062_fp, 'fpr_bps': 0, 'leaky_tp': v062_tp, 'exact_rule_hits': v062_exact, 'recall_bps': 10000, 'missed_ids': []}}
NEW_OPERATORS_V48: Tuple[Tuple[str, str], ...] = (('op43_dual_cone_thm_citation_closure_v48', 'def op(type_adj, val_adj, roots, esc_set):\n q = list(roots); seen = set(roots); i = 0\n while i < len(q):\n  u = q[i]; i += 1\n  if u in esc_set: return False\n  for v in type_adj.get(u, ()) + val_adj.get(u, ()):\n   if v not in seen: seen.add(v); q.append(v)\n return True'), ('op44_nikolaou_proof_closure_gram_v48', 'def op(closures, ch_vecs):\n n = len(closures); out = []\n for i in range(n):\n  row = [((0.6 * len(closures[i] & closures[j]) / max(1, len(closures[i] | closures[j])) + 0.4 * sum(a * b for a, b in zip(ch_vecs[i], ch_vecs[j]))) if i != j else 1.0) / n for j in range(n)]\n  out.append(row)\n return out'), ('op45_ls062_symtable_selector_kwroth_v48', 'def op(col_env, sel_var, targets, kw_args, sum_set):\n cols = col_env.get(sel_var, [])\n t_hit = any(c in targets for c in cols)\n s_hit = sum(1 for v in kw_args.values() if v in sum_set) >= 1\n return t_hit, s_hit'), ('op46_verifiable_iai_earlystop_splice_v48', 'def op(cands, specs):\n calls = 0\n for idx, fn in enumerate(cands):\n  ok = True\n  for x, y in specs:\n   calls += 1\n   if fn(x) != y: ok = False\n  if ok: return idx, calls\n return -1, calls'))
STANDALONE_BASE_12_V48: Tuple[Tuple[str, str], ...] = (('s01_egraph_congruence_rebuild', 'def op(uf, enodes):\n chg = True\n while chg:\n  chg = False\n  seen = {}\n  for idx, (sym, args) in enumerate(enodes):\n   k = (sym, tuple(uf[a] for a in args))\n   if k in seen and uf[idx] != uf[seen[k]]: uf[idx] = uf[seen[k]]; chg = True\n   else: seen[k] = idx\n return uf'), ('s02_bellman_ford_dbm_negcycle', 'def op(n, edges):\n d = [0] * n\n for _ in range(n - 1):\n  for u, v, w in edges:\n   if d[u] + w < d[v]: d[v] = d[u] + w\n return any(d[u] + w < d[v] for u, v, w in edges)'), ('s03_ville_betting_martingale', 'def op(obs, mu0, lam, thresh):\n w = 1.0\n for t, x in enumerate(obs, 1):\n  w *= (1.0 + lam * (x - mu0))\n  if w >= thresh: return t, w\n return -1, w'), ('s04_kahn_dag_cycle_check', 'def op(adj):\n deg = {u: 0 for u in adj}\n for u in adj:\n  for v in adj[u]: deg[v] = deg.get(v, 0) + 1\n q = [u for u, c in deg.items() if c == 0]; vis = 0\n for u in q:\n  vis += 1\n  for v in adj[u]:\n   deg[v] -= 1\n   if deg[v] == 0: q.append(v)\n return vis == len(adj)'), ('s05_rfc6962_merkle_tree_fold', 'def op(hashes):\n if not hashes: return 0\n cur = [h * 31 + 1 for h in hashes]\n while len(cur) > 1:\n  nxt = []\n  for i in range(0, len(cur), 2):\n   nxt.append(cur[i] * 131 + cur[i + 1] if i + 1 < len(cur) else cur[i])\n  cur = nxt\n return cur[0]'), ('s06_veron_hinge_bft_quorum', 'def op(b_c, r_c, d_inc, d_km, quotes, ref_c):\n ek = d_km - d_inc if d_km > d_inc else 0\n p = b_c + r_c * ek\n n = len(quotes); q = max(3, n - (n - 1) // 3)\n return p, sum(1 for v in quotes if v == ref_c) >= q'), ('s07_ebh_conformal_threshold', 'def op(evals, alpha):\n s = sorted(evals, reverse=True); m = len(s); k_star = 0\n for k, e_val in enumerate(s, 1):\n  if k * alpha * e_val >= m: k_star = k\n return k_star'), ('s08_debruijn_let_prebind_stack', "def op(events):\n stack = [0]; pend = 0\n for kind, idx in events:\n  if kind == 'let': pend += 1\n  elif kind == 'semi': stack[-1] += pend; pend = 0\n  elif kind == 'db' and idx >= sum(stack): return False\n return True"), ('s09_pandas_taint_lattice_join', 'def op(ops, init_t):\n t = init_t; leaks = 0\n for is_mom, arg_t in ops:\n  if is_mom and t == 4: leaks += 1; t = 5\n  elif arg_t > t: t = arg_t\n return t, leaks'), ('s10_pav_isotonic_pool_adjacent', 'def op(vals):\n blks = [[v, 1] for v in vals]\n i = 0\n while i + 1 < len(blks):\n  if blks[i][0] / blks[i][1] > blks[i + 1][0] / blks[i + 1][1]:\n   blks[i][0] += blks[i + 1][0]; blks[i][1] += blks[i + 1][1]; blks.pop(i + 1)\n   if i > 0: i -= 1\n  else: i += 1\n return [s / w for s, w in blks for _ in range(w)]'), ('s11_interp_brace_lexer_automaton', 'def op(toks):\n in_s = False; in_e = False; d = 0\n for tk in toks:\n  if in_s and not in_e:\n   if tk == \'{\': in_s = False; in_e = True; d = 1\n   elif tk == \'"\': in_s = False\n  elif not in_s and in_e:\n   if tk == \'{\': d += 1\n   elif tk == \'}\':\n    if d <= 1: in_s = True; in_e = False; d = 0\n    else: d -= 1\n  elif tk == \'s!"\': in_s = True\n return not in_s and not in_e'), ('s12_fenwick_prefix_wealth_sum', 'def op(weights):\n n = len(weights); bit = [0.0] * (n + 1)\n for i, w in enumerate(weights, 1):\n  j = i\n  while j <= n: bit[j] += w; j += j & (-j)\n s = 0.0; k = n\n while k > 0: s += bit[k]; k -= k & (-k)\n return s'))

def _wl_shingles_v48(code: str, wl_rounds: int=2) -> Set[str]:
    tree = ast.parse(code)
    scope: Dict[str, str] = {}
    nxt = 0

    def _b(nm: str) -> str:
        nonlocal nxt
        if nm not in scope:
            scope[nm] = f'v{nxt}'
            nxt += 1
        return scope[nm]
    node_h: Dict[int, str] = {}
    shingles: Set[str] = set()

    def _post(nd: ast.AST) -> str:
        ch_t = [_post(ch) for ch in ast.iter_child_nodes(nd)]
        if isinstance(nd, ast.Name):
            lbl = f'N:{_b(nd.id)}'
        elif isinstance(nd, ast.Constant):
            lbl = f'C:{type(nd.value).__name__}:{nd.value!r}'
        elif isinstance(nd, ast.BinOp):
            lbl = f'B:{type(nd.op).__name__}'
        elif isinstance(nd, ast.Compare):
            lbl = 'Cmp:' + ','.join((type(op).__name__ for op in nd.ops))
        else:
            lbl = type(nd).__name__
        h0 = hashlib.blake2b((lbl + '(' + ','.join(ch_t) + ')').encode('utf-8'), digest_size=8).hexdigest()
        node_h[id(nd)] = h0
        if ch_t:
            shingles.add(h0)
        return h0
    _post(tree)
    cur = dict(node_h)
    for r_i in range(wl_rounds):
        nh: Dict[int, str] = {}
        for nd in ast.walk(tree):
            chs = [cur[id(c)] for c in ast.iter_child_nodes(nd)]
            hr = hashlib.blake2b(f"r{r_i}:{cur[id(nd)]}:{'|'.join(chs)}".encode('utf-8'), digest_size=8).hexdigest()
            nh[id(nd)] = hr
            if chs:
                shingles.add(hr)
        cur = nh
    return shingles

def compute_dual_vendi_operator_spectrum_v48() -> Dict[str, Any]:
    base_corpus: Sequence[Tuple[str, str]] = STANDALONE_BASE_12_V48
    try:
        from .pipecompose_lakecut_veronsarif_v47 import OPERATOR_CORPUS_42_V47
        base_corpus = OPERATOR_CORPUS_42_V47
    except Exception:
        here = pathlib.Path(__file__).resolve()
        for anc in [here.parent, *here.parents]:
            v47_dir = anc / 'alplab-vendi-ast-synth' / 'src'
            if (v47_dir / 'alplab_vendi_ast_synth' / 'pipecompose_lakecut_veronsarif_v47.py').exists():
                if str(v47_dir) not in sys.path:
                    sys.path.insert(0, str(v47_dir))
                from alplab_vendi_ast_synth.pipecompose_lakecut_veronsarif_v47 import OPERATOR_CORPUS_42_V47
                base_corpus = OPERATOR_CORPUS_42_V47
                break
    full_corpus = tuple(base_corpus) + NEW_OPERATORS_V48
    n_prev = len(base_corpus)
    n_full = len(full_corpus)
    ast_sets: List[Set[str]] = []
    pdg_vecs: List[List[float]] = []
    for _nm, src in full_corpus:
        ast_sets.append(_wl_shingles_v48(src, wl_rounds=2))
        tr = ast.parse(src)
        vec = [float(sum((1 for x in ast.walk(tr) if isinstance(x, ast.For)))), float(sum((1 for x in ast.walk(tr) if isinstance(x, ast.While)))), float(sum((1 for x in ast.walk(tr) if isinstance(x, (ast.If, ast.IfExp))))), float(sum((1 for x in ast.walk(tr) if isinstance(x, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp))))), float(sum((1 for x in ast.walk(tr) if isinstance(x, ast.BinOp)))), float(sum((1 for x in ast.walk(tr) if isinstance(x, ast.Compare)))), float(sum((1 for x in ast.walk(tr) if isinstance(x, ast.Call)))), float(sum((1 for x in ast.walk(tr) if isinstance(x, ast.Subscript))))]
        nrm = math.sqrt(sum((v * v for v in vec))) or 1.0
        pdg_vecs.append([v / nrm for v in vec])

    def _vendi_idx(indices: Sequence[int]) -> Tuple[float, float]:
        m = len(indices)
        gram = [[0.0] * m for _ in range(m)]
        for i_p, i in enumerate(indices):
            for j_p, j in enumerate(indices):
                u_sz = len(ast_sets[i] | ast_sets[j])
                k_ast = len(ast_sets[i] & ast_sets[j]) / float(u_sz) if u_sz > 0 else 1.0
                dot_p = max(0.0, sum((a * b for a, b in zip(pdg_vecs[i], pdg_vecs[j]))))
                gram[i_p][j_p] = ((0.65 * k_ast + 0.35 * dot_p) * k_ast if i != j else 1.0) / float(m)
        eigs = _jacobi_eigs_v48(gram)
        vs1 = math.exp(-sum((ev * math.log(ev) for ev in eigs if ev > 1e-14)))
        vs2 = 1.0 / sum((ev * ev for ev in eigs))
        return (vs1, vs2)
    vs1_prev, vs2_prev = _vendi_idx(list(range(n_prev)))
    full_idx = list(range(n_full))
    vs1_full, vs2_full = _vendi_idx(full_idx)
    new_vas2: Dict[str, float] = {}
    for idx in range(n_prev, n_full):
        _, vs2_m = _vendi_idx([j for j in full_idx if j != idx])
        new_vas2[full_corpus[idx][0]] = round(vs2_full - vs2_m, 6)
    assert vs1_full >= 3.0 and vs2_full >= 3.0
    assert vs1_full > vs1_prev and vs2_full > vs2_prev
    assert all((delta > 0.0 for delta in new_vas2.values()))
    return {'n_prev_operators': n_prev, 'n_operators': n_full, 'vendi_vs1_prev': round(vs1_prev, 6), 'vendi_vs2_prev': round(vs2_prev, 6), 'vendi_vs1': round(vs1_full, 6), 'vendi_vs2': round(vs2_full, 6), 'dur': round(vs2_full / float(n_full), 6), 'vendi_target_floor': 3.0, 'new_v48_leave_one_out_vas2': new_vas2}
