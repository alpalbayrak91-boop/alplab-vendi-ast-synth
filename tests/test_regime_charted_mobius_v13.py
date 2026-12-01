# SPDX-License-Identifier: MIT
"""Unit & 1000-trial PBT suite for KONU-4 v1.3.0 Regime-Charted Mobius AST Splicer."""
from __future__ import annotations

import inspect
import json
import random
import warnings

from alplab_vendi_ast_synth import regime_charted_mobius_v13 as m


def test_01_ast_regime_cutpoint_miner() -> None:
    sources, _ = m.build_specialist_donor_pool()
    cuts = m.mine_ast_regime_cutpoints(sources)
    assert cuts["d_km"] == [50]
    assert cuts["k_cas"] == [2]


def test_02_3d_mobius_exact_reconstruction_pbt_500() -> None:
    rng = random.Random(20261129)
    fn = m.ground_truth_veron_4regime_cents
    for _ in range(500):
        x = (rng.randint(5, 180), rng.randint(50, 1200), rng.randint(1, 6))
        a = (rng.randint(5, 180), rng.randint(50, 1200), rng.randint(1, 6))
        rec = fn(*a) + sum(m.mobius_subset_delta_3d(fn, x, a, mask) for mask in range(1, 8))
        assert rec == fn(*x)
        assert sum(m.mobius_subset_delta_3d(fn, a, a, mask) for mask in range(1, 8)) == 0


def test_03_single_anchor_cross_regime_leakage_counterexample() -> None:
    # Mirrors Lean theorem t10_single_anchor_cross_regime_leakage_witness
    t_fn = lambda d, w, _k: 0 if d <= 50 else (d - 50) * w
    bad_fn = lambda d, w, _k: 40 * w if d <= 50 else (d - 50) * w
    d_bad = m.mobius_subset_delta_3d(bad_fn, (80, 50, 1), (30, 10, 1), 3)
    d_true = m.mobius_subset_delta_3d(t_fn, (80, 50, 1), (30, 10, 1), 3)
    assert d_bad - d_true == -1600
    # Interior anchor (60, 10, 1) eliminates leakage completely
    assert m.mobius_subset_delta_3d(bad_fn, (80, 50, 1), (60, 10, 1), 3) == m.mobius_subset_delta_3d(t_fn, (80, 50, 1), (60, 10, 1), 3)


def test_04_ablation_zero_rmse_train_and_200_ood_and_sybil_vas2() -> None:
    rep = m.run_v13_ablation_benchmark(n_seeds=5)
    assert rep["v13_regime_charted_mobius_mean_rmse_cents"] == 0.0
    assert rep["v13_regime_charted_mobius_ood_mean_rmse_cents"] == 0.0
    assert rep["v13_regime_charted_mobius_mean_solved"] == 20.0
    assert rep["v13_regime_charted_mobius_ood_mean_solved"] == 200.0
    assert rep["v13_arbitrage_violations_50_to_51"] == 0
    assert rep["v12_single_anchor_mobius_min_rmse_cents"] > 250.0
    div = rep["diversity_8op_portfolio"]
    assert div["vs1_locally_scaled"] >= 7.5
    assert div["vs2_locally_scaled"] >= 7.0
    assert div["min_vas2"] > 0.5
    assert rep["sybil_clone_vas2"] < -0.4
    assert chr(36) not in json.dumps(rep)


def test_05_contaminated_donor_atom_subtraction_recovery() -> None:
    # Add a donor whose long-haul cell has BOTH ((d-50)*w)//250 AND an unwanted +19*(d-50) drift:
    # signed Mobius atom subtraction recovers exact 0.0 RMSE!
    nl = chr(10)
    sources, _ = m.build_specialist_donor_pool()
    sources[2] = "def veron_tariff_cents(d_km, w_kg, k_cas):" + nl + "    return 3500 + w_kg if d_km <= 50 else 3500 + 19 * (d_km - 50) + ((d_km - 50) * w_kg) // 250" + nl
    bench = m.build_veron_20case_benchmark()
    ood = m.build_veron_ood_200case_suite(seed=77)
    res = m.synthesize_regime_charted_mobius_ast(sources, bench, ood_eval=ood)
    assert res["rmse_cents"] == 0.0
    assert res["ood_rmse_cents"] == 0.0
    assert res["arbitrage_violations_50_to_51"] == 0


def test_06_zero_dunder_6ring_gate_1000_pbt() -> None:
    fn = m.regime_charted_mobius_v13_gate_bps
    assert fn.__code__.co_names == ()
    src = inspect.getsource(fn)
    assert chr(36) not in src
    with warnings.catch_warnings(record=True) as w:
        warnings.simplefilter("always")
        compile(src, "<gate>", "exec")
    assert len(w) == 0
    assert fn(True, 100, 100, 100, 100, 100) == -35000
    assert fn(79, 100, 100, 100, 100, 100) == -26000
    assert fn(80, 80, 80, 80, 80, 80) == 14000
    assert fn(100, 100, 100, 100, 100, 100) == 66800
    rng = random.Random(42)
    for _ in range(1000):
        r = [rng.randint(80, 99) for _ in range(6)]
        v00 = fn(*r)
        r1p = list(r); r1p[0] += 1
        r2p = list(r); r2p[1] += 1
        r12p = list(r); r12p[0] += 1; r12p[1] += 1
        assert fn(*r1p) - v00 >= 400
        assert fn(*r12p) - fn(*r1p) - fn(*r2p) + v00 == 2
