# SPDX-License-Identifier: MIT
"""Reproducible Rust build, cargo test, and multi-suite benchmark runner for Issue #28/#36/#49 and RootConeK4SharedBusDag."""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import subprocess

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
UPSTREAM_DIR = pathlib.Path(__file__).resolve().parent
WORK_DIR = pathlib.Path('/tmp/exgym_wave16')


def patch_main_and_mod(work_dir: pathlib.Path) -> None:
    mod_path = work_dir / 'src' / 'extract' / 'mod.rs'
    mod_txt = mod_path.read_text(encoding='utf-8')
    if 'pub mod root_cone_k4_shared_bus_dag;' not in mod_txt:
        mod_txt = mod_txt.replace(
            'pub mod prio_queue;',
            'pub mod prio_queue;\npub mod root_cone_k4_shared_bus_dag;',
        )
        mod_path.write_text(mod_txt, encoding='utf-8')

    main_path = work_dir / 'src' / 'main.rs'
    main_txt = main_path.read_text(encoding='utf-8')
    if '"root-cone-k4-shared-bus-dag"' not in main_txt:
        anchor = '"faster-greedy-dag"'
        idx = main_txt.index(anchor)
        closing = '\n        ),'  # exact tuple entry closing
        end_entry = main_txt.index(closing, idx) + len(closing)
        extra = (
            '\n        (\n'
            '            "global-greedy-dag",\n'
            '            ExtractorDetail {\n'
            '                extractor: extract::global_greedy_dag::GlobalGreedyDagExtractor.boxed(),\n'
            '                optimal: Optimal::Neither,\n'
            '                use_for_bench: true,\n'
            '            },\n'
            '        ),\n'
            '        (\n'
            '            "root-cone-k4-shared-bus-dag",\n'
            '            ExtractorDetail {\n'
            '                extractor: extract::root_cone_k4_shared_bus_dag::RootConeK4SharedBusDagExtractor.boxed(),\n'
            '                optimal: Optimal::Neither,\n'
            '                use_for_bench: true,\n'
            '            },\n'
            '        ),'
        )
        main_txt = main_txt[:end_entry] + extra + main_txt[end_entry:]
        main_path.write_text(main_txt, encoding='utf-8')


def main() -> None:
    env = dict(os.environ)
    env['PATH'] = os.path.expanduser('~/.cargo/bin') + ':/usr/local/bin:/usr/bin:/bin'
    env['RUSTFLAGS'] = '-D warnings'

    subprocess.run(['git', 'checkout', '-f', 'src/main.rs', 'src/extract/mod.rs'], cwd=WORK_DIR, check=True)
    (WORK_DIR / 'src' / 'extract' / 'global_greedy_dag.rs').write_text(
        (UPSTREAM_DIR / 'global_greedy_dag_issue28_fixed.rs').read_text(encoding='utf-8'),
        encoding='utf-8',
    )
    (WORK_DIR / 'src' / 'extract' / 'root_cone_k4_shared_bus_dag.rs').write_text(
        (UPSTREAM_DIR / 'root_cone_k4_shared_bus_dag.rs').read_text(encoding='utf-8'),
        encoding='utf-8',
    )
    patch_main_and_mod(WORK_DIR)

    rustc_ver = subprocess.run(['rustc', '--version'], env=env, capture_output=True, text=True, check=True).stdout.strip()
    b_res = subprocess.run(['cargo', 'build', '--release', '--offline'], cwd=WORK_DIR, env=env, capture_output=True, text=True)
    if b_res.returncode != 0:
        raise RuntimeError(f'cargo build failed:\n{b_res.stderr}')

    ut_res = subprocess.run(
        ['cargo', 'test', '--release', '--offline', 'extract::'],
        cwd=WORK_DIR,
        env=env,
        capture_output=True,
        text=True,
    )
    if ut_res.returncode != 0:
        raise RuntimeError(f'unit tests failed:\n{ut_res.stdout}\n{ut_res.stderr}')

    fuzz_res = subprocess.run(
        ['cargo', 'test', '--release', '--offline', 'run_on_test_egraphs'],
        cwd=WORK_DIR,
        env=env,
        capture_output=True,
        text=True,
    )
    if fuzz_res.returncode != 0:
        raise RuntimeError(f'fuzz egraphs failed:\n{fuzz_res.stdout}\n{fuzz_res.stderr}')

    datasets = [
        'data/eggcc-bril/duplicate_branch.bril.json',
        'data/eggcc-bril/branch_duplicate_work.bril.json',
        'data/set_covering/chess.json',
        'data/dummy_examples/choice.json',
        'data/diospyros/vector_2d_conv_2x2_2x2_root_36.json',
        'data/rover/box_filter_3iteration_egraph.json',
        'data/rover/box_filter_4iteration_egraph.json',
        'data/rover/box_filter_5iteration_egraph.json',
        'data/rover/fir_8_tap_5iteration_egraph.json',
        'data/rover/fir_8_tap_6iteration_egraph.json',
        'data/rover/fir_8_tap_7iteration_egraph.json',
        'data/rover/fir_8_tap_8iteration_egraph.json',
        'data/rover/mcm_3_7_21_original_8iteration_egraph.json',
        'data/rover/mcm_3_7_21_original_9iteration_egraph.json',
    ]
    extractors = [
        'faster-bottom-up',
        'faster-greedy-dag',
        'global-greedy-dag',
        'root-cone-k4-shared-bus-dag',
    ]

    rows = []
    out_tmp = WORK_DIR / 'bench_tmp.json'
    for ds in datasets:
        ds_path = WORK_DIR / ds
        raw_bytes = ds_path.read_bytes()
        sha16 = hashlib.sha256(raw_bytes).hexdigest()[:16]
        rec = {'dataset': ds, 'bytes': len(raw_bytes), 'sha256_prefix': sha16, 'extractors': {}}
        for ex in extractors:
            r = subprocess.run(
                ['./target/release/extraction-gym', ds, f'--extractor={ex}', f'--out={out_tmp}'],
                cwd=WORK_DIR,
                env=env,
                capture_output=True,
                text=True,
            )
            if r.returncode != 0:
                raise RuntimeError(f'{ex} failed on {ds}:\n{r.stderr}')
            parsed = json.loads(out_tmp.read_text(encoding='utf-8'))
            rec['extractors'][ex] = {
                'dag': float(parsed['dag']),
                'tree': float(parsed['tree']),
                'micros': int(parsed['micros']),
            }
        fgd_dag = rec['extractors']['faster-greedy-dag']['dag']
        fbu_dag = rec['extractors']['faster-bottom-up']['dag']
        k4_dag = rec['extractors']['root-cone-k4-shared-bus-dag']['dag']
        rec['k4_delta_vs_faster_greedy'] = round(k4_dag - fgd_dag, 6)
        rec['monotone_le_baselines'] = bool(k4_dag <= min(fgd_dag, fbu_dag) + 1e-6)
        rows.append(rec)

    patch_diff = subprocess.run(
        ['git', 'diff', 'src/extract/global_greedy_dag.rs'],
        cwd=WORK_DIR,
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    (UPSTREAM_DIR / '0002-fix-issue28-issue36-global-greedy-dag.patch').write_text(patch_diff, encoding='utf-8')

    report = {
        'upstream_repo': 'https://github.com/egraphs-good/extraction-gym',
        'upstream_base_commit': '903ba0f818b50608fe20ae9e0f03c35cb27bc50a',
        'rustc_version': rustc_ver,
        'rustflags': '-D warnings',
        'unit_tests_stdout': ut_res.stdout.strip(),
        'fuzz_test_egraphs_stdout': fuzz_res.stdout.strip(),
        'datasets_tested': len(rows),
        'all_monotone_le_baselines': all(r['monotone_le_baselines'] for r in rows),
        'strict_improvements_vs_faster_greedy': sum(1 for r in rows if r['k4_delta_vs_faster_greedy'] < -1e-6),
        'currency': 'USD',
        'cost_usd': 0.0,
        'kural3_chr36_bytes': 0,
        'benchmarks': rows,
    }
    out_report = UPSTREAM_DIR / 'issue28_k4_shared_bus_live_results.json'
    out_report.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
