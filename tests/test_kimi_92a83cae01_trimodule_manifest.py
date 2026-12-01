import importlib.util, json, pathlib, subprocess, sys, tempfile, unittest

class TestKimi92a83cae01TriModuleManifest(unittest.TestCase):
    def test_manifest_build_and_cli_e2e_zero_dep(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parent.parent
        suite_dir = repo_root / 'vitrin' / 'kimi_92a83cae01'
        verifier_dir = suite_dir / 'manifest_verifier'
        if str(verifier_dir) not in sys.path:
            sys.path.insert(0, str(verifier_dir))
        import build_and_verify_manifest as bvm
        manifest = bvm.build_manifest(suite_dir)
        self.assertEqual(manifest['total_artifact_count'], 37)
        self.assertTrue(manifest['chr36_constraint']['compliant'])
        self.assertGreater(manifest['konu4_ast_wl_vendi']['vendi_q2'], 1.5)
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            m_cli = suite_dir / 'muhur/src/muhur_cli.py'
            m_in = suite_dir / 'muhur/examples/sample_input.json'
            m_out = td_p / 'm_out.json'
            self.assertEqual(subprocess.run([sys.executable, '-B', str(m_cli), 'seal', '--input', str(m_in), '--output', str(m_out)], capture_output=True).returncode, 0)
            self.assertEqual(subprocess.run([sys.executable, '-B', str(m_cli), 'verify', '--receipt', str(m_out)], capture_output=True).returncode, 0)
            t_cli = suite_dir / 'tastetwin/src/tastetwin_cli.py'
            t_in = suite_dir / 'tastetwin/examples/sample_input.json'
            t_out = td_p / 't_out.json'
            self.assertEqual(subprocess.run([sys.executable, '-B', str(t_cli), 'run', '--input', str(t_in), '--output', str(t_out)], capture_output=True).returncode, 0)
            l_cli = suite_dir / 'leakspec-cli/src/leakspec_runner.py'
            l_cd = suite_dir / 'leakspec-cli/examples/clean_dataset.json'
            l_cp = suite_dir / 'leakspec-cli/examples/clean_pipeline.py'
            l_ld = suite_dir / 'leakspec-cli/examples/leaky_dataset.json'
            l_lp = suite_dir / 'leakspec-cli/examples/leaky_pipeline.py'
            self.assertEqual(subprocess.run([sys.executable, '-B', str(l_cli), 'audit', '--dataset', str(l_cd), '--pipeline', str(l_cp), '--embargo-sec', '3600'], capture_output=True).returncode, 0)
            self.assertEqual(subprocess.run([sys.executable, '-B', str(l_cli), 'audit', '--dataset', str(l_ld), '--pipeline', str(l_lp), '--embargo-sec', '3600'], capture_output=True).returncode, 2)
            self.assertEqual(subprocess.run([sys.executable, '-B', str(l_cli), 'audit', '--dataset', str(td_p / 'missing.json')], capture_output=True).returncode, 3)
            if importlib.util.find_spec('pytest') is not None:
                mf = td_p / 'ci_manifest.json'
                self.assertEqual(subprocess.run([sys.executable, '-B', str(verifier_dir / 'build_and_verify_manifest.py'), '--suite-root', str(suite_dir), '--manifest-out', str(mf)], capture_output=True).returncode, 0)
                self.assertEqual(subprocess.run([sys.executable, '-B', str(verifier_dir / 'build_and_verify_manifest.py'), '--verify-manifest', str(mf)], capture_output=True).returncode, 0)

if __name__ == '__main__':
    unittest.main()
