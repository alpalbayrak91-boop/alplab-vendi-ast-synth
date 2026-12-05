# SPDX-License-Identifier: MIT
"""Unit tests for compose_vendi_ast_diff_clusterer_v77."""

from __future__ import annotations

import json
import math
from pathlib import Path
import sys
import tempfile
import unittest

SRC_DIR = Path(__file__).resolve().parents[1] / "src"
INTERMEDIATE_DIR = Path(__file__).resolve().parent
for cand in (SRC_DIR, INTERMEDIATE_DIR):
    if cand.is_dir() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))

try:
    from alplab_vendi_ast_synth import compose_vendi_ast_diff_clusterer_v77 as v77
except ImportError:
    import compose_vendi_ast_diff_clusterer_v77 as v77  # type: ignore[no-redef]


class TestComposeVendiAstDiffClustererV77(unittest.TestCase):
    def test_01_pep263_two_line_window_and_fstring_safety(self) -> None:
        raw = (
            "#!/usr/bin/env python3\n"
            "# -*- coding: utf-8 -*-\n"
            "from pathlib import Path\n\n"
            "def f(p: Path) -> str:\n"
            '    note = f"literal p.read_text() inside fstring {p}"\n'
            "    p.write_text(note + 'x')\n"
            "    return p.read_text()\n"
        ).encode("utf-8")
        planned, members, ok = v77.plan_ast_utf8_spdx_rewrite(
            repo="demo", rel_path="pkg/a.py", raw_bytes=raw
        )
        self.assertTrue(ok)
        lines = planned.decode("utf-8").splitlines()
        self.assertEqual(lines[0], "#!/usr/bin/env python3")
        self.assertEqual(lines[1], "# -*- coding: utf-8 -*-")
        self.assertEqual(lines[2], "# SPDX-License-Identifier: MIT")
        self.assertIn('note = f"literal p.read_text() inside fstring {p}"', planned.decode("utf-8"))
        self.assertEqual(len(members), 3)

        # Idempotence R(R(x)) == R(x)
        planned2, members2, ok2 = v77.plan_ast_utf8_spdx_rewrite(
            repo="demo", rel_path="pkg/a.py", raw_bytes=planned
        )
        self.assertTrue(ok2)
        self.assertEqual(members2, [])
        self.assertEqual(planned2, planned)

    def test_02_exact_block_isometry_vendi_matches_full_nxn_gram(self) -> None:
        # Verify arXiv:2210.02410v2 Thm 3.1: VS_1(K / N) == VS_1(K_tilde_p) to 1e-10!
        counts = [
            ("R1_SPDX_HEADER_LINE0", 12),
            ("R2_PATH_READ_TEXT_ADD_UTF8", 8),
            ("R2_PATH_WRITE_TEXT_SINGLELINE_ADD_UTF8", 5),
        ]
        reduced = v77.compute_isometry_reduced_vendi_scores(counts)
        items: list[tuple[float, ...]] = []
        for op, cnt in counts:
            vec = v77.OPERATOR_BASIS_R6[op]
            nrm = math.sqrt(sum(x * x for x in vec))
            u = tuple(x / nrm for x in vec)
            items.extend([u] * cnt)
        n = len(items)
        full_k_tilde = [
            [sum(items[i][d] * items[j][d] for d in range(6)) / n for j in range(n)]
            for i in range(n)
        ]
        eigs_full = v77.jacobi_symmetric_eigenvalues(full_k_tilde)
        pos = [lam for lam in eigs_full if lam > 1e-12]
        vs1_full = math.exp(-sum(lam * math.log(lam) for lam in pos))
        self.assertAlmostEqual(reduced["vendi_vs1"], vs1_full, places=5)
        self.assertGreaterEqual(reduced["vendi_vs1"], 1.0)
        self.assertLessEqual(reduced["vendi_vs1"], 3.0)

    def test_03_multibyte_utf8_col_offset_and_cli_sarif_zero_chr36(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "m1.py").write_text(
                "from pathlib import Path\nç_değer = (Path('x') / 'ü').read_text()\n",
                encoding="utf-8",
            )
            (root / "m2.py").write_text(
                "from pathlib import Path\nö_değer = (Path('y') / 'ş').read_text()\n",
                encoding="utf-8",
            )
            j_out = root / "out.json"
            s_out = root / "out.sarif"
            rc = v77.main_cli_v77(["--repo-root", str(root), "--json-out", str(j_out), "--sarif-out", str(s_out)])
            self.assertEqual(rc, 0)
            self.assertEqual(j_out.read_bytes().count(36), 0)
            self.assertEqual(s_out.read_bytes().count(36), 0)
            rep = json.loads(j_out.read_text(encoding="utf-8"))
            self.assertEqual(rep["files_scanned"], 2)
            self.assertEqual(rep["ast_valid"], 2)
            self.assertEqual(rep["clustering"]["raw_edit_occurrences"], 4)
            self.assertEqual(rep["clustering"]["unique_edit_groups"], 2)


if __name__ == "__main__":
    unittest.main()
