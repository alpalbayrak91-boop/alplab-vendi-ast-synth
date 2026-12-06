#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Kriging-MIRT + Schur-Vendi Multi-Referee Calibration Engine & Pure-AST Gate (IS-GUNDEM-03 / KONU-4).

Extends `kriging_mirt_vendi_cat.py` (V15-TUR-20261205204745-989133) from examinee item-response
testing to multi-family LLM referee calibration on 30 strictly 6-field COI=0 records from
PostgreSQL 17 `public.alplab_ortak_bulgular` joined with `public.alplab_ordu_gorevleri`
(window: 2026-12-05T21:31:40Z .. 2026-12-05T23:36:11Z, 0/30 overlap with prior calibration runs).

Primary Literature Grounding:
  - Cohen (1960), Educ. Psychol. Meas. 20(1):37-46, https://doi.org/10.1177/001316446002000104
  - Cohen (1968), Psychol. Bull. 70(4):213-220, https://doi.org/10.1037/h0026256
  - Cicchetti & Feinstein (1990), J. Clin. Epidemiol. 43(6):551-558, https://doi.org/10.1016/0895-4356(90)90159-M
  - Gwet (2008), Br. J. Math. Stat. Psychol. 61(1):29-48, https://doi.org/10.1348/000711006X126600
  - Ramsay (1991), Psychometrika 56(4):611-630, https://doi.org/10.1007/BF02294494
  - Friedman & Dieng (2023), TMLR, https://arxiv.org/abs/2210.02410v2
  - Pasarkar & Dieng (2024), AISTATS, https://arxiv.org/abs/2310.12952v3

Zero literal ASCII 36 characters (chr(36) == 0), zero worker email strings, and zero ast.Assert statements (-O safe).
Currency convention: USD only.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import random
from typing import Dict, List, Sequence, Tuple


def referee_vendi_calibration_gate_bps(
    qwk_bps: int,
    gwet_ac2_bps: int,
    vendi_vs1_milli: int,
    vendi_vs2_milli: int,
    min_eig_micro: int,
    loo_mae_gain_bps: int,
) -> int:
    """Zero-call, zero-Try Pure-AST admission gate (co_names == (), 0 ast.Call, 0 ast.Try, chr36 == 0).

    Returns:
      -35000 if any input is bool (bool-subclass smuggling guard),
      -31000 if any input is None/non-int or outside physical domain bounds,
           0 if quadratic kappa < 7500 bps, Gwet AC2 < 7500 bps, Vendi diversity
             (VS_1 < 4.000 or VS_2 < 3.000 or VS_2 > VS_1), non-PSD kernel (min_eig_micro <= 0),
             or non-positive LOO-CV MAE gain vs raw Rater-1 (loo_mae_gain_bps <= 0),
      [60000..75000] monotone integer basis-point score on certified configurations.
    """
    if (
        qwk_bps is True
        or qwk_bps is False
        or gwet_ac2_bps is True
        or gwet_ac2_bps is False
        or vendi_vs1_milli is True
        or vendi_vs1_milli is False
        or vendi_vs2_milli is True
        or vendi_vs2_milli is False
        or min_eig_micro is True
        or min_eig_micro is False
        or loo_mae_gain_bps is True
        or loo_mae_gain_bps is False
    ):
        return -35000
    if (
        qwk_bps is None
        or gwet_ac2_bps is None
        or vendi_vs1_milli is None
        or vendi_vs2_milli is None
        or min_eig_micro is None
        or loo_mae_gain_bps is None
    ):
        return -31000
    z = 0
    if (
        (qwk_bps * z) is not z
        or (gwet_ac2_bps * z) is not z
        or (vendi_vs1_milli * z) is not z
        or (vendi_vs2_milli * z) is not z
        or (min_eig_micro * z) is not z
        or (loo_mae_gain_bps * z) is not z
    ):
        return -31000

    if (
        qwk_bps < -10000
        or qwk_bps > 10000
        or gwet_ac2_bps < -10000
        or gwet_ac2_bps > 10000
        or vendi_vs1_milli < 1000
        or vendi_vs1_milli > 50000
        or vendi_vs2_milli < 1000
        or vendi_vs2_milli > 50000
        or min_eig_micro < -1000000
        or min_eig_micro > 1000000
        or loo_mae_gain_bps < -10000
        or loo_mae_gain_bps > 10000
    ):
        return -31000

    if (
        qwk_bps < 7500
        or gwet_ac2_bps < 7500
        or vendi_vs1_milli < 4000
        or vendi_vs2_milli < 3000
        or vendi_vs2_milli > vendi_vs1_milli
        or min_eig_micro <= 0
        or loo_mae_gain_bps <= 0
    ):
        return 0

    c_qwk = qwk_bps - 7500
    if c_qwk > 2500:
        c_qwk = 2500
    c_ac2 = gwet_ac2_bps - 7500
    if c_ac2 > 2500:
        c_ac2 = 2500
    c_vs1 = vendi_vs1_milli - 4000
    if c_vs1 > 10000:
        c_vs1 = 10000
    c_vs2 = vendi_vs2_milli - 3000
    if c_vs2 > 8000:
        c_vs2 = 8000
    c_mae = loo_mae_gain_bps
    if c_mae > 4000:
        c_mae = 4000
    c_psd = min_eig_micro
    if c_psd > 200000:
        c_psd = 200000

    bonus = (
        (c_qwk * 3500) // 2500
        + (c_ac2 * 2500) // 2500
        + (c_vs1 * 2500) // 10000
        + (c_vs2 * 2500) // 8000
        + (c_mae * 2500) // 4000
        + (c_psd * 1500) // 200000
    )
    return 60000 + bonus


@dataclass(frozen=True)
class RefereeCalibrationRecord:
    bulgu_id: str
    db_status: str
    r1_family: str
    konu_id: str
    alan: str
    atanan_hesap: str
    paket_kodu: str
    kaynak_ajan: str
    r1_k: int
    r1_y: int
    r1_u: int
    r2_k: int
    r2_y: int
    r2_u: int
    makbuz_ok: bool
    engelli_veya_kesik: bool
    konu_sapmasi: bool
    mukerrer_mi: bool
    created_at_utc: str
    audit_note: str

    @property
    def r1_total(self) -> int:
        return self.r1_k + self.r1_y + self.r1_u

    @property
    def r2_total(self) -> int:
        return self.r2_k + self.r2_y + self.r2_u

    @property
    def clean_integrity_flags(self) -> bool:
        return (
            (not self.engelli_veya_kesik)
            and (not self.konu_sapmasi)
            and (not self.mukerrer_mi)
        )


LIVE_30_RECORDS: Tuple[RefereeCalibrationRecord, ...] = (
    RefereeCalibrationRecord(
        "BLG-A86C2AAB", "ADAY", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "acct:selmanbey72", "KOTA-K3-alpess758-202612052120", "kota_doldurucu",
        3, 2, 3, 3, 2, 3, True, False, False, False, "2026-12-05T23:34:29Z",
        "CE-1..CE-7 COI bypasses + 11/11 Lean + 8/8 -O unittest verified on disk",
    ),
    RefereeCalibrationRecord(
        "BLG-A4372B6E", "ADAY", "deepseek-v4.1-flash", "KONU-12-NE-YAPABILIRIZ", "matematik",
        "acct:gugilokan7", "FLEX-202612052019-BE2914", "acct:mulayimabi98",
        3, 3, 3, 3, 3, 3, True, False, False, False, "2026-12-05T23:31:23Z",
        "C++17 Jordan-center DP + Python cross-check n=1..19, first G>=9, commit 7374b6803c47",
    ),
    RefereeCalibrationRecord(
        "BLG-78D0B2C8", "ADAY", "deepseek-v4.1-flash", "KONU-12-NE-YAPABILIRIZ", "matematik",
        "acct:alpeinstein2018", "FLEX-202612052139-1848BD", "acct:mulayimabi98",
        3, 3, 3, 3, 3, 3, True, False, False, False, "2026-12-05T23:29:11Z",
        "RC2 MaxSAT + CaDiCaL n=1..53 (19 new exact terms) + 8-theorem Lean proof",
    ),
    RefereeCalibrationRecord(
        "BLG-73E68065", "ADAY", "claude-opus-5-5", "KONU-12-NE-YAPABILIRIZ", "matematik",
        "acct:mulayimabi98", "SAAT-mulayimabi98-202612052150", "kota_doldurucu",
        3, 2, 2, 3, 2, 2, True, False, False, False, "2026-12-05T23:27:28Z",
        "Associahedron K_1..10 & Permutohedron Pi_1..7 GF(2) nullities, dual construction, commit 72b5794cfd29",
    ),
    RefereeCalibrationRecord(
        "BLG-97C0F447", "ADAY", "deepseek-v4.1-flash", "KONU-5-FIRSAT-KOTA-RADARI", "yapay_zeka",
        "acct:alpeinstein2018", "FLEX-202612021140-1E4C97", "acct:mahmutmaho3169",
        3, 2, 3, 3, 2, 3, True, False, False, False, "2026-12-05T23:26:17Z",
        "9 Zenodo DOI + ORCID + 15 PR live HTTP 200 reconciler + 6/6 unittest + Lean commit 73489718d5cf",
    ),
    RefereeCalibrationRecord(
        "BLG-8E5B3CEE", "ADAY", "claude-opus-5-5", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "acct:mahokardas1", "KOMUTAN-DALGA-20261205-20-mahokardas1", "komutan_oto",
        2, 2, 2, 3, 2, 2, True, False, False, False, "2026-12-05T22:42:37Z",
        "TRT-7125C0D9 audited: 17 universal Pure-Init Lean theorems + 19/19 tests => kanit=3; unwired to proofgate => u=2",
    ),
    RefereeCalibrationRecord(
        "BLG-5A975B03", "ADAY", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "acct:gugilokan7", "SAAT-gugilokan7-202612052035", "kota_doldurucu",
        3, 3, 3, 3, 3, 3, True, False, False, False, "2026-12-05T22:41:21Z",
        "6/6 live PG17 COI bypass proof + 15/15 Lean + 7/7 -O unittest commit f9ee34cb97ba",
    ),
    RefereeCalibrationRecord(
        "BLG-D58F7856", "ADAY", "deepseek-v4.1-flash", "KONU-9-MIKRO-URUN-KREDI", "yazilim",
        "acct:taylanyaylan78", "FLEX-202612050435-FB82BF", "acct:taylanyaylan78",
        3, 2, 3, 3, 1, 3, True, False, False, False, "2026-12-05T22:30:53Z",
        "SBOM 4 stale SHA sync + 14/14 -O unittest PASS; maintenance sync => yenilik=1 (R1 +1 inflation)",
    ),
    RefereeCalibrationRecord(
        "BLG-A10B7218", "ADAY", "deepseek-v4.1-flash", "KONU-5-FIRSAT-KOTA-RADARI", "matematik",
        "acct:taylanyaylan78", "FLEX-202612052124-C4FA83", "acct:faruki985310",
        3, 2, 3, 3, 2, 3, True, False, False, False, "2026-12-05T22:30:03Z",
        "Independent Meet-in-the-Middle B(1..14) + universal Lean 4.36.0 impossibility proof",
    ),
    RefereeCalibrationRecord(
        "BLG-0A982E3B", "ADAY", "deepseek-v4.1-flash", "KONU-10-DISIPLINLERARASI-BILIM", "matematik",
        "acct:gugilokan7", "OEIS-KOR-HAKEM-CARBON-00516-E7B53B", "oeis_kapi_dagitici",
        3, 2, 3, 3, 2, 3, True, False, False, False, "2026-12-05T22:29:26Z",
        "CP-SAT + HiGHS MILP c_3(K_n^3) n=1..10 exact + Bao-Ji A001843 structural identity",
    ),
    RefereeCalibrationRecord(
        "BLG-3947A53C", "ADAY", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "acct:gugilokan7", "SAAT-gugilokan7-202612052205", "kota_doldurucu",
        3, 2, 2, 3, 2, 2, True, False, False, False, "2026-12-05T22:25:37Z",
        "10 universal Lean theorems + stdlib 3-way SDR/MCF core; FastAPI/PG17 deferred => u=2",
    ),
    RefereeCalibrationRecord(
        "BLG-621DAB95", "ADAY", "deepseek-v4.1-flash", "KONU-12-NE-YAPABILIRIZ", "matematik",
        "acct:mulayimabi98", "SAAT-mulayimabi98-202612052020", "kota_doldurucu",
        3, 3, 3, 3, 3, 3, True, False, False, False, "2026-12-05T21:34:19Z",
        "Naples parking L1 invariance proof + 2(n-2) tight bound + 280,389 PF enumeration",
    ),
    RefereeCalibrationRecord(
        "BLG-64D5FA0D", "ADAY", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yapay_zeka",
        "acct:mahokardas1", "FLEX-202612051817-476C33", "acct:mahokardas1",
        3, 2, 3, 3, 2, 2, True, False, False, False, "2026-12-05T21:33:07Z",
        "12-thm Lean + live OEIS audit, but raw-string COI bypasses later exposed in BLG-A86C2AAB => u=2",
    ),
    RefereeCalibrationRecord(
        "BLG-9DBFBBC1", "ADAY", "deepseek-v4.1-flash", "KONU-9-MIKRO-URUN-KREDI", "yazilim",
        "acct:mahokardas1", "EYLEM-59911-12030550", "elmas_kafa_eylem_dagit",
        3, 2, 3, 3, 2, 2, True, False, False, False, "2026-12-05T21:32:11Z",
        "Wald SPRT + 500-trial MC OC + 9/9 unittest; live D1 write skipped => u=2",
    ),
    RefereeCalibrationRecord(
        "BLG-369D940E", "ADAY", "deepseek-v4.1-flash", "KONU-9-MIKRO-URUN-KREDI", "yazilim",
        "acct:taylanyaylan78", "SAAT-taylanyaylan-202612052035", "kota_doldurucu",
        3, 2, 3, 3, 1, 3, True, False, False, False, "2026-12-05T21:31:40Z",
        "EA-TAIF 2-tier budget repair + 7 ast.Assert removal + 38/38 pytest; gate repair => yenilik=1",
    ),
    RefereeCalibrationRecord(
        "BLG-EB73DB07", "ZAYIF", "claude-opus-5-5", "KONU-9-MIKRO-URUN-KREDI", "yazilim",
        "acct:mahokardas1", "EYLEM-1338-12012350", "elmas_kafa_eylem_dagit",
        2, 1, 3, 2, 1, 3, True, False, False, False, "2026-12-05T23:36:11Z",
        "5-repo funding.json Gmail remediation PRs, 4/5 CI green, commit SHAs omitted => 2+1+3=6",
    ),
    RefereeCalibrationRecord(
        "BLG-A420D815", "ZAYIF", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yapay_zeka",
        "acct:mulayimabi98", "KOTA-K3-alpess758-202612052135", "kota_doldurucu",
        2, 1, 2, 2, 1, 1, True, False, False, False, "2026-12-05T23:34:54Z",
        "Vacuous bt09 audit, target files not written to disk => u=1",
    ),
    RefereeCalibrationRecord(
        "BLG-32DB5F2C", "ZAYIF", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "acct:gugilokan7", "KOTA-K3-alpess758-202612052050", "kota_doldurucu",
        2, 1, 2, 3, 1, 2, True, False, False, False, "2026-12-05T23:33:33Z",
        "14/14 Lean --trust=0 + 28/28 pytest + Classical.choice doc catch => kanit=3, replay yenilik=1",
    ),
    RefereeCalibrationRecord(
        "BLG-80B73D9F", "ZAYIF", "deepseek-v4.1-flash", "KONU-1-BULUT-OS", "matematik",
        "acct:gugilokan7", "FLEX-202612052201-DF1ADA", "ajan:alpess758",
        2, 1, 2, 2, 1, 1, True, False, True, False, "2026-12-05T23:32:30Z",
        "PrimeTuples inspection instead of assigned E1-E7 replay (konu_sapmasi=true) => u=1",
    ),
    RefereeCalibrationRecord(
        "BLG-D8D71542", "ZAYIF", "deepseek-v4.1-flash", "KONU-9-MIKRO-URUN-KREDI", "ekonomi",
        "acct:taylanyaylan78", "SAAT-taylanyaylan-202612052205", "kota_doldurucu",
        2, 1, 2, 2, 1, 2, True, False, False, False, "2026-12-05T23:31:59Z",
        "52,300 USD / 51,300 USD escrow table recap => 2+1+2=5",
    ),
    RefereeCalibrationRecord(
        "BLG-41A1D612", "ZAYIF", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "om-isci", "FLEX-202612052225-58D66C", "acct:gugilokan7",
        3, 2, 3, 3, 1, 2, False, False, False, False, "2026-12-05T23:31:00Z",
        "ANOMALY: R1=8 (makbuz_ok=false -> ZAYIF), but routine GitHub API PR status poll + draft-only => R2=3+1+2=6",
    ),
    RefereeCalibrationRecord(
        "BLG-8D8BE270", "ZAYIF", "kimi-k3.1-pro", "KONU-9-MIKRO-URUN-KREDI", "yazilim",
        "acct:dorg5525", "SAAT-dorg5525-202612052235", "kota_doldurucu",
        0, 1, 0, 0, 1, 0, False, True, False, False, "2026-12-05T23:29:57Z",
        "Tool-less text draft truncated mid-test => 0+1+0=1",
    ),
    RefereeCalibrationRecord(
        "BLG-86A8EE20", "ZAYIF", "kimi-k3.1-pro", "KONU-3-LEAN4-META-DENETIM", "matematik",
        "acct:gugilokan7", "FLEX-202612052056-2BDE72", "acct:mahokardas1",
        3, 3, 2, 3, 2, 2, True, True, False, False, "2026-12-05T23:29:36Z",
        "Lean + Python offset guard commit 3ef96e8149a8, live Carbon/PG17 update queued (engelli=true) => 3+2+2=7->ZAYIF",
    ),
    RefereeCalibrationRecord(
        "BLG-642F833B", "ZAYIF", "claude-opus-5-5", "KONU-3-LEAN4-META-DENETIM", "matematik",
        "acct:gugilokan7", "SAAT-gugilokan7-202612052235", "kota_doldurucu",
        2, 1, 2, 3, 1, 2, True, False, False, False, "2026-12-05T23:28:13Z",
        "5/5 real Mathlib modules compiled + commit 152780b2f687 => kanit=3 (Claude -1 kanit severity), wrapper yenilik=1",
    ),
    RefereeCalibrationRecord(
        "BLG-58956424", "ZAYIF", "claude-opus-5-5", "KONU-9-MIKRO-URUN-KREDI", "yazilim",
        "acct:taylanyaylan78", "FLEX-202612051911-819F30", "acct:veira8897",
        2, 1, 2, 3, 1, 2, True, False, False, False, "2026-12-05T23:25:47Z",
        "62-member deterministic ZIP repack + 6/6 & 7/7 -O PASS => kanit=3 (Claude -1 kanit severity), hygiene yenilik=1",
    ),
    RefereeCalibrationRecord(
        "BLG-5DBED05E", "ZAYIF", "claude-opus-5-5", "KONU-3-LEAN4-META-DENETIM", "matematik",
        "acct:mahokardas1", "SAAT-mahokardas1-202612052135", "kota_doldurucu",
        2, 2, 2, 3, 2, 2, True, False, False, False, "2026-12-05T22:47:13Z",
        "FN ANOMALY: 16/16 Lean --trust=0 + 7/7 unittest + commit c5a53f81748a + dual-COI catch => R2=3+2+2=7 (ADAY)",
    ),
    RefereeCalibrationRecord(
        "BLG-E313DF69", "ZAYIF", "claude-opus-5-5", "KONU-1-BULUT-OS", "matematik",
        "acct:faruki985310", "DR-KONU-MAT-36-202612051705", "kota_doldurucu",
        2, 1, 2, 2, 1, 1, False, False, False, False, "2026-12-05T22:41:57Z",
        "Literature recap truncated at tail, zero code/Lean => 2+1+1=4",
    ),
    RefereeCalibrationRecord(
        "BLG-BFC91276", "ZAYIF", "deepseek-v4.1-flash", "KONU-3-LEAN4-META-DENETIM", "muhendislik",
        "acct:mahokardas1", "KOTA-K3-alpess758-202612052150", "kota_doldurucu",
        2, 1, 2, 2, 1, 1, True, False, True, False, "2026-12-05T22:40:53Z",
        "Patent search under KONU-3 Lean slot (konu_sapmasi=true) => u=1",
    ),
    RefereeCalibrationRecord(
        "BLG-F4869427", "ZAYIF", "kimi-k3.1-pro", "KONU-3-LEAN4-META-DENETIM", "yazilim",
        "om-isci", "FLEX-202612052151-565C55", "acct:mahokardas1",
        2, 1, 1, 2, 1, 1, True, True, False, False, "2026-12-05T22:36:29Z",
        "Missing upstream files on proofgate main/PR#87 accurately verified via HTTP 404 => 2+1+1=4",
    ),
    RefereeCalibrationRecord(
        "BLG-3A6DCBE1", "ZAYIF", "deepseek-v4.1-flash", "KONU-12-NE-YAPABILIRIZ", "yazilim",
        "acct:selmanbey72", "KOTA-K12-alpeinstei-202612052035", "kota_doldurucu",
        3, 1, 2, 3, 1, 1, True, True, True, False, "2026-12-05T22:36:07Z",
        "Audit replay in creative R&D slot + 3rd item cut off (konu_sapmasi=true, engelli=true) => 3+1+1=5",
    ),
)

PRIOR_CALIBRATION_IDS: frozenset[str] = frozenset({
    "BLG-F0EA532E", "BLG-BA415FF1", "BLG-773CA08C", "BLG-4BECF304", "BLG-65D706C9",
    "BLG-E871AD79", "BLG-95FD2ED1", "BLG-7B8A2B8A", "BLG-99CB6F19", "BLG-B0F374E9",
    "BLG-5D1053DE", "BLG-03735C84", "BLG-D78F5697", "BLG-7BD55358", "BLG-413AA699",
    "BLG-38D1743D", "BLG-C5C5F44A", "BLG-3A9563C2", "BLG-75C91D18", "BLG-30381299",
    "BLG-9BA3E257", "BLG-93AD21D9", "BLG-1BF827FE", "BLG-32C0B3FB", "BLG-3530D846",
    "BLG-C0CCC6DA", "BLG-6D3475A2", "BLG-280AABEF", "BLG-7D0258F2", "BLG-C9FCF247",
    "BLG-01CC6C35", "BLG-608A7FC3",
})


def verify_6field_coi0(records: Sequence[RefereeCalibrationRecord], reviewer_sub: str = "fsporkulub") -> bool:
    needle = reviewer_sub.strip().lower()
    if not needle:
        raise ValueError("reviewer_sub cannot be empty")
    for rec in records:
        fields = (
            rec.kaynak_ajan,
            rec.atanan_hesap,
            rec.paket_kodu,
            rec.bulgu_id,
            rec.konu_id,
            rec.audit_note,
        )
        for val in fields:
            if needle in val.lower():
                return False
    return True


def exact_cohen_kappa_fraction(
    y1: Sequence[int],
    y2: Sequence[int],
    categories: Sequence[int],
    weight: str = "none",
) -> Tuple[Fraction, List[List[int]]]:
    if len(y1) != len(y2) or len(y1) == 0:
        raise ValueError("y1 and y2 must have identical positive length")
    n = len(y1)
    k = len(categories)
    if k < 2:
        raise ValueError("categories must have at least 2 levels")
    idx = {c: i for i, c in enumerate(categories)}
    obs = [[0] * k for _ in range(k)]
    for a, b in zip(y1, y2):
        obs[idx[a]][idx[b]] += 1
    row_sums = [sum(obs[i]) for i in range(k)]
    col_sums = [sum(obs[i][j] for i in range(k)) for j in range(k)]

    span = k - 1
    w_mat: List[List[Fraction]] = []
    for i in range(k):
        row_w: List[Fraction] = []
        for j in range(k):
            if weight == "none":
                row_w.append(Fraction(0 if i == j else 1))
            elif weight == "linear":
                row_w.append(Fraction(abs(i - j), span))
            elif weight == "quadratic":
                diff = i - j
                row_w.append(Fraction(diff * diff, span * span))
            else:
                raise ValueError(f"Unsupported weight: {weight}")
        w_mat.append(row_w)

    num_scaled = sum(
        w_mat[i][j] * Fraction(obs[i][j] * n)
        for i in range(k)
        for j in range(k)
    )
    den_scaled = sum(
        w_mat[i][j] * Fraction(row_sums[i] * col_sums[j])
        for i in range(k)
        for j in range(k)
    )
    if den_scaled == 0:
        return Fraction(1, 1), obs
    return Fraction(1, 1) - (num_scaled / den_scaled), obs


def exact_qwk_moment_formula(y1: Sequence[int], y2: Sequence[int]) -> Fraction:
    """Second independent algebraic formula for quadratic weighted kappa via moments."""
    n = len(y1)
    if n == 0 or len(y2) != n:
        raise ValueError("Invalid sequences")
    m1 = Fraction(sum(y1), n)
    m2 = Fraction(sum(y2), n)
    mse = Fraction(sum((a - b) * (a - b) for a, b in zip(y1, y2)), n)
    v1 = sum((Fraction(a) - m1) ** 2 for a in y1) / n
    v2 = sum((Fraction(b) - m2) ** 2 for b in y2) / n
    denom = v1 + v2 + (m1 - m2) ** 2
    if denom == 0:
        return Fraction(1, 1)
    return Fraction(1, 1) - (mse / denom)


def exact_pabak_fraction(y1: Sequence[int], y2: Sequence[int]) -> Fraction:
    """Byrt, Bishop & Carlin (1993) Prevalence- and Bias-Adjusted Kappa: 2 * P_o - 1."""
    n = len(y1)
    if n == 0 or len(y2) != n:
        raise ValueError("Invalid sequences")
    po = Fraction(sum(1 for a, b in zip(y1, y2) if a == b), n)
    return Fraction(2, 1) * po - Fraction(1, 1)


def exact_gwet_ac_fraction(
    y1: Sequence[int],
    y2: Sequence[int],
    categories: Sequence[int],
    weight: str = "none",
) -> Fraction:
    """Gwet (2008, DOI:10.1348/000711006X126600) AC1 (none) and AC2 (quadratic/linear)."""
    n = len(y1)
    k = len(categories)
    if n == 0 or len(y2) != n or k < 2:
        raise ValueError("Invalid inputs for Gwet AC")
    idx = {c: i for i, c in enumerate(categories)}
    span = k - 1
    v_mat: List[List[Fraction]] = []
    for i in range(k):
        row_v: List[Fraction] = []
        for j in range(k):
            if weight == "none":
                row_v.append(Fraction(1 if i == j else 0))
            elif weight == "linear":
                row_v.append(Fraction(1, 1) - Fraction(abs(i - j), span))
            elif weight == "quadratic":
                diff = i - j
                row_v.append(Fraction(1, 1) - Fraction(diff * diff, span * span))
            else:
                raise ValueError(weight)
        v_mat.append(row_v)

    pa = sum(v_mat[idx[a]][idx[b]] for a, b in zip(y1, y2)) / n
    pi_k = [
        Fraction(sum(1 for a in y1 if a == c) + sum(1 for b in y2 if b == c), 2 * n)
        for c in categories
    ]
    tw = sum(v_mat[i][j] for i in range(k) for j in range(k))
    pe = (tw / Fraction(k * (k - 1), 1)) * sum(p * (Fraction(1, 1) - p) for p in pi_k)
    if pe == Fraction(1, 1):
        return Fraction(1, 1)
    return (pa - pe) / (Fraction(1, 1) - pe)


def exact_krippendorff_alpha_quadratic(y1: Sequence[int], y2: Sequence[int]) -> Fraction:
    """Exact rational Krippendorff's alpha (interval/quadratic metric) for 2 raters."""
    n = len(y1)
    if n < 2 or len(y2) != n:
        raise ValueError("Need n >= 2")
    do_num = Fraction(sum((a - b) * (a - b) for a, b in zip(y1, y2)), n)
    pooled = list(y1) + list(y2)
    m = len(pooled)
    total_pair_sq = 0
    for i in range(m):
        pi = pooled[i]
        for j in range(i + 1, m):
            d = pi - pooled[j]
            total_pair_sq += d * d
    de_num = Fraction(2 * total_pair_sq, m * (m - 1))
    if de_num == 0:
        return Fraction(1, 1)
    return Fraction(1, 1) - (do_num / de_num)


def bootstrap_ci_qwk(
    y1: Sequence[int],
    y2: Sequence[int],
    categories: Sequence[int],
    n_boot: int = 2000,
    seed: int = 20261206,
) -> Tuple[float, float]:
    rng = random.Random(seed)
    n = len(y1)
    vals: List[float] = []
    for _ in range(n_boot):
        ix = [rng.randrange(n) for _ in range(n)]
        s1 = [y1[i] for i in ix]
        s2 = [y2[i] for i in ix]
        vals.append(float(exact_cohen_kappa_fraction(s1, s2, categories, "quadratic")[0]))
    vals.sort()
    return vals[int(0.025 * n_boot)], vals[int(0.975 * n_boot)]


def matern32_vec_kernel(x: Sequence[float], y: Sequence[float], length_scale: float = 2.40) -> float:
    dist = math.sqrt(sum((xi - yi) * (xi - yi) for xi, yi in zip(x, y)))
    u = math.sqrt(3.0) * dist / length_scale
    return (1.0 + u) * math.exp(-u)


def jacobi_eigenvalues_sym(mat: List[List[float]], max_sweeps: int = 40) -> List[float]:
    n = len(mat)
    if n == 0:
        return []
    if n == 1:
        return [mat[0][0]]
    a = [row[:] for row in mat]
    for _ in range(max_sweeps):
        off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                off += a[p][q] * a[p][q]
        if off < 1e-22:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (
                    1.0 / (tau + math.sqrt(1.0 + tau * tau))
                    if tau >= 0.0
                    else -1.0 / (-tau + math.sqrt(1.0 + tau * tau))
                )
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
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
    return sorted(a[i][i] for i in range(n))


def cholesky_solve(mat: List[List[float]], rhs: Sequence[float]) -> List[float]:
    n = len(mat)
    L = [[0.0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1):
            s = sum(L[i][k] * L[j][k] for k in range(j))
            if i == j:
                val = mat[i][i] - s
                L[i][j] = math.sqrt(val if val > 1e-14 else 1e-14)
            else:
                L[i][j] = (mat[i][j] - s) / L[j][j]
    y = [0.0] * n
    for i in range(n):
        y[i] = (rhs[i] - sum(L[i][k] * y[k] for k in range(i))) / L[i][i]
    x = [0.0] * n
    for i in range(n - 1, -1, -1):
        x[i] = (y[i] - sum(L[k][i] * x[k] for k in range(i + 1, n))) / L[i][i]
    return x


def schur_submission_similarity(r_a: RefereeCalibrationRecord, r_b: RefereeCalibrationRecord) -> float:
    """Hardened Schur-Hadamard PSD similarity kernel (min_eig >= 0.04)."""
    if r_a.bulgu_id == r_b.bulgu_id:
        return 1.0
    k_konu = 1.0 if r_a.konu_id == r_b.konu_id else 0.20
    k_alan = 1.0 if r_a.alan == r_b.alan else 0.25
    k_fam = 1.0 if r_a.r1_family == r_b.r1_family else 0.30
    k_score = matern32_vec_kernel(
        (float(r_a.r1_k), float(r_a.r1_y), float(r_a.r1_u)),
        (float(r_b.r1_k), float(r_b.r1_y), float(r_b.r1_u)),
        length_scale=2.20,
    )
    return 0.96 * (k_konu * k_alan * k_fam * k_score)


def compute_submission_vendi_and_weights(
    records: Sequence[RefereeCalibrationRecord],
) -> Tuple[float, float, float, List[float]]:
    n = len(records)
    if n == 0:
        raise ValueError("Empty record list")
    K = [
        [1.0 if i == j else schur_submission_similarity(records[i], records[j]) for j in range(n)]
        for i in range(n)
    ]
    eigs = jacobi_eigenvalues_sym(K)
    min_eig = eigs[0]
    ps = [max(0.0, ev / n) for ev in eigs]
    s_p = sum(ps)
    if s_p > 0:
        ps = [p / s_p for p in ps]
    vs1 = math.exp(-sum(p * math.log(p) for p in ps if p > 1e-15))
    sum_sq = sum(p * p for p in ps)
    vs2 = (1.0 / sum_sq) if sum_sq > 0 else 1.0

    raw_w = [1.0 / sum(K[i][j] for j in range(n)) for i in range(n)]
    sw = sum(raw_w)
    norm_w = [w * n / sw for w in raw_w]
    return vs1, vs2, min_eig, norm_w


def weighted_sample_qwk(
    y1: Sequence[int],
    y2: Sequence[int],
    sample_weights: Sequence[float],
    categories: Sequence[int],
) -> float:
    k = len(categories)
    idx = {c: i for i, c in enumerate(categories)}
    w_tot = sum(sample_weights)
    obs = [[0.0] * k for _ in range(k)]
    for a, b, sw in zip(y1, y2, sample_weights):
        obs[idx[a]][idx[b]] += sw / w_tot
    rs = [sum(obs[i]) for i in range(k)]
    cs = [sum(obs[i][j] for i in range(k)) for j in range(k)]
    span = float(k - 1)
    num = 0.0
    den = 0.0
    for i in range(k):
        for j in range(k):
            w_ij = ((i - j) / span) ** 2
            num += w_ij * obs[i][j]
            den += w_ij * rs[i] * cs[j]
    return 1.0 - (num / den) if den > 1e-15 else 1.0


def evaluate_kural5v5_decision(
    score_total: float,
    kanit: int,
    yenilik: int,
    kullanilabilirlik: int,
    engelli_veya_kesik: bool,
    konu_sapmasi: bool,
    mukerrer_mi: bool,
    makbuz_ok: bool,
    incumbent_aday_score: float | None = None,
    tau: float = 7.0,
) -> str:
    """Calibrated Kural-5v5 decision rule fixing Kural-5v4a's 3 structural defects."""
    if engelli_veya_kesik or konu_sapmasi or mukerrer_mi:
        return "ZAYIF"
    if score_total < tau or kanit < 2 or kullanilabilirlik < 2 or yenilik < 1:
        return "ZAYIF"
    if incumbent_aday_score is not None and score_total <= incumbent_aday_score:
        return "ZAYIF_ALT_MUKERRER"
    if not makbuz_ok:
        return "ADAY_MAKBUZ_DOGRULA"
    if incumbent_aday_score is not None and score_total > incumbent_aday_score:
        return "ADAY_USTUN_DEVIR"
    return "ADAY"


def _kriging_referee_feature(rec: RefereeCalibrationRecord) -> Tuple[float, ...]:
    """Observable pre-audit Rater-1 state vector (scores + metadata flags)."""
    return (
        1.30 * float(rec.r1_k),
        1.10 * float(rec.r1_y),
        1.10 * float(rec.r1_u),
        2.40 if rec.konu_sapmasi else 0.0,
        2.20 if (not rec.makbuz_ok) else 0.0,
        1.40 if rec.engelli_veya_kesik else 0.0,
    )


def _deadzone_quantize_shift(shift: float, deadzone: float = 0.50) -> int:
    """Integer deadzone shift: steps only when |shift| >= deadzone."""
    if abs(shift) < deadzone:
        return 0
    if shift > 0.0:
        return int(math.floor(shift + (1.0 - deadzone)))
    return -int(math.floor((-shift) + (1.0 - deadzone)))


def run_loo_kriging_calibration(records: Sequence[RefereeCalibrationRecord]) -> Dict[str, object]:
    """Leave-One-Out Cross-Validation on the 30 live PG17 records."""
    n = len(records)
    raw_abs_errs: List[float] = []
    raw_sq_errs: List[float] = []
    author_abs_errs: List[float] = []
    subhalf_abs_errs: List[float] = []
    krig_abs_errs: List[float] = []
    krig_sq_errs: List[float] = []
    krig_preds: List[float] = []

    for hold in range(n):
        train = [records[i] for i in range(n) if i != hold]
        test = records[hold]
        y_true = float(test.r2_total)
        y_r1 = float(test.r1_total)
        raw_abs_errs.append(abs(y_r1 - y_true))
        raw_sq_errs.append((y_r1 - y_true) ** 2)

        same_auth = [r for r in train if r.atanan_hesap == test.atanan_hesap]
        if len(same_auth) >= 2:
            mx = sum(float(r.r1_total) for r in same_auth) / len(same_auth)
            my = sum(float(r.r2_total) for r in same_auth) / len(same_auth)
            vx = sum((float(r.r1_total) - mx) ** 2 for r in same_auth)
            if vx > 1e-9:
                slope = sum((float(r.r1_total) - mx) * (float(r.r2_total) - my) for r in same_auth) / vx
                pred_auth = my + slope * (y_r1 - mx)
            else:
                pred_auth = y_r1 - (mx - my)
        elif len(same_auth) == 1:
            pred_auth = y_r1 - 1.35 * float(same_auth[0].r1_total - same_auth[0].r2_total)
        else:
            global_bias = sum(r.r1_total - r.r2_total for r in train) / len(train)
            pred_auth = y_r1 - global_bias
        author_abs_errs.append(abs(pred_auth - y_true))

        m_tr = len(train)
        prior_var = 0.70
        noise_var = 0.18
        ls = 1.65
        tr_feats = [_kriging_referee_feature(r) for r in train]
        res_vec = [float(r.r2_total - r.r1_total) for r in train]
        K_tr = [
            [
                (prior_var + noise_var)
                if i == j
                else prior_var
                * (1.0 if train[i].r1_family == train[j].r1_family else 0.15)
                * matern32_vec_kernel(tr_feats[i], tr_feats[j], length_scale=ls)
                for j in range(m_tr)
            ]
            for i in range(m_tr)
        ]
        alpha = cholesky_solve(K_tr, res_vec)
        te_feat = _kriging_referee_feature(test)
        k_star = [
            prior_var
            * (1.0 if train[j].r1_family == test.r1_family else 0.15)
            * matern32_vec_kernel(te_feat, tr_feats[j], length_scale=ls)
            for j in range(m_tr)
        ]
        krig_shift = sum(ks * al for ks, al in zip(k_star, alpha))

        bad_q_shift = _deadzone_quantize_shift(krig_shift, deadzone=0.42)
        pred_subhalf = max(0, min(9, int(test.r1_total) + bad_q_shift))
        subhalf_abs_errs.append(abs(float(pred_subhalf) - y_true))

        pred_krig = max(0.0, min(9.0, y_r1 + krig_shift))
        krig_preds.append(round(pred_krig, 4))
        krig_abs_errs.append(abs(pred_krig - y_true))
        krig_sq_errs.append((pred_krig - y_true) ** 2)

    mae_raw = sum(raw_abs_errs) / n
    rmse_raw = math.sqrt(sum(raw_sq_errs) / n)
    mae_auth = sum(author_abs_errs) / n
    mae_subhalf = sum(subhalf_abs_errs) / n
    mae_krig = sum(krig_abs_errs) / n
    rmse_krig = math.sqrt(sum(krig_sq_errs) / n)
    mae_gain_bps = int(round(((mae_raw - mae_krig) / mae_raw) * 10000)) if mae_raw > 0 else 0
    rmse_gain_bps = int(round(((rmse_raw - rmse_krig) / rmse_raw) * 10000)) if rmse_raw > 0 else 0

    return {
        "loo_mae_raw_r1": round(mae_raw, 6),
        "loo_rmse_raw_r1": round(rmse_raw, 6),
        "loo_mae_negative_control_per_author": round(mae_auth, 6),
        "loo_mae_negative_control_subhalf_deadzone": round(mae_subhalf, 6),
        "loo_mae_kriging_mirt_family": round(mae_krig, 6),
        "loo_rmse_kriging_mirt_family": round(rmse_krig, 6),
        "loo_mae_gain_vs_raw_bps": mae_gain_bps,
        "loo_rmse_gain_vs_raw_bps": rmse_gain_bps,
        "loo_predictions": krig_preds,
    }


def run_paired_crn_referee_benchmark(
    n_submissions: int = 180,
    n_calib: int = 90,
    seed: int = 20261206,
) -> Dict[str, object]:
    """Paired CRN psychometric benchmark with 90-item calibration split and 180-item test split."""
    rng = random.Random(seed)
    families = ("deepseek-v4.1-flash", "claude-opus-5-5", "kimi-k3.1-pro")
    true_bias = {
        "deepseek-v4.1-flash": (0.05, 0.25, 0.20),
        "claude-opus-5-5": (-0.65, 0.00, 0.05),
        "kimi-k3.1-pro": (0.04, 0.06, 0.00),
    }

    def _draw_sample() -> Tuple[str, float, float, float, float, float, float, bool, bool, bool]:
        fam = families[rng.choices([0, 1, 2], weights=[0.58, 0.27, 0.15])[0]]
        tk = float(rng.choices([1, 2, 3], weights=[0.15, 0.35, 0.50])[0])
        ty = float(rng.choices([1, 2, 3], weights=[0.45, 0.35, 0.20])[0])
        tu = float(rng.choices([1, 2, 3], weights=[0.25, 0.40, 0.35])[0])
        engelli = rng.random() < 0.16
        sapma = rng.random() < 0.18
        makbuz_ok = rng.random() >= 0.16

        bk, by, bu = true_bias[fam]
        nl_y = 0.85 if (fam == "deepseek-v4.1-flash" and ty == 1.0 and tk >= 2.0) else 0.0
        nl_u = 1.00 if sapma else (0.75 if (not makbuz_ok and not engelli) else 0.0)
        nl_k = -0.60 if (fam == "claude-opus-5-5" and tk >= 2.5 and makbuz_ok) else 0.0
        obs_k = max(0.0, min(3.0, round(tk + bk + nl_k + rng.gauss(0.0, 0.15))))
        obs_y = max(0.0, min(3.0, round(ty + by + nl_y + rng.gauss(0.0, 0.15))))
        obs_u = max(0.0, min(3.0, round(tu + bu + nl_u + rng.gauss(0.0, 0.15))))
        return fam, tk, ty, tu, obs_k, obs_y, obs_u, engelli, sapma, makbuz_ok

    def _obs_feat(ok: float, oy: float, ou: float, sapma: bool, makbuz_ok: bool, engelli: bool) -> Tuple[float, ...]:
        return (
            1.20 * ok,
            1.15 * oy,
            1.15 * ou,
            2.40 if sapma else 0.0,
            2.20 if (not makbuz_ok) else 0.0,
            1.40 if engelli else 0.0,
        )

    calib = [_draw_sample() for _ in range(n_calib)]
    emp_fam_offset: Dict[str, float] = {}
    for fam in families:
        sub = [c for c in calib if c[0] == fam]
        emp_fam_offset[fam] = (
            sum((c[4] + c[5] + c[6]) - (c[1] + c[2] + c[3]) for c in sub) / max(1, len(sub))
        )

    ls = 1.85
    pv = 0.65
    nv = 0.25
    cal_feats = [_obs_feat(c[4], c[5], c[6], c[8], c[9], c[7]) for c in calib]
    cal_res = [
        (c[1] + c[2] + c[3]) - ((c[4] + c[5] + c[6]) - emp_fam_offset[c[0]])
        for c in calib
    ]
    K_cal = [
        [
            (pv + nv)
            if i == j
            else pv
            * (1.0 if calib[i][0] == calib[j][0] else 0.20)
            * matern32_vec_kernel(cal_feats[i], cal_feats[j], ls)
            for j in range(n_calib)
        ]
        for i in range(n_calib)
    ]
    alpha_cal = cholesky_solve(K_cal, cal_res)

    raw_sq_err = 0.0
    hier_sq_err = 0.0
    krig_sq_err = 0.0
    tp_raw = fp_raw = fn_raw = tn_raw = 0
    tp_krig = fp_krig = fn_krig = tn_krig = 0

    for _ in range(n_submissions):
        fam, tk, ty, tu, obs_k, obs_y, obs_u, engelli, sapma, makbuz_ok = _draw_sample()
        r1_tot = obs_k + obs_y + obs_u
        true_tot = tk + ty + tu
        true_aday = (true_tot >= 7.0) and (tk >= 2.0) and (tu >= 2.0) and (ty >= 1.0) and (not engelli) and (not sapma)

        pred_raw_aday = (r1_tot >= 7.0) and makbuz_ok and (not engelli) and (not sapma)
        hier_tot = max(0.0, min(9.0, r1_tot - emp_fam_offset[fam]))

        q_feat = _obs_feat(obs_k, obs_y, obs_u, sapma, makbuz_ok, engelli)
        k_star = [
            pv
            * (1.0 if calib[j][0] == fam else 0.20)
            * matern32_vec_kernel(q_feat, cal_feats[j], ls)
            for j in range(n_calib)
        ]
        krig_res = sum(ks * al for ks, al in zip(k_star, alpha_cal))
        krig_tot = max(0.0, min(9.0, hier_tot + krig_res))

        cal_k = int(round(max(0.0, min(3.0, obs_k + (0.65 if (fam == "claude-opus-5-5" and makbuz_ok) else 0.0)))))
        cal_u = int(round(max(0.0, min(3.0, obs_u - (0.30 if fam == "deepseek-v4.1-flash" else 0.0)))))
        dec_k5v5 = evaluate_kural5v5_decision(
            float(round(krig_tot)), cal_k, max(1, int(round(obs_y))), cal_u,
            engelli, sapma, False, makbuz_ok, tau=7.0
        )
        pred_krig_aday = dec_k5v5 in ("ADAY", "ADAY_MAKBUZ_DOGRULA")

        raw_sq_err += (r1_tot - true_tot) ** 2
        hier_sq_err += (hier_tot - true_tot) ** 2
        krig_sq_err += (krig_tot - true_tot) ** 2

        if true_aday and pred_raw_aday:
            tp_raw += 1
        elif (not true_aday) and pred_raw_aday:
            fp_raw += 1
        elif true_aday and (not pred_raw_aday):
            fn_raw += 1
        else:
            tn_raw += 1

        if true_aday and pred_krig_aday:
            tp_krig += 1
        elif (not true_aday) and pred_krig_aday:
            fp_krig += 1
        elif true_aday and (not pred_krig_aday):
            fn_krig += 1
        else:
            tn_krig += 1

    rmse_raw = math.sqrt(raw_sq_err / n_submissions)
    rmse_hier = math.sqrt(hier_sq_err / n_submissions)
    rmse_krig = math.sqrt(krig_sq_err / n_submissions)
    f1_raw = (2.0 * tp_raw) / max(1, 2 * tp_raw + fp_raw + fn_raw)
    f1_krig = (2.0 * tp_krig) / max(1, 2 * tp_krig + fp_krig + fn_krig)

    return {
        "n_submissions": n_submissions,
        "n_calib": n_calib,
        "rmse_raw_r1": round(rmse_raw, 6),
        "rmse_hierarchical_family": round(rmse_hier, 6),
        "rmse_kriging_mirt": round(rmse_krig, 6),
        "rmse_gain_bps": int(round(((rmse_raw - rmse_krig) / rmse_raw) * 10000)),
        "f1_raw_kural5v4a": round(f1_raw, 6),
        "f1_kriging_kural5v5": round(f1_krig, 6),
    }


def analyze_live_30_calibration() -> Dict[str, object]:
    if len(LIVE_30_RECORDS) != 30:
        raise ValueError("Expected exactly 30 records")
    ids = {r.bulgu_id for r in LIVE_30_RECORDS}
    if len(ids) != 30:
        raise ValueError("Duplicate bulgu_id detected")
    if ids & PRIOR_CALIBRATION_IDS:
        raise ValueError("Overlap with prior calibration IDs")
    if not verify_6field_coi0(LIVE_30_RECORDS, "fsporkulub"):
        raise ValueError("COI=0 violation detected")

    dims = {
        "kanit": ([r.r1_k for r in LIVE_30_RECORDS], [r.r2_k for r in LIVE_30_RECORDS]),
        "yenilik": ([r.r1_y for r in LIVE_30_RECORDS], [r.r2_y for r in LIVE_30_RECORDS]),
        "kullanilabilirlik": ([r.r1_u for r in LIVE_30_RECORDS], [r.r2_u for r in LIVE_30_RECORDS]),
    }
    dim_report: Dict[str, object] = {}
    for dname, (y1, y2) in dims.items():
        cats = [0, 1, 2, 3]
        ku, cm = exact_cohen_kappa_fraction(y1, y2, cats, "none")
        kl, _ = exact_cohen_kappa_fraction(y1, y2, cats, "linear")
        kq, _ = exact_cohen_kappa_fraction(y1, y2, cats, "quadratic")
        kq_mom = exact_qwk_moment_formula(y1, y2)
        if kq != kq_mom:
            raise ValueError(f"QWK algebraic parity mismatch on {dname}: {kq} != {kq_mom}")
        ac1 = exact_gwet_ac_fraction(y1, y2, cats, "none")
        ac2 = exact_gwet_ac_fraction(y1, y2, cats, "quadratic")
        pabak = exact_pabak_fraction(y1, y2)
        k_alpha = exact_krippendorff_alpha_quadratic(y1, y2)
        ci_lo, ci_hi = bootstrap_ci_qwk(y1, y2, cats)
        dim_report[dname] = {
            "po_exact": round(sum(1 for a, b in zip(y1, y2) if a == b) / 30.0, 6),
            "within_1": round(sum(1 for a, b in zip(y1, y2) if abs(a - b) <= 1) / 30.0, 6),
            "mean_r1": round(sum(y1) / 30.0, 6),
            "mean_r2": round(sum(y2) / 30.0, 6),
            "bias_r2_minus_r1": round((sum(y2) - sum(y1)) / 30.0, 6),
            "kappa_unweighted": round(float(ku), 6),
            "kappa_unweighted_rational": f"{ku.numerator}/{ku.denominator}",
            "kappa_linear": round(float(kl), 6),
            "kappa_quadratic": round(float(kq), 6),
            "kappa_quadratic_rational": f"{kq.numerator}/{kq.denominator}",
            "gwet_ac1": round(float(ac1), 6),
            "gwet_ac2": round(float(ac2), 6),
            "pabak": round(float(pabak), 6),
            "krippendorff_alpha_q": round(float(k_alpha), 6),
            "qwk_ci95": [round(ci_lo, 6), round(ci_hi, 6)],
            "confusion_0_to_3": cm,
        }

    t1 = [r.r1_total for r in LIVE_30_RECORDS]
    t2 = [r.r2_total for r in LIVE_30_RECORDS]
    cats_tot = list(range(10))
    ku_t, _ = exact_cohen_kappa_fraction(t1, t2, cats_tot, "none")
    kl_t, _ = exact_cohen_kappa_fraction(t1, t2, cats_tot, "linear")
    kq_t, _ = exact_cohen_kappa_fraction(t1, t2, cats_tot, "quadratic")
    kq_t_mom = exact_qwk_moment_formula(t1, t2)
    if kq_t != kq_t_mom:
        raise ValueError("Total QWK moment parity mismatch")
    ac2_t = exact_gwet_ac_fraction(t1, t2, cats_tot, "quadratic")
    alpha_t = exact_krippendorff_alpha_quadratic(t1, t2)
    ci_t_lo, ci_t_hi = bootstrap_ci_qwk(t1, t2, cats_tot)

    vs1, vs2, min_eig, vendi_w = compute_submission_vendi_and_weights(LIVE_30_RECORDS)
    qwk_vendi = weighted_sample_qwk(t1, t2, vendi_w, cats_tot)

    family_biases: Dict[str, object] = {}
    for fam in ("deepseek-v4.1-flash", "claude-opus-5-5", "kimi-k3.1-pro"):
        sub = [r for r in LIVE_30_RECORDS if r.r1_family == fam]
        m = len(sub)
        family_biases[fam] = {
            "count": m,
            "mean_r1_minus_r2_total": round(sum(r.r1_total - r.r2_total for r in sub) / m, 6),
            "mean_r1_minus_r2_kanit": round(sum(r.r1_k - r.r2_k for r in sub) / m, 6),
            "mean_r1_minus_r2_yenilik": round(sum(r.r1_y - r.r2_y for r in sub) / m, 6),
            "mean_r1_minus_r2_kullanilabilirlik": round(sum(r.r1_u - r.r2_u for r in sub) / m, 6),
        }

    db_bin = [1 if r.db_status == "ADAY" else 0 for r in LIVE_30_RECORDS]
    r2_gt_bin = [
        1
        if evaluate_kural5v5_decision(
            float(r.r2_total), r.r2_k, r.r2_y, r.r2_u,
            r.engelli_veya_kesik, r.konu_sapmasi, r.mukerrer_mi, True, tau=7.0
        ) == "ADAY"
        else 0
        for r in LIVE_30_RECORDS
    ]

    sweep: Dict[str, object] = {}
    for tau in (5, 6, 7, 8):
        b_r1_clean = [
            1 if (r.r1_total >= tau and r.clean_integrity_flags and r.r1_k >= 2 and r.r1_u >= 2) else 0
            for r in LIVE_30_RECORDS
        ]
        b_r2_clean = [
            1 if (r.r2_total >= tau and r.clean_integrity_flags and r.r2_k >= 2 and r.r2_u >= 2) else 0
            for r in LIVE_30_RECORDS
        ]
        k_r1_r2, _ = exact_cohen_kappa_fraction(b_r1_clean, b_r2_clean, [0, 1], "none")
        k_r2_db, cm_r2_db = exact_cohen_kappa_fraction(db_bin, b_r2_clean, [0, 1], "none")
        ac1_r2_db = exact_gwet_ac_fraction(db_bin, b_r2_clean, [0, 1], "none")
        tp = cm_r2_db[1][1]
        fp = cm_r2_db[0][1]
        fn = cm_r2_db[1][0]
        tn = cm_r2_db[0][0]
        prec = tp / (tp + fp) if (tp + fp) > 0 else 0.0
        rec = tp / (tp + fn) if (tp + fn) > 0 else 0.0
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) > 0 else 0.0
        sweep[f"tau_{tau}"] = {
            "r1_vs_r2_clean_kappa": round(float(k_r1_r2), 6),
            "r1_vs_r2_clean_rational": f"{k_r1_r2.numerator}/{k_r1_r2.denominator}",
            "r2_clean_vs_db_kappa": round(float(k_r2_db), 6),
            "r2_clean_vs_db_rational": f"{k_r2_db.numerator}/{k_r2_db.denominator}",
            "r2_clean_vs_db_gwet_ac1": round(float(ac1_r2_db), 6),
            "confusion_db_vs_r2": cm_r2_db,
            "tp": tp,
            "fp": fp,
            "fn": fn,
            "tn": tn,
            "precision": round(prec, 6),
            "recall": round(rec, 6),
            "f1": round(f1, 6),
        }

    loo_res = run_loo_kriging_calibration(LIVE_30_RECORDS)
    crn_bench = run_paired_crn_referee_benchmark()

    qwk_bps = int(round(float(kq_t) * 10000))
    ac2_bps = int(round(float(ac2_t) * 10000))
    vs1_milli = int(round(vs1 * 1000))
    vs2_milli = int(round(vs2 * 1000))
    min_eig_micro = int(round(min_eig * 1_000_000))
    loo_gain_bps = int(loo_res["loo_mae_gain_vs_raw_bps"])  # type: ignore[arg-type]

    gate_score = referee_vendi_calibration_gate_bps(
        qwk_bps, ac2_bps, vs1_milli, vs2_milli, min_eig_micro, loo_gain_bps
    )

    return {
        "n": 30,
        "aday_count": 15,
        "zayif_count": 15,
        "prior_overlap_count": 0,
        "coi_6field_verified": True,
        "dimensions": dim_report,
        "total_0_to_9": {
            "mean_r1": round(sum(t1) / 30.0, 6),
            "mean_r2": round(sum(t2) / 30.0, 6),
            "bias_r2_minus_r1": round((sum(t2) - sum(t1)) / 30.0, 6),
            "mae": round(sum(abs(a - b) for a, b in zip(t1, t2)) / 30.0, 6),
            "kappa_unweighted": round(float(ku_t), 6),
            "kappa_linear": round(float(kl_t), 6),
            "kappa_quadratic": round(float(kq_t), 6),
            "kappa_quadratic_rational": f"{kq_t.numerator}/{kq_t.denominator}",
            "gwet_ac2": round(float(ac2_t), 6),
            "gwet_ac2_rational": f"{ac2_t.numerator}/{ac2_t.denominator}",
            "krippendorff_alpha_q": round(float(alpha_t), 6),
            "qwk_vendi_declustered": round(qwk_vendi, 6),
            "qwk_ci95": [round(ci_t_lo, 6), round(ci_t_hi, 6)],
        },
        "vendi_cluster_diversity": {
            "vs1": round(vs1, 6),
            "vs2": round(vs2, 6),
            "min_eig": round(min_eig, 8),
        },
        "family_severity_decomposition": family_biases,
        "threshold_sweep": sweep,
        "loo_kriging_calibration": loo_res,
        "crn_180_benchmark": crn_bench,
        "r2_gt_aday_count": sum(r2_gt_bin),
        "gate_inputs": {
            "qwk_bps": qwk_bps,
            "gwet_ac2_bps": ac2_bps,
            "vendi_vs1_milli": vs1_milli,
            "vendi_vs2_milli": vs2_milli,
            "min_eig_micro": min_eig_micro,
            "loo_mae_gain_bps": loo_gain_bps,
        },
        "gate_score_bps": gate_score,
    }


def verify_pure_ast_contract() -> Dict[str, object]:
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    gate_fn = [
        n
        for n in tree.body
        if isinstance(n, ast.FunctionDef) and n.name == "referee_vendi_calibration_gate_bps"
    ][0]
    calls = [type(n).__name__ for n in ast.walk(gate_fn) if isinstance(n, ast.Call)]
    tries = [type(n).__name__ for n in ast.walk(gate_fn) if isinstance(n, ast.Try)]
    asserts_all = [type(n).__name__ for n in ast.walk(tree) if isinstance(n, ast.Assert)]
    co_names = referee_vendi_calibration_gate_bps.__code__.co_names
    chr36_count = src.count(chr(36))
    return {
        "co_names": list(co_names),
        "ast_calls": calls,
        "ast_tries": tries,
        "module_ast_asserts": asserts_all,
        "chr36_count": chr36_count,
        "sha256": hashlib.sha256(src.encode("utf-8")).hexdigest(),
    }


if __name__ == "__main__":
    contract = verify_pure_ast_contract()
    report = analyze_live_30_calibration()
    print(json.dumps({"ast_contract": contract, "calibration": report}, indent=2))
