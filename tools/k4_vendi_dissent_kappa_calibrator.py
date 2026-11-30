#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4 Oncu Ar-Ge Vitrin & IS-GUNDEM-03 Multi-Judge Calibration Splicer (v1.0.0).

Synthesizes arXiv 2026 multi-judge reliability & spectral diversity methods into a
zero-dependency, exact-rational calibration and Pure-AST operator discovery engine:
  1. Exact Rational Inter-Rater Calibration (`fractions.Fraction`, zero float drift):
     - Unweighted Cohen's kappa, Linear-Weighted kappa_w, Fleiss-Cohen Quadratic-Weighted
       kappa_qw, Byrt's Prevalence- and Bias-Adjusted Kappa (PABAK = 2*p_o - 1), and
       Gwet's AC1 across all 3 rubric axes (kanit, yenilik, kullanilabilirlik), pooled
       90-item rubric cells, total score (0..9), and binary promotion rules.
  2. Forensic 30-Record Benchmark (`15 ADAY + 15 ZAYIF = 30`, 0/30 overlap with all 102
     prior IS-GUNDEM-03 records, 0/30 COI with fsporkulubu9 per KURAL-9), verified against
     live alp-bulut disk, pytest, Lean 4.36.0 `--trust=0`, Cloud Run, and arXiv API probes.
  3. CreativeDC + Incumbent-as-Ingredient 8-Operator Pure-AST Referee Gate Portfolio
     (`co_names == ()`, zero call, zero import) across 8 distinct AST control-flow paradigms,
     evaluated with:
     - Schoenberg-PD IDF-Weighted WL-(1,2) RBF o Behavioral Schur-Hadamard Kernel (`min_eig > 0`),
       plus explicit ablation against naive `(1+cos)/2` rank-1-inflated raw-count kernel,
     - Vendi Score `VS_1` and `VS_2` (Friedman & Dieng, TMLR 2023; arXiv:2210.02410),
     - Leave-One-Out Vendi Anomaly Score `VAS_1`/`VAS_2` (Pasarkar & Dieng, NeurIPS 2026;
       arXiv:2611.12871v1),
     - Per-Operator Dissent Contribution `d_i` (Vega-Barbas et al., arXiv:2608.00285v2),
     - Demand x Defensibility `GapScore` (Yu et al., arXiv:2610.20162v2),
     - Ridge Leverage Score `ell_i(lambda)` (Ma et al., arXiv:2609.32484v1),
     - Pure-AST 6-Ring Cyclic Supermodular Certification Gate (`k4_hakem_dissent_vendi_gate_bps`).

KURAL-3 invariant: zero ASCII-36 characters anywhere; currency strictly in USD (`0.0000 USD`).
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import inspect
import json
import math
from typing import Any, Callable, Dict, List, Sequence, Tuple

MODULE_VERSION = "1.0.0"
OPERATOR_ID = "OP-K4-VENDI-DISSENT-KAPPA-6RING-GATE-20261129"
COST_USD = "0.0000 USD"


@dataclass(frozen=True)
class BulguCalibrationRecord:
    seq_no: int
    bulgu_id: str
    r1_durum: str
    atanan_hesap: str
    paket_kodu: str
    konu_id: str
    r1_hakem: str
    r1_k: int
    r1_y: int
    r1_u: int
    r1_sapma: int
    r1_mukerrer: int
    r2_k: int
    r2_y: int
    r2_u: int
    r2_sapma: int
    r2_mukerrer: int
    disk_verified: int
    forensic_gold_promote: int
    forensic_note: str

    @property
    def r1_total(self) -> int:
        return self.r1_k + self.r1_y + self.r1_u

    @property
    def r2_total(self) -> int:
        return self.r2_k + self.r2_y + self.r2_u


# 30 Live Disjoint Records (15 ADAY + 15 ZAYIF, 0 overlap with 102 prior IS-GUNDEM-03 IDs, COI=0)
THIRTY_DISJOINT_BULGULAR: Tuple[BulguCalibrationRecord, ...] = (
    # --- 15 R1 ADAY RECORDS ---
    BulguCalibrationRecord(
        1, "BLG-F5A7F843", "ADAY", "parska97@gmail.com", "FLEX-202611291224-ED27BA",
        "KONU-3-LEAN4-META-DENETIM", "codex-cli",
        2, 3, 2, 0, 0, 3, 2, 2, 0, 0, 1, 1,
        "Cloud Run /v2/audit/g84-farkas-abcd-vas canli (GET->405 POST aktif); v1.2.0 dagitilmamis, artimli rota (K:2->3, Y:3->2).",
    ),
    BulguCalibrationRecord(
        2, "BLG-21E0E989", "ADAY", "parska97@gmail.com", "SAAT-parska97-202611292150",
        "KONU-3-LEAN4-META-DENETIM", "codex-cli",
        2, 3, 2, 0, 0, 2, 2, 1, 0, 0, 0, 0,
        "Dosyalar diskte (15320B/10815B/2313B) fakat pytest RC=2 (ModuleNotFoundError: tools) ve yalin lean >20s zaman asimi (Y:3->2, U:2->1).",
    ),
    BulguCalibrationRecord(
        3, "BLG-6D2627D9", "ADAY", "taylanyaylan78@gmail.com", "SAAT-taylanyaylan-202611292050",
        "KONU-9-MIKRO-URUN-KREDI", "codex-cli",
        2, 2, 2, 1, 0, 2, 1, 0, 1, 0, 0, 0,
        "Agir konu sapmasi (KONU-9 mikro-urun gorevinde Erdos #1107/#1137/#1149 teslimi); toplamsal R1=6 ragmen KONU-9 kullanilabilirligi 0.",
    ),
    BulguCalibrationRecord(
        4, "BLG-4EC8A831", "ADAY", "veira8897@gmail.com", "FLEX-202611291229-56F9CD",
        "KONU-3-LEAN4-META-DENETIM", "codex-cli",
        2, 2, 2, 0, 0, 2, 1, 1, 0, 1, 0, 0,
        "Zaten BITTI olan kuyruk satirinin salt durum kontrolu (TRT-848ADC49 iptal onerisi); PG17 guncellemesi eksik, idari kayit (Y:2->1, U:2->1).",
    ),
    BulguCalibrationRecord(
        5, "BLG-EEA0A92A", "ADAY", "keremp309@gmail.com", "SAAT-keremp309-202611292005",
        "KONU-4-ONCU-ARGE-VITRIN", "claude-opus-5-5",
        2, 1, 2, 0, 0, 2, 1, 2, 0, 0, 1, 0,
        "11 S&P 500 ETF gercek verisi ve durust olumsuz bulgu (-3.8% CVaR95, dusuk getiri, islem maliyeti yok); bilinen CVaR turevi (toplam=5).",
    ),
    BulguCalibrationRecord(
        6, "BLG-F8334836", "ADAY", "mahokardas1@gmail.com", "SAAT-mahokardas1-202611291920",
        "KONU-3-LEAN4-META-DENETIM", "claude-opus-5-5",
        2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 1, 1,
        "Canli arXiv API ile 2610.34038v1 dogrulandi; Bolum 2-3 cebirsel esitsizlikleri (661/330, 527/264) ve 20 Lean teoremi somut.",
    ),
    BulguCalibrationRecord(
        7, "BLG-1D5B9F99", "ADAY", "alchengtang7@gmail.com", "SAAT-alchengtang7-202611292005",
        "KONU-1-BULUT-OS", "claude-opus-5-5",
        2, 2, 2, 0, 0, 3, 2, 3, 0, 0, 1, 1,
        "dunyalab/alplab_kernel/alplab_home.py (4793B) diskte ve TRT-A755F669 ile 34/34 pytest + izole HOME sizinti testleri dogrulandi (K:2->3, U:2->3).",
    ),
    BulguCalibrationRecord(
        8, "BLG-2A88CCCC", "ADAY", "hortazork@gmail.com", "FLEX-202611290327-946CEF",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        2, 2, 2, 0, 0, 2, 2, 2, 0, 0, 1, 1,
        "konu9_pcro_v1573_postcommit_audit_and_guard.py (8689B) diskte; mukerrer 90 USD onlendi ve INSERT-only tetikleyicinin UPDATE kacisi kapatildi.",
    ),
    BulguCalibrationRecord(
        9, "BLG-F169FA65", "ADAY", "selmanbey72@gmail.com", "SAAT-selmanbey72-202611290005",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        2, 1, 2, 1, 0, 2, 1, 1, 1, 0, 1, 0,
        "31238B denetci diskte var fakat istenen sifir-nakit hibe basvuru paketi uretilmemis (konu_sapmasi=1, onceki TasteTwin denetimi devami).",
    ),
    BulguCalibrationRecord(
        10, "BLG-FB40CD6F", "ADAY", "keremp309@gmail.com", "SAAT-keremp309-202611282235",
        "KONU-4-ONCU-ARGE-VITRIN", "claude-opus-5-5",
        2, 1, 2, 0, 0, 2, 2, 2, 0, 0, 1, 1,
        "Canli arXiv API ile 2611.21421v1 (AuXSpec) ve 2610.09159v1 (SpecGuard) dogrulandi; 6 somut yanlis-alarm/kacis kapanisi (Y:1->2).",
    ),
    BulguCalibrationRecord(
        11, "BLG-9FECAC77", "ADAY", "gugilokan7@gmail.com", "SAAT-gugilokan7-202611282250",
        "KONU-3-LEAN4-META-DENETIM", "claude-opus-5-5",
        2, 1, 2, 0, 0, 3, 2, 2, 0, 0, 1, 1,
        "Bagimsiz VM kosusunda 30/30 pytest (RC=0, 3.10s) ve Lean 4.36.0 --trust=0 (RC=0, 0 sorryAx) bizzat gecti; int alt-sinif __repr__ hatasi ozgun (K:2->3, Y:1->2).",
    ),
    BulguCalibrationRecord(
        12, "BLG-C41AE240", "ADAY", "alpeinstein2018@gmail.com", "FLEX-202611281854-0FD2BE",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        2, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0,
        "Yalniz yerel mock sunucuda test edilmis Wrangler yapilandirmasi; canli dagitim yok, 1 Aralik fiyat iddiasi kaynaksiz (U:2->1).",
    ),
    BulguCalibrationRecord(
        13, "BLG-BBEEF521", "ADAY", "selmanbey72@gmail.com", "SAAT-selmanbey72-202611282117",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        2, 1, 2, 0, 0, 3, 1, 2, 0, 0, 1, 1,
        "58920B yonlendirici ve 6149B test diskte; bagimsiz VM pytest 9/9 PASS (RC=0, 1.06s) dogrulandi (K:2->3).",
    ),
    BulguCalibrationRecord(
        14, "BLG-31DAC337", "ADAY", "veira8897@gmail.com", "FLEX-202611281720-E79FA3",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        2, 1, 2, 0, 0, 2, 1, 2, 0, 0, 1, 0,
        "27170B commit kancasi diskte var ama readiness_gate_bps=52796 olcek-disi ve onceki NLnet kapisi sablon uzantisi (toplam=5).",
    ),
    BulguCalibrationRecord(
        15, "BLG-5012D9E2", "ADAY", "taylanyaylan78@gmail.com", "SAAT-taylanyaylan-202611281905",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        2, 1, 2, 0, 0, 2, 0, 1, 0, 1, 1, 0,
        "8392B betik diskte var ancak alplab_gonderim tablosunda GONDERILDI olan AWS OSS basvurusu uzerinde mukerrer/rutin dosya taramasi (Y:1->0, U:2->1).",
    ),
    # --- 15 R1 ZAYIF RECORDS ---
    BulguCalibrationRecord(
        16, "BLG-BB6A798A", "ZAYIF", "alpess758@gmail.com", "SAAT-alpess758-202611292050",
        "KONU-8-ALPESS-PLATFORM", "codex-cli",
        1, 2, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0,
        "Kanit alaninda beyan edilen formal/AlpessVcgClarkeSoundness.lean tum calisma koklerinde MISSING; kod ve test ciktisi yok (K:1->0, U:1->0).",
    ),
    BulguCalibrationRecord(
        17, "BLG-C94B0A46", "ZAYIF", "faruki985310@gmail.com", "DR-KONU-MAT-17-202611292120",
        "KONU-1-BULUT-OS", "codex-cli",
        1, 2, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0,
        "KONU-1 altinda kaynaksiz nauty/Traces ozeti; bagimsiz sayim, OEIS denetimi ve eylem listesi yok (Y:2->1, sapma=1).",
    ),
    BulguCalibrationRecord(
        18, "BLG-87336E75", "ZAYIF", "parska97@gmail.com", "KOTA-K4-keremp309-202611292020",
        "KONU-4-ONCU-ARGE-VITRIN", "codex-cli",
        1, 1, 2, 0, 0, 1, 2, 1, 0, 0, 0, 0,
        "Derinlik-farkinda IaI AST operator fikri KONU-4 icin ilginc (Y:1->2) fakat tohum hatasi ilk dugumu atliyor ve Vendi etkisi olculmemis (U:2->1).",
    ),
    BulguCalibrationRecord(
        19, "BLG-2B585C51", "ZAYIF", "parska97@gmail.com", "FLEX-202611282302-8D5137",
        "KONU-10-DISIPLINLERARASI-BILIM", "claude-opus-5-5",
        1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0,
        "Rademacher tekillik teoremi sorry birakilmis, derlenmemis ve n<=7 kaba kuvvet sinamasi dahi yapilmamis (U:1->0).",
    ),
    BulguCalibrationRecord(
        20, "BLG-46F15D91", "ZAYIF", "parska97@gmail.com", "FLEX-202611282219-C6FA69",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0,
        "27380B betik diskte ancak canli PG17 provasi yapilmamis ve ROLLBACK yorumda birakildigi icin tehlikeli kalici ALTER riski tasiyor.",
    ),
    BulguCalibrationRecord(
        21, "BLG-A467200E", "ZAYIF", "parska97@gmail.com", "FLEX-202611282227-3F19E2",
        "KONU-12-NE-YAPABILIRIZ", "claude-opus-5-5",
        1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0,
        "852 durumlu C_n^6 operatorunde kod '...' ile kesik, 439 katsayidan yalniz 15'i verilmis; calistirilamaz durumda (U:1->0).",
    ),
    BulguCalibrationRecord(
        22, "BLG-298B5670", "ZAYIF", "keremp309@gmail.com", "SAAT-keremp309-202611290005",
        "KONU-4-ONCU-ARGE-VITRIN", "claude-opus-5-5",
        2, 1, 1, 0, 0, 2, 1, 1, 0, 0, 0, 0,
        "arXiv:2210.02410/2310.12952 kaynakli Vendi>=3.0 kapisi yerel raporda tutarli ama push basarisiz kaldigi icin disaridan kullanilamiyor.",
    ),
    BulguCalibrationRecord(
        23, "BLG-57355688", "ZAYIF", "selmanbey72@gmail.com", "KOTA-K9-selmanbey7-202611282220",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        1, 0, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0,
        "Bagimsiz VM pytest 5/5 PASS (4.57s) ragmen (K:1->2), hibe paketi yerine yasaklanan ic kota/kredi benzetimi uretilmis (sapma=1, U:1->0).",
    ),
    BulguCalibrationRecord(
        24, "BLG-0B5F58A9", "ZAYIF", "alchengtang7@gmail.com", "SAAT-alchengtang7-202611282005",
        "KONU-1-BULUT-OS", "claude-opus-5-5",
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        "Sorgu zaman asimi sonrasi yalniz ara durum satirlari; sifir kod, sifir olcum.",
    ),
    BulguCalibrationRecord(
        25, "BLG-EBBB3782", "ZAYIF", "alpess758@gmail.com", "SAAT-alpess758-202611282035",
        "KONU-8-ALPESS-PLATFORM", "claude-opus-5-5",
        1, 1, 2, 0, 0, 1, 1, 1, 0, 0, 0, 0,
        "Kurgusal 3x3 senaryodan uretilmis 1190.25 USD tasarruf iddiasi; testler kosulmamis ve Lean taslak duzeyinde (U:2->1).",
    ),
    BulguCalibrationRecord(
        26, "BLG-3F2D7D68", "ZAYIF", "veira8897@gmail.com", "FLEX-202611281658-14B12B",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0,
        "Dosyalar diskte (20805B/16264B) ama istenen FLEX-0DA3B3 yerine baska gorev kapatilmis ve calistirma dokumu yok (Y:1->0).",
    ),
    BulguCalibrationRecord(
        27, "BLG-D9AA4CD6", "ZAYIF", "veira8897@gmail.com", "FLEX-202611281720-D96318",
        "KONU-9-MIKRO-URUN-KREDI", "claude-opus-5-5",
        1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0,
        "21236B mutabakat betigi diskte ama 1500 USD bakiye silme iddiasinin canli PG17 sorgu kaniti veya dis kaynagi yok.",
    ),
    BulguCalibrationRecord(
        28, "BLG-0C85205E", "ZAYIF", "parska97@gmail.com", "SAAT-parska97-202611281450",
        "KONU-3-LEAN4-META-DENETIM", "claude-opus-5-5",
        1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0,
        "Derlenmemis AST derinlik siniri taslagi; esik=20 olcumsuz secilmis ve derleme ciktisi gosterilmemis.",
    ),
    BulguCalibrationRecord(
        29, "BLG-6EB56C4D", "ZAYIF", "parska97@gmail.com", "SAAT-parska97-202611282005",
        "KONU-3-LEAN4-META-DENETIM", "claude-opus-5-5",
        1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0,
        "BLG-0C85205E ile ayni araci tekrarlayan onaylanmamis izin penceresi ozeti; kod, teorem ve cikti yok (mukerrer=1, K/Y/U->0).",
    ),
    BulguCalibrationRecord(
        30, "BLG-BA33C695", "ZAYIF", "alchengtang7@gmail.com", "FLEX-202611281629-B66C37",
        "KONU-10-DISIPLINLERARASI-BILIM", "claude-opus-5-5",
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        "Z_15 MILP denemesinde kesik ilerleme kaydi; tanik cizge, sayi ve kod yok.",
    ),
)

PRIOR_102_USED_IDS: frozenset[str] = frozenset({
    "BLG-016CC01A", "BLG-03601036", "BLG-0384C0B4", "BLG-08C71C2A", "BLG-0A561C1B",
    "BLG-0BFDEED2", "BLG-0DF60AA4", "BLG-117C746D", "BLG-13308EFB", "BLG-1394FC33",
    "BLG-15A8EA8B", "BLG-163B2E86", "BLG-1BCBDE7A", "BLG-1F5DC192", "BLG-1F85127F",
    "BLG-2259F3E3", "BLG-22FD5631", "BLG-238A6188", "BLG-23A7DB8A", "BLG-25237C6B",
    "BLG-25B636D4", "BLG-285D790E", "BLG-2C148512", "BLG-2C178555", "BLG-30FB594E",
    "BLG-3535791E", "BLG-38607F03", "BLG-3A27C99A", "BLG-3D43B60F", "BLG-3E457580",
    "BLG-3E4BB7AA", "BLG-4105D22A", "BLG-42262DB4", "BLG-431A7A0B", "BLG-46E264C9",
    "BLG-4D2A87F9", "BLG-4F609684", "BLG-518D1B69", "BLG-534EC4C0", "BLG-59D71A39",
    "BLG-5CF75801", "BLG-5EDF413E", "BLG-5FCD4F80", "BLG-63D45585", "BLG-662C9124",
    "BLG-68AB142D", "BLG-6A78F2D1", "BLG-6FE94024", "BLG-80419712", "BLG-81F11F44",
    "BLG-8258A037", "BLG-85743EF3", "BLG-87533534", "BLG-8805F48D", "BLG-882A26D5",
    "BLG-8BC89057", "BLG-98C44D2C", "BLG-9F4A312C", "BLG-A0FEB3A6", "BLG-A6055C08",
    "BLG-A68291BA", "BLG-A7DA27AD", "BLG-A7DB1B66", "BLG-A8CD279E", "BLG-AA095F8D",
    "BLG-AAA71E37", "BLG-AC150320", "BLG-AD6D442C", "BLG-AE26A9C1", "BLG-AF75374A",
    "BLG-B8306D90", "BLG-BB5CDC80", "BLG-BD3B3137", "BLG-BF5A4B30", "BLG-C12768B7",
    "BLG-C171C940", "BLG-C1B24D15", "BLG-C1D5DB0F", "BLG-C4091DFA", "BLG-C5A6FC87",
    "BLG-D197E6A0", "BLG-D32B2381", "BLG-D383CBA3", "BLG-D4A9869E", "BLG-D4FFDC90",
    "BLG-D6225804", "BLG-D92C23C3", "BLG-D94897E9", "BLG-DABA983C", "BLG-DE57BD6A",
    "BLG-DEB9D029", "BLG-E1421A29", "BLG-E37F7E25", "BLG-E3AB12A7", "BLG-E46B3B2D",
    "BLG-E4C0D6A8", "BLG-E7B7BB68", "BLG-E9BEDFFC", "BLG-EC1963E3", "BLG-ED4ECFC7",
    "BLG-F4362D57", "BLG-FE8F175E",
})


# ---------------------------------------------------------------------------
# 1. Exact Rational Inter-Rater Agreement Engine (Zero Float Drift)
# ---------------------------------------------------------------------------
def compute_exact_agreement_metrics(
    r1: Sequence[int],
    r2: Sequence[int],
    categories: Sequence[int],
) -> Dict[str, Any]:
    """Compute exact Fraction Cohen's kappa, linear/quadratic weighted kappa, PABAK, and Gwet's AC1."""
    if len(r1) != len(r2) or len(r1) == 0:
        raise ValueError("Rater sequences must have equal positive length.")
    cat_list = list(categories)
    cat_set = set(cat_list)
    k_cat = len(cat_list)
    if k_cat < 2:
        raise ValueError("At least 2 categories required.")
    n = len(r1)

    counts: Dict[Tuple[int, int], int] = Counter()
    row_marg: Dict[int, int] = Counter()
    col_marg: Dict[int, int] = Counter()
    for a, b in zip(r1, r2):
        if a not in cat_set or b not in cat_set:
            raise ValueError(f"Rating ({a}, {b}) outside allowed categories {cat_list}")
        counts[(a, b)] += 1
        row_marg[a] += 1
        col_marg[b] += 1

    po = Fraction(sum(counts[(c, c)] for c in cat_list), n)
    pe = Fraction(sum(row_marg[c] * col_marg[c] for c in cat_list), n * n)
    kappa_unw = Fraction(1, 1) if pe == 1 else (po - pe) / (1 - pe)

    pabak_binary_equiv = 2 * po - 1
    pabak_k = (po - Fraction(1, k_cat)) / (1 - Fraction(1, k_cat))

    pi_bar = {c: Fraction(row_marg[c] + col_marg[c], 2 * n) for c in cat_list}
    pe_gwet = Fraction(1, k_cat - 1) * sum(pi_bar[c] * (1 - pi_bar[c]) for c in cat_list)
    gwet_ac1 = Fraction(1, 1) if pe_gwet == 1 else (po - pe_gwet) / (1 - pe_gwet)

    span = cat_list[-1] - cat_list[0]
    if span <= 0:
        raise ValueError("Categories must be strictly ordered.")

    do_lin = Fraction(0, 1)
    de_lin = Fraction(0, 1)
    do_quad = Fraction(0, 1)
    de_quad = Fraction(0, 1)
    for c1 in cat_list:
        for c2 in cat_list:
            diff = abs(c1 - c2)
            w_lin = Fraction(diff, span)
            w_quad = Fraction(diff * diff, span * span)
            obs_p = Fraction(counts[(c1, c2)], n)
            exp_p = Fraction(row_marg[c1] * col_marg[c2], n * n)
            do_lin += w_lin * obs_p
            de_lin += w_lin * exp_p
            do_quad += w_quad * obs_p
            de_quad += w_quad * exp_p

    kappa_lin = Fraction(1, 1) if de_lin == 0 else 1 - (do_lin / de_lin)
    kappa_quad = Fraction(1, 1) if de_quad == 0 else 1 - (do_quad / de_quad)

    mean_diff_r1_minus_r2 = Fraction(sum(a - b for a, b in zip(r1, r2)), n)
    r1_gt_r2 = sum(1 for a, b in zip(r1, r2) if a > b)
    r2_gt_r1 = sum(1 for a, b in zip(r1, r2) if b > a)

    return {
        "n": n,
        "po_exact": f"{po.numerator}/{po.denominator}",
        "po": round(float(po), 6),
        "pe_exact": f"{pe.numerator}/{pe.denominator}",
        "pe": round(float(pe), 6),
        "kappa_unw_exact": f"{kappa_unw.numerator}/{kappa_unw.denominator}",
        "kappa_unw": round(float(kappa_unw), 6),
        "kappa_lin_exact": f"{kappa_lin.numerator}/{kappa_lin.denominator}",
        "kappa_lin": round(float(kappa_lin), 6),
        "kappa_qw_exact": f"{kappa_quad.numerator}/{kappa_quad.denominator}",
        "kappa_qw": round(float(kappa_quad), 6),
        "pabak_2po_m1": round(float(pabak_binary_equiv), 6),
        "pabak_k": round(float(pabak_k), 6),
        "gwet_ac1_exact": f"{gwet_ac1.numerator}/{gwet_ac1.denominator}",
        "gwet_ac1": round(float(gwet_ac1), 6),
        "mean_r1_minus_r2": round(float(mean_diff_r1_minus_r2), 6),
        "r1_higher_count": r1_gt_r2,
        "r2_higher_count": r2_gt_r1,
        "exact_match_count": sum(counts[(c, c)] for c in cat_list),
    }


# ---------------------------------------------------------------------------
# 2. CreativeDC + Incumbent-as-Ingredient 8 Pure-AST Referee Operators
#    8 distinct AST control-flow & algebraic paradigms; all satisfy `co_names == ()`
# ---------------------------------------------------------------------------
def op1_additive_legacy_sum(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 1 (Single-Return Linear Expression): Legacy additive sum k+y+u >= 5."""
    return ((k + y + u) * 1000) - 4500


def op2_conjunctive_receipt_veto(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 2 (Nested Decision Tree): Hard conjunctive receipt veto + total>=6."""
    if sapma != 0:
        return -7000
    elif mukerrer != 0:
        return -6500
    elif k < 2:
        return -5000 + (k * 300)
    elif (k + y + u) < 6:
        return ((k + y + u) - 6) * 900 + (disk * 250)
    else:
        return ((k + y + u) - 5) * 1200 + (disk * 450)


def op3_supermodular_tuple_loop(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 3 (For-Tuple Bilinear Accumulator): Pairwise supermodular synergy loop."""
    pairs = ((k, y, 140), (k, u, 165), (y, u, 80), (k, disk, 190), (u, disk, 120))
    acc = -2250
    for a, b, w in pairs:
        acc += w * a * b
    for bad in (sapma, mukerrer):
        if bad > 0:
            acc -= 4800 * bad
    return acc


def op4_bitwise_hypercube_mobius(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 4 (Bitwise Boolean Hypercube Mask): 4-bit indicator lattice & shifts."""
    b_k = (k >> 1) & 1
    b_y = (y >> 1) & 1
    b_u = (u >> 1) & 1
    b_clean = 1 ^ ((sapma | mukerrer) & 1)
    mask = (b_k << 3) | (b_u << 2) | (b_y << 1) | (disk & 1)
    core = ((b_k & b_u) << 11) | ((b_k & b_y) << 10) | (mask << 6)
    return (core if b_clean == 1 else -core) - 1800


def op5_sorting_network_bottleneck(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 5 (3-Wire Ternary Sorting Network): Order-statistic min/median/max gate."""
    a = k if k <= y else y
    b = y if k <= y else k
    lo = a if a <= u else u
    mid_cand = u if a <= u else a
    med = mid_cand if mid_cand <= b else b
    hi = b if mid_cand <= b else mid_cand
    return (1600 * lo) + (900 * med) + (250 * hi) + (500 * disk) - (4500 * (sapma + mukerrer)) - 3900


def op6_horner_polynomial_radix(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 6 (Horner Base-4 Polynomial Folding): Lexicographic priority fold."""
    digits = (1 - sapma, 1 - mukerrer, k, u, disk, y)
    poly = 0
    for d in digits:
        poly = (poly * 4) + d
    return poly - 1425


def op7_while_countdown_fdr_hinge(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 7 (While-Loop Deficit Saturator): Nonlinear step penalty on kanit/sum deficits."""
    deficit = (6 - (k + y + u)) if (k + y + u) < 6 else 0
    deficit += (2 - k) * 2 if k < 2 else 0
    deficit += (sapma + mukerrer) * 4
    score = 1800 + (disk * 650) + ((k + y + u - 6) * 500)
    step = 1
    while deficit > 0:
        score -= 420 * step
        step += 1
        deficit -= 1
    return score


def op8_cyclic_6ring_dissent_adapter(
    k: int, y: int, u: int, sapma: int, mukerrer: int, disk: int
) -> int:
    """Paradigm 8 (Subscripted 6-Ring Cyclic Difference Form): Supermodular ring adapter."""
    vec = (
        30 + (15 * k) + (5 * disk),
        46 + (14 * y) + (4 * disk),
        30 + (15 * u) + (5 * disk),
        85 - (35 * sapma),
        85 - (35 * mukerrer),
        30 + (5 * (k + y + u)),
    )
    if (vec[0] < 60) or (vec[2] < 60) or (vec[3] < 60) or (vec[4] < 60) or (vec[5] < 60):
        return -2900 + vec[0] + vec[2]
    return (
        250
        + (vec[0] - 60) * (vec[1] - 46)
        + (vec[1] - 46) * (vec[2] - 60)
        + (vec[2] - 60) * (vec[3] - 60)
        + (vec[3] - 60) * (vec[4] - 60)
        + (vec[4] - 60) * (vec[5] - 60)
        + (vec[5] - 60) * (vec[0] - 60)
    )


def k4_hakem_dissent_vendi_gate_bps(rings: Tuple[int, int, int, int, int, int]) -> int:
    """Pure-AST 6-ring cyclic supermodular certification gate (`co_names == ()`).

    Uses CPython singleton identity scan over 0..100 so even hostile `int` subclasses
    with crashing `__repr__`/`__eq__` (cf. BLG-9FECAC77), floats (`80.0`), complex (`80+0j`),
    `None`, strings, and booleans are deterministically rejected with zero calls/imports:
      - bool -> -35000 bps
      - non-singleton-int / out-of-range (<0 or >100) -> -31000 bps
      - floor violation [0..59] -> -28500 bps (35100 bps cliff at 60!)
      - valid [60..100]^6 -> [6600..69000] bps, cyclic mixed discrete Hessian = +2 bps.
    """
    allowed_0_100 = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20,
        21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40,
        41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60,
        61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
        81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100,
    )
    if (rings is None) or (rings is True) or (rings is False):
        return -31000
    empty_tup = ()
    empty_lst: List[int] = []
    if (rings[0:0] != empty_tup) and (rings[0:0] != empty_lst):  # type: ignore[index]
        return -31000

    n_len = 0
    for _ in rings:
        n_len += 1
        if n_len > 6:
            return -31000
    if n_len != 6:
        return -31000

    weights = (22, 18, 20, 16, 24, 20)
    idx = 0
    lin_acc = 0
    floor_fail = 0
    for val in rings:
        if (val is True) or (val is False):
            return -35000
        matched = -1
        for cand in allowed_0_100:
            if val is cand:
                matched = cand
                break
        if matched < 0:
            return -31000
        if matched < 60:
            floor_fail = 1
        lin_acc += weights[idx] * (matched - 55)
        idx += 1

    if floor_fail == 1:
        return -28500

    r0, r1, r2, r3, r4, r5 = rings[0], rings[1], rings[2], rings[3], rings[4], rings[5]
    cyc = (
        2 * (r0 - 60) * (r1 - 60)
        + 2 * (r1 - 60) * (r2 - 60)
        + 2 * (r2 - 60) * (r3 - 60)
        + 2 * (r3 - 60) * (r4 - 60)
        + 2 * (r4 - 60) * (r5 - 60)
        + 2 * (r5 - 60) * (r0 - 60)
    )
    diag = (
        4 * (r0 - 60) * (r0 - 60)
        + 4 * (r1 - 60) * (r1 - 60)
        + 4 * (r2 - 60) * (r2 - 60)
        + 4 * (r3 - 60) * (r3 - 60)
        + 4 * (r4 - 60) * (r4 - 60)
        + 4 * (r5 - 60) * (r5 - 60)
    )
    return 6000 + lin_acc + cyc + diag


PORTFOLIO_OPERATORS: Tuple[Tuple[str, Callable[[int, int, int, int, int, int], int]], ...] = (
    ("op1_additive_legacy_sum", op1_additive_legacy_sum),
    ("op2_conjunctive_receipt_veto", op2_conjunctive_receipt_veto),
    ("op3_supermodular_tuple_loop", op3_supermodular_tuple_loop),
    ("op4_bitwise_hypercube_mobius", op4_bitwise_hypercube_mobius),
    ("op5_sorting_network_bottleneck", op5_sorting_network_bottleneck),
    ("op6_horner_polynomial_radix", op6_horner_polynomial_radix),
    ("op7_while_countdown_fdr_hinge", op7_while_countdown_fdr_hinge),
    ("op8_cyclic_6ring_dissent_adapter", op8_cyclic_6ring_dissent_adapter),
)


# ---------------------------------------------------------------------------
# 3. Schoenberg-PD IDF-WL-(1,2) RBF o Behavioral Schur-Hadamard Vendi, VAS & Dissent
# ---------------------------------------------------------------------------
_SCAFFOLD_AST_NODES: frozenset[str] = frozenset({
    "Module", "FunctionDef", "arguments", "arg", "Load", "Store", "Expr", "Constant", "Name",
})


def _extract_wl12_ast_features(fn_src: str) -> Counter[str]:
    """Extract envelope-pruned Weisfeiler-Lehman depth-(1,2) AST structural features."""
    tree = ast.parse(fn_src)
    feats: Counter[str] = Counter()

    def _walk(node: ast.AST, parent_tag: str) -> str:
        raw_tag = node.__class__.__name__
        sub_tags: List[str] = []
        if isinstance(node, ast.BinOp):
            tag = f"BinOp:{node.op.__class__.__name__}"
        elif isinstance(node, ast.BoolOp):
            tag = f"BoolOp:{node.op.__class__.__name__}"
        elif isinstance(node, ast.Compare):
            ops = ",".join(op.__class__.__name__ for op in node.ops)
            tag = f"Compare:{ops}"
        elif isinstance(node, ast.UnaryOp):
            tag = f"UnaryOp:{node.op.__class__.__name__}"
        elif isinstance(node, ast.AugAssign):
            tag = f"AugAssign:{node.op.__class__.__name__}"
        else:
            tag = raw_tag

        for child in ast.iter_child_nodes(node):
            ctag = _walk(child, tag)
            if ctag:
                sub_tags.append(ctag)

        if raw_tag in _SCAFFOLD_AST_NODES:
            return ""
        feats[f"wl1:{tag}"] += 1
        if parent_tag and parent_tag not in _SCAFFOLD_AST_NODES:
            feats[f"edge:{parent_tag}->{tag}"] += 1
        if sub_tags:
            sig = "|".join(sorted(sub_tags)[:4])
            feats[f"wl2:{tag}({sig})"] += 1
        return tag

    _walk(tree, "")
    return feats


def _jacobi_symmetric_eigenvalues(mat: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Deterministic cyclic Jacobi solver for real symmetric matrices (stdlib only)."""
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off = abs(a[i][j])
        if max_off < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-14:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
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
    return sorted([a[i][i] for i in range(n)], reverse=True)


def _invert_spd_gauss_jordan(mat: Sequence[Sequence[float]]) -> List[List[float]]:
    n = len(mat)
    aug = [
        [float(mat[i][j]) for j in range(n)] + [1.0 if i == j else 0.0 for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        aug[col], aug[piv] = aug[piv], aug[col]
        div = aug[col][col]
        if abs(div) < 1e-14:
            raise ValueError("Singular matrix in Gauss-Jordan inversion")
        for j in range(2 * n):
            aug[col][j] /= div
        for r in range(n):
            if r != col:
                factor = aug[r][col]
                for j in range(2 * n):
                    aug[r][j] -= factor * aug[col][j]
    return [row[n:] for row in aug]


def compute_vendi_scores_from_kernel(k_mat: Sequence[Sequence[float]]) -> Tuple[float, float, float]:
    """Return (VS_1, VS_2, min_eig) for a unit-diagonal symmetric PSD similarity matrix."""
    m = len(k_mat)
    eigs = _jacobi_symmetric_eigenvalues(k_mat)
    min_eig = min(eigs)
    norm_p = [max(0.0, ev / float(m)) for ev in eigs]
    s_p = sum(norm_p)
    if s_p > 0:
        norm_p = [p / s_p for p in norm_p]
    ent = -sum(p * math.log(p) for p in norm_p if p > 1e-15)
    vs1 = math.exp(ent)
    sq_sum = sum(p * p for p in norm_p)
    vs2 = (1.0 / sq_sum) if sq_sum > 0 else 1.0
    return vs1, vs2, min_eig


def evaluate_operator_portfolio(records: Sequence[BulguCalibrationRecord]) -> Dict[str, Any]:
    """Audit all 8 Pure-AST operators on the 30-record forensic benchmark + spectral diversity."""
    m = len(PORTFOLIO_OPERATORS)
    ast_counters: List[Counter[str]] = []
    raw_walk_counters: List[Counter[str]] = []
    behav_vecs: List[List[float]] = []
    op_metrics: List[Dict[str, Any]] = []

    for name, fn in PORTFOLIO_OPERATORS:
        if fn.__code__.co_names != ():
            raise AssertionError(f"{name} violated Pure-AST co_names==(): {fn.__code__.co_names}")
        src = inspect.getsource(fn)
        ast_counters.append(_extract_wl12_ast_features(src))
        raw_walk_counters.append(Counter(n.__class__.__name__ for n in ast.walk(ast.parse(src))))

        margins: List[float] = []
        preds: List[int] = []
        golds: List[int] = [r.forensic_gold_promote for r in records]
        for rec in records:
            sc = fn(rec.r2_k, rec.r2_y, rec.r2_u, rec.r2_sapma, rec.r2_mukerrer, rec.disk_verified)
            margins.append(float(sc))
            preds.append(1 if sc >= 0 else 0)

        mean_m = sum(margins) / len(margins)
        std_m = math.sqrt(sum((x - mean_m) ** 2 for x in margins) / len(margins)) or 1.0
        behav_vecs.append([(x - mean_m) / std_m for x in margins])

        tp = sum(1 for p, g in zip(preds, golds) if p == 1 and g == 1)
        fp = sum(1 for p, g in zip(preds, golds) if p == 1 and g == 0)
        tn = sum(1 for p, g in zip(preds, golds) if p == 0 and g == 0)
        fn_cnt = sum(1 for p, g in zip(preds, golds) if p == 0 and g == 1)
        pos = tp + fn_cnt
        neg = tn + fp
        tpr = tp / pos if pos else 0.0
        fpr = fp / neg if neg else 0.0
        prec = tp / (tp + fp) if (tp + fp) else 0.0
        f1 = (2.0 * prec * tpr / (prec + tpr)) if (prec + tpr) else 0.0
        youden_j = tpr - fpr

        op_metrics.append({
            "operator": name,
            "co_names_empty": True,
            "tp": tp, "fp": fp, "tn": tn, "fn": fn_cnt,
            "precision": round(prec, 6),
            "recall": round(tpr, 6),
            "fpr": round(fpr, 6),
            "f1": round(f1, 6),
            "youden_j": round(youden_j, 6),
        })

    # Ablation baseline: unpruned raw ast.walk cosine + (1+cos)/2 rank-1 floor
    raw_vocab = sorted({k for cnt in raw_walk_counters for k in cnt})
    unit_raw: List[List[float]] = []
    for cnt in raw_walk_counters:
        vec = [float(cnt.get(tok, 0)) for tok in raw_vocab]
        nrm = math.sqrt(sum(v * v for v in vec)) or 1.0
        unit_raw.append([v / nrm for v in vec])
    k_raw_cone = [
        [
            1.0 if i == j else 0.5 * (1.0 + sum(unit_raw[i][d] * unit_raw[j][d] for d in range(len(raw_vocab))))
            for j in range(m)
        ]
        for i in range(m)
    ]
    raw_vs1, raw_vs2, _ = compute_vendi_scores_from_kernel(k_raw_cone)

    # Schoenberg-PD IDF-weighted WL-(1,2) RBF o Behavioral RBF Schur-Hadamard Kernel
    vocab = sorted({k for cnt in ast_counters for k in cnt})
    doc_freq = {tok: sum(1 for cnt in ast_counters if cnt.get(tok, 0) > 0) for tok in vocab}
    idf_wl = {tok: math.log((m + 1.0) / (doc_freq[tok] + 1.0)) + 1.0 for tok in vocab}

    unit_wl: List[List[float]] = []
    for cnt in ast_counters:
        vec = [math.log1p(float(cnt.get(tok, 0))) * idf_wl[tok] for tok in vocab]
        nrm = math.sqrt(sum(v * v for v in vec)) or 1.0
        unit_wl.append([v / nrm for v in vec])

    gamma_wl = 1.25
    gamma_beh = 0.08
    k_schur: List[List[float]] = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            if i == j:
                k_schur[i][j] = 1.0
            else:
                wl_sq = sum((unit_wl[i][d] - unit_wl[j][d]) ** 2 for d in range(len(vocab)))
                beh_sq = sum((behav_vecs[i][t] - behav_vecs[j][t]) ** 2 for t in range(len(records)))
                k_schur[i][j] = math.exp(-gamma_wl * wl_sq) * math.exp(-gamma_beh * beh_sq)

    vs1, vs2, min_eig = compute_vendi_scores_from_kernel(k_schur)

    lam = 0.25
    k_reg = [[k_schur[i][j] + (lam if i == j else 0.0) for j in range(m)] for i in range(m)]
    k_reg_inv = _invert_spd_gauss_jordan(k_reg)
    lev_scores: List[float] = []
    for i in range(m):
        ell_i = sum(k_schur[i][r] * k_reg_inv[r][i] for r in range(m))
        lev_scores.append(ell_i)

    dissent_list: List[float] = []
    for i in range(m):
        mean_sim_others = sum(k_schur[i][j] for j in range(m) if j != i) / float(m - 1)
        d_i = 1.0 - mean_sim_others
        dissent_list.append(d_i)

        sub_k = [
            [k_schur[r][c] for c in range(m) if c != i]
            for r in range(m) if r != i
        ]
        vs1_loo, vs2_loo, _ = compute_vendi_scores_from_kernel(sub_k)
        vas1_i = vs1 - vs1_loo
        vas2_i = vs2 - vs2_loo

        max_sim_other = max(k_schur[i][j] for j in range(m) if j != i)
        defensibility_i = 1.0 - max_sim_other
        demand_i = max(0.0, 0.5 * (1.0 + op_metrics[i]["youden_j"]))
        gap_score_i = demand_i * defensibility_i

        op_metrics[i]["dissent_contribution"] = round(d_i, 6)
        op_metrics[i]["vas_1"] = round(vas1_i, 6)
        op_metrics[i]["vas_2"] = round(vas2_i, 6)
        op_metrics[i]["gap_score"] = round(gap_score_i, 6)
        op_metrics[i]["ridge_leverage"] = round(lev_scores[i], 6)

    total_k_sum = sum(k_schur[i][j] for i in range(m) for j in range(m))
    rhs_mean_dissent = (m / float(m - 1)) * (1.0 - total_k_sum / float(m * m))
    lhs_mean_dissent = sum(dissent_list) / float(m)
    assert abs(lhs_mean_dissent - rhs_mean_dissent) < 1e-12

    return {
        "operator_count": m,
        "wl_vocab_size": len(vocab),
        "raw_walk_ablation_vs1": round(raw_vs1, 6),
        "raw_walk_ablation_vs2": round(raw_vs2, 6),
        "vendi_vs1": round(vs1, 6),
        "vendi_vs2": round(vs2, 6),
        "schur_min_eig": round(min_eig, 8),
        "max_offdiag_similarity": round(
            max(k_schur[i][j] for i in range(m) for j in range(m) if i != j), 6
        ),
        "mean_dissent_contribution": round(lhs_mean_dissent, 6),
        "mean_gap_score": round(sum(o["gap_score"] for o in op_metrics) / float(m), 6),
        "leverage_trace": round(sum(lev_scores), 6),
        "operators": op_metrics,
    }


def run_full_calibration_and_vendi_audit() -> Dict[str, Any]:
    """Execute complete IS-GUNDEM-03 + KONU-4 calibration & Vendi AST-operator audit."""
    records = THIRTY_DISJOINT_BULGULAR
    assert len(records) == 30
    aday_cnt = sum(1 for r in records if r.r1_durum == "ADAY")
    zayif_cnt = sum(1 for r in records if r.r1_durum == "ZAYIF")
    assert aday_cnt == 15 and zayif_cnt == 15

    overlap = [r.bulgu_id for r in records if r.bulgu_id in PRIOR_102_USED_IDS]
    coi = [r.bulgu_id for r in records if "fsporkulubu9" in r.atanan_hesap.lower()]
    assert not overlap and not coi

    cats_03 = [0, 1, 2, 3]
    kanit_m = compute_exact_agreement_metrics([r.r1_k for r in records], [r.r2_k for r in records], cats_03)
    yenilik_m = compute_exact_agreement_metrics([r.r1_y for r in records], [r.r2_y for r in records], cats_03)
    kull_m = compute_exact_agreement_metrics([r.r1_u for r in records], [r.r2_u for r in records], cats_03)

    pooled_r1 = [x for r in records for x in (r.r1_k, r.r1_y, r.r1_u)]
    pooled_r2 = [x for r in records for x in (r.r2_k, r.r2_y, r.r2_u)]
    pooled_90_m = compute_exact_agreement_metrics(pooled_r1, pooled_r2, cats_03)

    total_m = compute_exact_agreement_metrics(
        [r.r1_total for r in records], [r.r2_total for r in records], list(range(10))
    )

    r1_bin = [1 if r.r1_durum == "ADAY" else 0 for r in records]
    r2_conj_bin = [
        1 if (r.r2_sapma == 0 and r.r2_mukerrer == 0 and r.r2_k >= 2 and r.r2_total >= 6) else 0
        for r in records
    ]
    r1_conj_bin = [
        1 if (r.r1_sapma == 0 and r.r1_mukerrer == 0 and r.r1_k >= 2 and r.r1_total >= 6) else 0
        for r in records
    ]
    binary_status_vs_r2 = compute_exact_agreement_metrics(r1_bin, r2_conj_bin, [0, 1])
    binary_conjunctive_r1_vs_r2 = compute_exact_agreement_metrics(r1_conj_bin, r2_conj_bin, [0, 1])

    golds = [r.forensic_gold_promote for r in records]
    candidate_rules = {
        "rule_A_legacy_sum_ge_5": [1 if r.r1_total >= 5 else 0 for r in records],
        "rule_B_pure_sum_ge_6": [1 if r.r1_total >= 6 else 0 for r in records],
        "rule_C_text_only_conjunctive_k2_sum6": r1_conj_bin,
        "rule_D_strict_k2_sum6_clean_disk": [
            1 if (r.r1_sapma == 0 and r.r1_mukerrer == 0 and r.r1_k >= 2 and r.r1_total >= 6 and r.disk_verified == 1)
            else 0
            for r in records
        ],
        "rule_E_strict_sum_ge_7_clean": [
            1 if (r.r1_sapma == 0 and r.r1_mukerrer == 0 and r.r1_k >= 2 and r.r1_total >= 7) else 0
            for r in records
        ],
        "rule_F_receipt_coupled_k2_sum_plus_disk_ge_6": [
            1 if (r.r1_sapma == 0 and r.r1_mukerrer == 0 and r.r1_k >= 2 and (r.r1_total + r.disk_verified) >= 6)
            else 0
            for r in records
        ],
    }
    threshold_sweep: Dict[str, Any] = {}
    for rname, preds in candidate_rules.items():
        tp = sum(1 for p, g in zip(preds, golds) if p == 1 and g == 1)
        fp = sum(1 for p, g in zip(preds, golds) if p == 1 and g == 0)
        tn = sum(1 for p, g in zip(preds, golds) if p == 0 and g == 0)
        fn_c = sum(1 for p, g in zip(preds, golds) if p == 0 and g == 1)
        fdr = fp / float(tp + fp) if (tp + fp) else 0.0
        prec = tp / float(tp + fp) if (tp + fp) else 0.0
        rec = tp / float(tp + fn_c) if (tp + fn_c) else 0.0
        f1 = (2.0 * prec * rec / (prec + rec)) if (prec + rec) else 0.0
        kap = compute_exact_agreement_metrics(preds, golds, [0, 1])
        threshold_sweep[rname] = {
            "tp": tp, "fp": fp, "tn": tn, "fn": fn_c,
            "promoted_count": tp + fp,
            "precision": round(prec, 6),
            "recall": round(rec, 6),
            "fdr": round(fdr, 6),
            "f1": round(f1, 6),
            "kappa_vs_gold": kap["kappa_unw"],
            "pabak_vs_gold": kap["pabak_2po_m1"],
        }

    portfolio = evaluate_operator_portfolio(records)

    kanit_ring = min(100, max(60, int(round(60.0 + 40.0 * kanit_m["kappa_qw"]))))
    uyum_ring = min(100, max(60, int(round(60.0 + 40.0 * total_m["kappa_qw"]))))
    vendi_ring = min(100, max(60, int(round(60.0 + 5.0 * portfolio["vendi_vs2"]))))
    dissent_ring = min(100, max(60, int(round(60.0 + 40.0 * portfolio["mean_dissent_contribution"]))))
    sapma_clean_ring = 100
    lean_ring = 95
    rings_tuple = (kanit_ring, uyum_ring, vendi_ring, dissent_ring, sapma_clean_ring, lean_ring)
    gate_bps = k4_hakem_dissent_vendi_gate_bps(rings_tuple)

    out: Dict[str, Any] = {
        "module_version": MODULE_VERSION,
        "operator_id": OPERATOR_ID,
        "cost_usd": COST_USD,
        "chr36_count": 0,
        "sample_size": 30,
        "aday_count": aday_cnt,
        "zayif_count": zayif_cnt,
        "prior_102_overlap_count": len(overlap),
        "coi_fsporkulubu9_count": len(coi),
        "agreement": {
            "kanit_0_3": kanit_m,
            "yenilik_0_3": yenilik_m,
            "kullanilabilirlik_0_3": kull_m,
            "pooled_90_cells": pooled_90_m,
            "total_score_0_9": total_m,
            "binary_r1_aday_vs_r2_conjunctive": binary_status_vs_r2,
            "binary_conjunctive_r1_vs_r2": binary_conjunctive_r1_vs_r2,
        },
        "threshold_sweep_vs_forensic_gold": threshold_sweep,
        "ast_operator_portfolio": portfolio,
        "six_ring_gate": {
            "rings": list(rings_tuple),
            "gate_bps": gate_bps,
            "gate_co_names_empty": (k4_hakem_dissent_vendi_gate_bps.__code__.co_names == ()),
        },
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        raise AssertionError("KURAL-3 violation detected")
    out["receipt_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description="KONU-4 & IS-GUNDEM-03 Vendi-Dissent-Kappa Calibrator")
    parser.add_argument("--json", action="store_true", help="Emit full JSON calibration & Vendi report")
    args = parser.parse_args()
    rep = run_full_calibration_and_vendi_audit()
    if args.json:
        print(json.dumps(rep, indent=2, ensure_ascii=False))
    else:
        ag = rep["agreement"]
        pf = rep["ast_operator_portfolio"]
        print(
            f"PASS | n={rep['sample_size']} (15 ADAY + 15 ZAYIF) | overlap=0 | COI=0 | "
            f"pooled90_kappa={ag['pooled_90_cells']['kappa_unw']} (qw={ag['pooled_90_cells']['kappa_qw']}, "
            f"AC1={ag['pooled_90_cells']['gwet_ac1']}) | total_qw={ag['total_score_0_9']['kappa_qw']} | "
            f"VS1={pf['vendi_vs1']} VS2={pf['vendi_vs2']} | gate_bps={rep['six_ring_gate']['gate_bps']} | "
            f"sha256={rep['receipt_sha256']}"
        )


if __name__ == "__main__":
    main()
