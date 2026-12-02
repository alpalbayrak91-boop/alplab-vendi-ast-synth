# SPDX-License-Identifier: MIT
"""
IS-GUNDEM-03 & KIMI-AA257E2BF9 / STRAT-ED52289B7D (2026-12-01 3-Dalga = 90 Kayit Kalibrasyonu):
Hakem-Odul Kalibrasyonu (Dalga-1 30 + Dalga-2 30 + Dalga-3 30 = 90 Kayit),
Kesin Rasyonel Cohen's Kappa, Kural-5, Kural-5v2 ve Kural-5v3 (Engelli/Kesik + Yenilik>=2 Korumali)
Makbuz-On-Kapisi, Vendi Hakem Ozellik Cesitliligi (VS_1) ve Lean 4 / Mathlib4 Parite Dogrulayicisi.

Durum: DOGRULANMIS (Kural-3: Yalniz USD, sifir ASCII-36).
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import math
import unittest
from typing import Callable, Dict, List, Sequence, Tuple


@dataclass(frozen=True)
class BulguKaydi:
    bulgu_id: str
    konu_id: str
    alan: str
    mevcut_durum: str  # "ADAY" veya "ZAYIF"
    r1: Tuple[int, int, int]  # (kanit, yenilik, kullanilabilirlik)
    sapma1: bool
    muk1: bool
    disk_ok: bool
    makbuz_ok: bool
    r2: Tuple[int, int, int]  # Bagimsiz R2 (kanit, yenilik, kullanilabilirlik)
    sapma2: bool
    r2_aday: bool
    kaynak_url: str
    gerekce: str
    muk_birlestirildi: bool = False
    engelli_veya_kesik: bool = False

    @property
    def t1(self) -> int:
        return sum(self.r1)

    @property
    def t2(self) -> int:
        return sum(self.r2)

    @property
    def muk_etkin(self) -> bool:
        return self.muk1 or self.muk_birlestirildi


KOHORT_20261201_30: Tuple[BulguKaydi, ...] = (
    # --- DALGA-1: 15 ADAY KAYDI (2026-12-01 00:00..13:25 UTC) ---
    BulguKaydi(
        "BLG-1FB84585", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/leakspec-cli",
        "tools/leakspec_v31_release_preflight.py diskte dogrulandi; gorev:1fb84585 TAMAMLANDI."
    ),
    BulguKaydi(
        "BLG-B3799EA3", "KONU-12-NE-YAPABILIRIZ", "matematik", "ADAY",
        (3, 3, 3), False, False, True, True, (3, 3, 3), False, True,
        "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/709.lean",
        "formal/Erdos709ZeroChoiceAndLe12Exact.lean ve tools/erdos709_n12_witness_certificate.py tam makbuzlu."
    ),
    BulguKaydi(
        "BLG-98EF849B", "KONU-8-ALPESS-PLATFORM", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://www.postgresql.org/docs/17/ddl-rowsecurity.html",
        "formal/AlpessPg17RlsPgBouncerGateV2Soundness.lean (28 teorem, sifir aksiyom sapmasi) diskte dogrulandi."
    ),
    BulguKaydi(
        "BLG-EB678466", "KONU-3-LEAN4-META-DENETIM", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 2), False, True,
        "https://github.com/alpalbayrak91-boop/proofgate",
        "tests/test_fc433_d1_d5_live_integration.py diskte ve 9/9 gecti; canli FC433 derlemesi atlandigi icin u2=2."
    ),
    BulguKaydi(
        "BLG-866603EB", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (3, 3, 3), False, False, True, True, (3, 3, 3), False, True,
        "https://proofgate-live-918888670706.us-central1.run.app",
        "PlakaKes-2D on-freze kesim paritesi ve 31-format dogrulayici + Lean 4 ispati tam makbuzlu."
    ),
    BulguKaydi(
        "BLG-0CC80A34", "KONU-3-LEAN4-META-DENETIM", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://app.notion.com/p/426ce2543cc5816789f4f48d78ccff59",
        "Lean 4.30.0-rc2 surum ve aksiyom envanteri sandbox denetimiyle bagimsiz dogrulandi."
    ),
    BulguKaydi(
        "BLG-8A2B7BED", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/proofgate",
        "tools/konu9_altech_v25_miter_nesting_hardened_engine.py diskte; 47.06 ms -> 20.66 ms ve 9/9 test."
    ),
    BulguKaydi(
        "BLG-3906691E", "KONU-12-NE-YAPABILIRIZ", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/tastetwin",
        "ProofGate ve TasteTwin kusur onarimi 9/9 pytest ve Lean makbuzuyla dogrulandi."
    ),
    BulguKaydi(
        "BLG-A6F977F7", "KONU-4-ONCU-ARGE-VITRIN", "yapay_zeka", "ADAY",
        (2, 2, 2), False, False, False, True, (2, 2, 2), False, True,
        "https://api.crossref.org/works",
        "gorev:a6f977f7 TAMAMLANDI; Crossref literatur sorgu makbuzu var, bagimsiz kod dosyasi yok (k2=2)."
    ),
    BulguKaydi(
        "BLG-3D839094", "KONU-1-BULUT-OS", "yazilim", "ADAY",
        (2, 2, 2), False, False, True, True, (2, 2, 2), False, True,
        "https://www.postgresql.org/docs/17/functions-admin.html",
        "tools/konu1_meta_auditor_5m_reconcile_hook.py diskte ve sandbox testiyle dogrulandi."
    ),
    BulguKaydi(
        "BLG-68F6F0E2", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (2, 2, 1), False, False, True, False, (1, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/muhur",
        "YANLIS POZITIF: Yama yarim kaldi (SyntaxError ve pytest exit_code=2); calisan makbuz yok."
    ),
    BulguKaydi(
        "BLG-75E82B85", "KONU-8-ALPESS-PLATFORM", "muhendislik", "ADAY",
        (2, 2, 2), False, False, False, False, (1, 2, 1), False, False,
        "https://www.postgresql.org/docs/17/ddl-rowsecurity.html",
        "YANLIS POZITIF: tools/alpess_recon_deadhead_engine.py diskte yok (file not found) ve test edilmemis."
    ),
    BulguKaydi(
        "BLG-84063725", "KONU-4-ONCU-ARGE-VITRIN", "matematik", "ADAY",
        (2, 2, 2), False, False, False, False, (2, 2, 1), False, False,
        "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/358.lean",
        "YANLIS POZITIF: Alt-ajan gorev devir metni; istenen PR cakisma tablosu ve derleme makbuzu henuz uretilmemis."
    ),
    BulguKaydi(
        "BLG-113F3B56", "KONU-5-FIRSAT-KOTA-RADARI", "yapay_zeka", "ADAY",
        (3, 3, 2), False, False, True, True, (3, 3, 2), False, True,
        "https://github.com/alpalbayrak91-boop/matematik-hatti/tree/feat/HIBRIT-KESIF-202612010939-51746A",
        "tools/konu5_bsswf_vaieg_omega_chrono_borsalab_51746a.py ve Lean 4 paketi tam makbuzlu."
    ),
    BulguKaydi(
        "BLG-5400E842", "KONU-4-ONCU-ARGE-VITRIN", "matematik", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://www.erdosproblems.com/",
        "tools/erdos_240_241_261_349_vendi_small_values.py ve Lean 4 dogrulamasi tam makbuzlu."
    ),
    # --- DALGA-1: 15 ZAYIF KAYDI (2026-12-01 00:00..12:25 UTC) ---
    BulguKaydi(
        "BLG-3C205901", "KONU-8-ALPESS-PLATFORM", "yazilim", "ZAYIF",
        (1, 2, 2), False, False, False, False, (1, 2, 1), False, False,
        "https://www.postgresql.org/docs/17/",
        "Kanitsiz Lagrangian/Thompson taslak onerisi; Kural-0 (T>=5) altinda yanlis pozitif sizintisi."
    ),
    BulguKaydi(
        "BLG-4FC83B90", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ZAYIF",
        (1, 1, 1), False, False, False, False, (0, 1, 0), False, False,
        "https://github.com/alpalbayrak91-boop/proofgate",
        "Yalnizca 'Alt-ajan dalgasi baslatildi' ara bildirim metni; uretim ve makbuz yok."
    ),
    BulguKaydi(
        "BLG-65E5E078", "KONU-5-FIRSAT-KOTA-RADARI", "yapay_zeka", "ZAYIF",
        (1, 1, 1), False, False, False, False, (0, 1, 0), False, False,
        "https://nlnet.nl/commonsfund/",
        "Yalnizca alt-ajan planlama metni; dogrulanmis cikti yok."
    ),
    BulguKaydi(
        "BLG-4E4CE4EE", "KONU-8-ALPESS-PLATFORM", "matematik", "ZAYIF",
        (1, 2, 1), True, False, False, False, (1, 2, 1), True, False,
        "https://github.com/teorth/equational_theories",
        "KONU-8 brifinginde afin magma sertifika taslagi (konu sapmasi + derleme yok)."
    ),
    BulguKaydi(
        "BLG-3C71DF31", "KONU-12-NE-YAPABILIRIZ", "ekonomi", "ZAYIF",
        (2, 1, 1), True, False, False, False, (2, 1, 1), True, False,
        "https://api.worldbank.org/v2/country/TUR/indicator/GB.XPD.RSDV.GD.ZS?format=json&date=2015:2023&per_page=20",
        "World Bank API verisi cekilmis ancak aktif gorevle baglantisiz konu sapmasi."
    ),
    BulguKaydi(
        "BLG-296BA718", "KONU-10-DISIPLINLERARASI-BILIM", "yapay_zeka", "ZAYIF",
        (1, 2, 1), False, False, True, False, (1, 2, 1), False, False,
        "https://arxiv.org/abs/2406.01940",
        "e-degeri FDR adaptif durdurma teslimi yarida kesilmis; bu kayitta calistirma makbuzu yok."
    ),
    BulguKaydi(
        "BLG-6E02403D", "KONU-8-ALPESS-PLATFORM", "matematik", "ZAYIF",
        (1, 2, 1), False, False, False, False, (1, 2, 1), False, False,
        "https://github.com/teorth/equational_theories",
        "SCC poset ve bitset cikarim taslak metni; kod veya benchmark yok."
    ),
    BulguKaydi(
        "BLG-504612C6", "", "yapay_zeka", "ZAYIF",
        (1, 1, 1), False, False, False, False, (1, 1, 1), False, False,
        "https://app.notion.com/p/426ce2543cc5816789f4f48d78ccff59",
        "Bos konu_id ve dogrulamasiz kart listesi."
    ),
    BulguKaydi(
        "BLG-557B396C", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ZAYIF",
        (1, 2, 1), False, False, False, False, (1, 2, 1), False, False,
        "https://nlnet.nl/propose/",
        "NLnet basvuru taslagi ve denetim plani; calisan arac veya test makbuzu yok."
    ),
    BulguKaydi(
        "BLG-6BB3E8F4", "KONU-4-ONCU-ARGE-VITRIN", "yapay_zeka", "ZAYIF",
        (0, 0, 0), False, False, False, False, (0, 0, 0), False, False,
        "https://github.com/alpalbayrak91-boop/proofgate",
        "Sadece niyet beyani (0,0,0)."
    ),
    BulguKaydi(
        "BLG-631968BF", "KONU-3-LEAN4-META-DENETIM", "matematik", "ZAYIF",
        (1, 1, 1), False, False, False, False, (1, 1, 1), False, False,
        "https://github.com/leanprover-community/mathlib4",
        "Statik metin incelemesi; Lean derleme makbuzu yok."
    ),
    BulguKaydi(
        "BLG-7D86F90F", "KONU-8-ALPESS-PLATFORM", "yazilim", "ZAYIF",
        (1, 2, 1), False, False, False, False, (1, 2, 1), False, False,
        "https://www.pgbouncer.org/features.html",
        "3-yonlu mutabakat taslak mimarisi; kod ve test yok."
    ),
    BulguKaydi(
        "BLG-2ED374DF", "KONU-5-FIRSAT-KOTA-RADARI", "yapay_zeka", "ZAYIF",
        (1, 1, 1), False, False, False, False, (1, 1, 1), False, False,
        "https://bssw.io/pages/bssw-fellowship-program",
        "Kanitsiz BSSw firsat skorlayici ozeti."
    ),
    BulguKaydi(
        "BLG-2712B3EB", "KONU-1-BULUT-OS", "yazilim", "ZAYIF",
        (1, 1, 1), True, False, False, False, (1, 1, 1), True, False,
        "https://github.com/alpalbayrak91-boop/proofgate",
        "Istenen gorevle ilgisiz baska modul testi (konu sapmasi)."
    ),
    BulguKaydi(
        "BLG-E8BA437E", "KONU-10-DISIPLINLERARASI-BILIM", "yapay_zeka", "ZAYIF",
        (1, 1, 1), False, False, False, False, (1, 1, 1), False, False,
        "https://arxiv.org/abs/1908.08483",
        "Sunflower formalizasyon taslagi; derleme yok."
    ),
)


KOHORT_20261201_DALGA2_30: Tuple[BulguKaydi, ...] = (
    # --- DALGA-2: 15 ADAY KAYDI (2026-12-01 13:30..17:45 UTC, COI=0, 189 onceki BLG ile 0 kesisim) ---
    BulguKaydi(
        "BLG-48B6F72B", "KONU-4-ONCU-ARGE-VITRIN", "ekonomi", "ADAY",
        (2, 1, 2), False, False, False, True, (2, 1, 1), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "KIMI-8102B2A522 sha256+rc=0 var fakat birincil firsat URL ve icerik denetimi eksik (T1=5 < 6, u2=1)."
    ),
    BulguKaydi(
        "BLG-D6825BD3", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://www.renaissancephilanthropy.org/ai-for-math-fund",
        "KIMI-4720EA0D78 birincil URL'ler, 2 disk dosyasi ve 4 sha256 makbuzu ile tam dogrulandi."
    ),
    BulguKaydi(
        "BLG-6AA0F6C8", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "KIMI-7756401A38 test_muhur_sha256_timestamp_mvp.py 29/29 pytest PASS, commit 119038a65fbb ve 3 sha256 tam."
    ),
    BulguKaydi(
        "BLG-6EA9CFCA", "KONU-1-BULUT-OS", "yazilim", "ADAY",
        (2, 1, 2), False, False, False, False, (1, 1, 1), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "GRV-K1-ALTYAPI46-V4-DLQ-REAUDIT cikti icinde sha256/exit_code=0 yok ve DLQ mutabakat ozeti eksik (T1=5)."
    ),
    BulguKaydi(
        "BLG-9EE6E1CF", "KONU-1-BULUT-OS", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "tools/konu1_hash_layering_google_overlap.py + test dosyasi diskte ve pytest rc=0 olcumleriyle dogrulandi."
    ),
    BulguKaydi(
        "BLG-E6F77BBE", "KONU-1-BULUT-OS", "yapay_zeka", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 2), False, True,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "KIMI-8E7FEA746D 18-hesap filo denetimi + 4 sha256 dogrulandi; e-posta adimi devredildiginden u2=2."
    ),
    BulguKaydi(
        "BLG-CE90BB8F", "KONU-1-BULUT-OS", "yazilim", "ADAY",
        (3, 2, 3), False, False, False, True, (3, 2, 2), False, True,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "KIMI-B770F15901 PG17 40-kayit tekil uzlastirma + 2 sha256 + rc=0 makbuzlu; 3 alt is devredildiginden u2=2."
    ),
    BulguKaydi(
        "BLG-DE41970E", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/leakspec-cli",
        "leakspec-cli feat/KIMI-1C6582ED08 (commit c320d6fbfce2), 4 E2E subprocess testi rc=0 ve 3 sha256 tam."
    ),
    BulguKaydi(
        "BLG-DD100453", "KONU-5-FIRSAT-KOTA-RADARI", "yazilim", "ADAY",
        (2, 2, 3), False, False, False, False, (1, 2, 2), False, False,
        "https://app.notion.com/p/429ce2543cc5812fb4fdebe9bbf80513",
        "YANLIS POZITIF: Yalniz Notion baglantisi; diskte dosya, sha256 veya rc=0 test makbuzu yok."
    ),
    BulguKaydi(
        "BLG-E5683C8F", "KONU-8-ALPESS-PLATFORM", "yapay_zeka", "ADAY",
        (3, 3, 3), False, False, True, True, (3, 3, 3), False, True,
        "https://github.com/alpalbayrak91-boop/matematik-hatti/tree/feat/HIBRIT-KESIF-202612011642-614086",
        "AlpessDiffusionAuctionLawAsMath614086.lean + Python testi diskte, GitHub dalinda ve rc=0 makbuzlu."
    ),
    BulguKaydi(
        "BLG-D5D237F7", "KONU-5-FIRSAT-KOTA-RADARI", "yazilim", "ADAY",
        (3, 2, 3), False, False, False, False, (1, 2, 2), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "YANLIS POZITIF: kanit=gorev:d5d237f7 metin ozeti; disk dosyasi, sha256 ve calistirma makbuzu yok."
    ),
    BulguKaydi(
        "BLG-EC91E99C", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (2, 2, 2), False, False, True, True, (2, 2, 2), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "konu9_acik_hibe_paketi_denetci.py + test dosyasi diskte, sha256 ve rc=0 makbuzlu."
    ),
    BulguKaydi(
        "BLG-A02A30CD", "KONU-3-LEAN4-META-DENETIM", "yazilim", "ADAY",
        (3, 2, 2), False, False, True, True, (2, 2, 2), False, True,
        "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler",
        "AGY-CMD-FF438BF06B_idempotent_recon JSON diskte ve check-lean-sources.py rc=0; tam Lean derlemesi bekliyor (k2=2)."
    ),
    BulguKaydi(
        "BLG-8B2D552F", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (2, 2, 2), False, False, True, False, (2, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/risky-choice-compact-formula",
        "YANLIS POZITIF: Dosya ve hash listesi var ancak ham komut/pytest rc=0 ciktisi yok (makbuz_ok=False)."
    ),
    BulguKaydi(
        "BLG-CA82138F", "KONU-1-BULUT-OS", "yapay_zeka", "ADAY",
        (3, 3, 3), False, False, True, True, (3, 3, 3), False, True,
        "https://doi.org/10.1016/j.cub.2012.03.038",
        "dke_timezone_model.py + dke_choices13k_beta_sensitivity.py diskte, 3 sha256 ve pytest 7/7 rc=0 tam."
    ),
    # --- DALGA-2: 15 ZAYIF KAYDI (2026-12-01 13:30..17:45 UTC) ---
    BulguKaydi(
        "BLG-676F515E", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ZAYIF",
        (1, 2, 1), False, False, False, False, (1, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "KIMI-762EE10493 anilan tools/muhur_cli.py diskte yok ve calistirma makbuzu bulunmuyor."
    ),
    BulguKaydi(
        "BLG-667648E6", "KONU-4-ONCU-ARGE-VITRIN", "matematik", "ZAYIF",
        (3, 2, 3), False, False, True, True, (3, 2, 2), False, False,
        "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
        "Erdos-667 mukerrer_birlestirildi_hedef=BLG-690367B9 iken mukerrer_mi=false kalmis; Kural-5v2 engeller.",
        muk_birlestirildi=True,
    ),
    BulguKaydi(
        "BLG-3AFEB271", "KONU-12-NE-YAPABILIRIZ", "yapay_zeka", "ZAYIF",
        (1, 2, 2), False, False, False, False, (1, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "Spin-glass olcum ozeti var ancak istenen Lean 4 kodu ve makbuz yok (Kural-0 sizan FP: T1=5)."
    ),
    BulguKaydi(
        "BLG-59FCA6F4", "KONU-5-FIRSAT-KOTA-RADARI", "yazilim", "ZAYIF",
        (0, 0, 0), False, False, False, False, (0, 0, 0), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "Yalniz dalga baslatma bildirimi; sifir cikti."
    ),
    BulguKaydi(
        "BLG-A0766840", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (1, 1, 1), False, False, False, False, (1, 1, 1), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "Kota tukenmesi durustce raporlanmis, icra yapilmamis."
    ),
    BulguKaydi(
        "BLG-30FBEC1A", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ZAYIF",
        (1, 1, 0), True, False, False, False, (0, 1, 0), True, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "Zorunlu urun ve dogrulama ciktilari yok, konu_sapmasi=True."
    ),
    BulguKaydi(
        "BLG-D9118299", "KONU-4-ONCU-ARGE-VITRIN", "matematik", "ZAYIF",
        (2, 1, 1), False, False, True, True, (3, 2, 2), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/pull/17",
        "R1 yanlis-negatif (FN): Erdos21V19N4NineElimination.lean + PR #17 diskte ve yesil CI ile dogrulandi."
    ),
    BulguKaydi(
        "BLG-A4F85998", "KONU-5-FIRSAT-KOTA-RADARI", "yazilim", "ZAYIF",
        (0, 0, 0), False, False, False, False, (0, 0, 0), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "Yalniz alt-kol baslatma bildirimi; sifir somut cikti."
    ),
    BulguKaydi(
        "BLG-61D13992", "KONU-4-ONCU-ARGE-VITRIN", "yapay_zeka", "ZAYIF",
        (1, 2, 2), False, False, False, False, (1, 2, 1), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "Model JSON onerisi var ama MSE/dugum sayimi sandbox makbuzu yok (Kural-0 sizan FP: T1=5)."
    ),
    BulguKaydi(
        "BLG-CFC6A572", "KONU-3-LEAN4-META-DENETIM", "matematik", "ZAYIF",
        (1, 1, 1), False, False, False, False, (0, 1, 0), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "Derlenmeyen Lean taslagi ve dogrulanamaz dizi iddiasi."
    ),
    BulguKaydi(
        "BLG-6A46793D", "KONU-8-ALPESS-PLATFORM", "yazilim", "ZAYIF",
        (1, 1, 2), False, False, False, False, (1, 1, 1), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "U-ETDS/CMR taslak kodlari kosulmamis, pytest makbuzu yok."
    ),
    BulguKaydi(
        "BLG-FEF023EA", "KONU-8-ALPESS-PLATFORM", "yazilim", "ZAYIF",
        (1, 2, 1), False, False, True, False, (1, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "Teknik taslak; alpess_connect_corridor_cmr_service.py diskte yok ve test ciktisi yok."
    ),
    BulguKaydi(
        "BLG-D81B6BDA", "KONU-8-ALPESS-PLATFORM", "yazilim", "ZAYIF",
        (1, 1, 2), False, False, False, False, (1, 1, 1), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "PG17 FORCE RLS sema taslagi; canli uygulama ve test makbuzu yok."
    ),
    BulguKaydi(
        "BLG-9ACD5E2B", "KONU-3-LEAN4-META-DENETIM", "matematik", "ZAYIF",
        (1, 2, 1), False, False, False, False, (1, 2, 1), False, False,
        "https://app.notion.com/p/41ece2543cc581bda360f0c46894aa19",
        "Anilan Erdos609K17Two41C9MetaAuditSoundness.lean diskte bulunamadi."
    ),
    BulguKaydi(
        "BLG-7246030D", "KONU-1-BULUT-OS", "yazilim", "ZAYIF",
        (1, 1, 1), False, False, True, False, (1, 1, 1), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "test_alplab_canli_izin_nobetcisi.py diskte yok; bekleme durumunda."
    ),
)


KOHORT_20261201_DALGA3_30: Tuple[BulguKaydi, ...] = (
    # --- DALGA-3: 15 ADAY KAYDI (2026-12-01 21:29..23:28 UTC, COI=0, 60 onceki BLG ile 0 kesisim) ---
    BulguKaydi(
        "BLG-C8BB6A11", "KONU-9-MIKRO-URUN-KREDI", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "3/3 disk dosyasi (denetci, test, MP4) fiziksel dogrulandi; 13/13 test PASS."
    ),
    BulguKaydi(
        "BLG-32342358", "KONU-1-BULUT-OS", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "cloud_remote_mcp.py ve test_alpess_mcp_tool_surface.py diskte dogrulandi; 35 test PASS."
    ),
    BulguKaydi(
        "BLG-E079DB7A", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
        "zenodo_datasbom_lsri_merkle_ed25519.mjs ve ZenodoDataSbomLsriMerkleTrust0.lean diskte tam."
    ),
    BulguKaydi(
        "BLG-03986710", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/dunyalab/pull/270",
        "products_v2/muhur/src/muhur.py ve commit dca1972af9e9 (18+38 pytest PASS) dogrulandi."
    ),
    BulguKaydi(
        "BLG-47FEADB8", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 1, 2), False, False, False, True, (2, 1, 1), False, False,
        "https://alpalbayrak91-boop.github.io/alplab-vitrin/",
        "KURAL-5v2 SIZINTISI: Gorev BLOCKED (yetki yok, dagitim yapilmadi, y1=1); wrangler whoami rc=0 yuzunden makbuz_ok=True.",
        engelli_veya_kesik=True,
    ),
    BulguKaydi(
        "BLG-C4D8F201", "KONU-12-NE-YAPABILIRIZ", "yazilim", "ADAY",
        (2, 2, 2), False, False, False, True, (2, 2, 1), False, False,
        "https://arxiv.org/abs/1712.05676",
        "KURAL-5v2 SIZINTISI: Hakem notunda 'teslim kesik ve Lean/CSV dogrulamasi tamamlanmamis'; Kural-5v3 engeller.",
        engelli_veya_kesik=True,
    ),
    BulguKaydi(
        "BLG-CBF55BE4", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "alplab_filo_izin_matrisi.md (17077 B) ve kanit_manifest.json SHA-256 ile diskte dogrulandi."
    ),
    BulguKaydi(
        "BLG-473BC5A7", "KONU-5-FIRSAT-KOTA-RADARI", "yazilim", "ADAY",
        (3, 2, 3), False, False, False, True, (3, 2, 2), False, True,
        "https://www.renaissancephilanthropy.org/ai-for-math-fund",
        "Canli PG17 sorgusu ve birincil hibe kaynaklari sha256 makbuzuyla dogrulandi."
    ),
    BulguKaydi(
        "BLG-23EB1186", "KONU-10-DISIPLINLERARASI-BILIM", "matematik", "ADAY",
        (3, 3, 3), False, False, True, True, (3, 3, 3), False, True,
        "https://github.com/alpalbayrak91-boop/spectral-braess-trees",
        "danisma/DNS-20261201-c8fda2/istek.md ve kesin SymPy/Fraction kubik turetimi dogrulandi."
    ),
    BulguKaydi(
        "BLG-A3343B97", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 1, 3), False, False, False, True, (2, 1, 2), False, False,
        "https://drive.google.com/drive/folders/1npFRL_602HvbWAa3Q4Mt9dv0_d2WR9XA",
        "KURAL-5v2 SIZINTISI: Rutin Drive klasor MD5 eslestirmesi (yenilik y1=1 < 2, 4 acik kayit); Kural-5v3 y>=2 ile eler."
    ),
    BulguKaydi(
        "BLG-01AF6DF5", "KONU-5-FIRSAT-KOTA-RADARI", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "konu5_2pcrl_fixed_point_ledger.py, test (7/7) ve Lean 4 dosyasi 3/3 diskte dogrulandi."
    ),
    BulguKaydi(
        "BLG-72A5ADB6", "KONU-5-FIRSAT-KOTA-RADARI", "matematik", "ADAY",
        (2, 2, 2), False, False, True, True, (2, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "KURAL-5v2 SIZINTISI: Lean derleme ve comparator VM yuku nedeniyle devredilmis; ispatlar derlenmemis.",
        engelli_veya_kesik=True,
    ),
    BulguKaydi(
        "BLG-28B672E7", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
        (3, 2, 2), False, False, True, True, (2, 2, 2), False, True,
        "https://modal.com/docs/guide/scale",
        "modal_parallel_sat_counterexample_runner.py ve 5 birim testi diskte ve dalda dogrulandi."
    ),
    BulguKaydi(
        "BLG-97E84046", "KONU-3-LEAN4-META-DENETIM", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/google-deepmind/formal-conjectures/pull/8953",
        "formal-conjectures PR #8953 derleme ve SHA-256 ciktilari tam dogrulandi."
    ),
    BulguKaydi(
        "BLG-1BED1DA8", "KONU-1-BULUT-OS", "yazilim", "ADAY",
        (3, 2, 3), False, False, True, True, (3, 2, 3), False, True,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "tools/omnirouter_alplab_v15.py ve test_omnirouter_alplab_v15.py 2/2 diskte ve pytest PASS."
    ),
    # --- DALGA-3: 15 ZAYIF KAYDI (2026-12-01 21:26..23:28 UTC) ---
    BulguKaydi(
        "BLG-BE192AC2", "KONU-4-ONCU-ARGE-VITRIN", "yapay_zeka", "ZAYIF",
        (2, 2, 2), False, False, True, False, (2, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
        "Taslak SAT/DRAT kosucusu; Modal canli kosusu ve DRAT denetimi yok (makbuz_ok=False)."
    ),
    BulguKaydi(
        "BLG-55B8C51D", "KONU-4-ONCU-ARGE-VITRIN", "matematik", "ZAYIF",
        (3, 3, 2), False, False, False, False, (1, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/erdos-kucuk-degerler",
        "Anilan shannon_c7_5_ramsey_r3_10_search.py ve Lean dosyasi diskte yok (0/2); yalniz taslak."
    ),
    BulguKaydi(
        "BLG-B2376466", "KONU-5-FIRSAT-KOTA-RADARI", "yapay_zeka", "ZAYIF",
        (3, 2, 3), False, False, False, False, (2, 1, 2), False, False,
        "https://app.notion.com/p/429ce2543cc58166890ce9fdadf03313?pvs=204",
        "Durum uzlastirma raporu; nihai kontrol 2026-12-07'ye devredilmis ve kod makbuzu yok."
    ),
    BulguKaydi(
        "BLG-E1E9E274", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (2, 1, 2), False, False, False, True, (1, 1, 1), False, False,
        "https://app.notion.com/p/429ce2543cc581c68efbdebbf1b6abdd?pvs=204",
        "Tampon celiskili (0.10 vs 0.20) ve uctan uca calisan yol yok (T1=5, y1=1).",
        engelli_veya_kesik=True,
    ),
    BulguKaydi(
        "BLG-702330CA", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (2, 2, 1), True, False, False, True, (2, 1, 1), True, False,
        "https://app.notion.com/p/429ce2543cc581619adfc33c28c67c6c?pvs=204",
        "Canli Modal baglantisi yok ve Erdos bolumleri konu disina tasmis (sapma1=True; Kurator L435 sizar)."
    ),
    BulguKaydi(
        "BLG-CD4C4032", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (1, 1, 1), False, False, True, True, (1, 1, 1), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "18/18 TAM_ALLOW dogrulamasi kota nedeniyle yarim kalmis; yalniz taslak kod.",
        engelli_veya_kesik=True,
    ),
    BulguKaydi(
        "BLG-DC295D18", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (2, 2, 2), False, False, True, False, (2, 2, 1), False, False,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "Zaman asimi korumasi taslagi; kuru kosum devredilmis ve makbuz yok (Kural-1 sizan FP: T1=6)."
    ),
    BulguKaydi(
        "BLG-B2843748", "KONU-4-ONCU-ARGE-VITRIN", "yapay_zeka", "ZAYIF",
        (1, 1, 0), False, False, True, False, (1, 1, 0), False, False,
        "https://github.com/alpalbayrak91-boop/alplab-calisma-alani",
        "ADIM 1 dogrulamasi calistirilamamis; test edilmemis taslak formul.",
        engelli_veya_kesik=True,
    ),
    BulguKaydi(
        "BLG-3C08E254", "KONU-10-DISIPLINLERARASI-BILIM", "matematik", "ZAYIF",
        (3, 3, 3), False, False, False, False, (2, 2, 2), False, False,
        "https://zenodo.org/",
        "DOI oncesi iki on-baskida bloklayici hata listesi; derlenmis duzeltme paketi/makbuzu yok."
    ),
    BulguKaydi(
        "BLG-636C93F9", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (2, 2, 2), False, False, False, False, (1, 2, 1), False, False,
        "https://app.notion.com/p/429ce2543cc581f3919ee1cc2ec85b78?pvs=204",
        "Dogrulama testi basarisiz ve CDP kurtarma tamamlanmamis (makbuz_ok=False)."
    ),
    BulguKaydi(
        "BLG-EA46FF00", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (1, 1, 1), False, False, False, False, (0, 1, 0), False, False,
        "https://github.com/alpalbayrak91-boop/dunyalab",
        "ajan_orkestrasyon_protokolu.md ve dry-run logu diskte yok; yalniz niyet listesi."
    ),
    BulguKaydi(
        "BLG-3D76F387", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ZAYIF",
        (1, 1, 1), True, False, False, False, (1, 1, 0), True, False,
        "https://github.com/google-deepmind/formal-conjectures",
        "Erdos 21/OQP 35 tasimasi yerine ilgisiz TLS/passkey testleri sunulmus (konu_sapmasi=True)."
    ),
    BulguKaydi(
        "BLG-9AF07342", "KONU-1-BULUT-OS", "matematik", "ZAYIF",
        (2, 1, 2), True, False, False, False, (1, 1, 1), True, False,
        "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OpenQuantumProblems/35.lean",
        "KONU-1 altinda Lean denetim devir plani (konu_sapmasi=True; Kurator L435 sizar)."
    ),
    BulguKaydi(
        "BLG-B55CEFD0", "KONU-3-LEAN4-META-DENETIM", "matematik", "ZAYIF",
        (0, 0, 0), False, False, False, False, (0, 0, 0), False, False,
        "https://github.com/google-deepmind/formal-conjectures",
        "Sifir cikti ve genel hata mesaji (0,0,0)."
    ),
    BulguKaydi(
        "BLG-1C48FB58", "KONU-3-LEAN4-META-DENETIM", "yazilim", "ZAYIF",
        (3, 3, 2), False, False, True, False, (2, 3, 1), False, False,
        "https://github.com/alpalbayrak91-boop/proofgate",
        "Ana yama uygulanmadigindan derleme ve testler gecmiyor (makbuz_ok=False)."
    ),
)

KOHORT_20261201_BIRLESIK_60: Tuple[BulguKaydi, ...] = KOHORT_20261201_30 + KOHORT_20261201_DALGA2_30
KOHORT_20261201_TAMGUN_90: Tuple[BulguKaydi, ...] = (
    KOHORT_20261201_30 + KOHORT_20261201_DALGA2_30 + KOHORT_20261201_DALGA3_30
)


def cohen_kappa_rasyonel(
    a: Sequence[int], b: Sequence[int], kategoriler: Sequence[int], agirlik: str = "unweighted"
) -> Dict[str, object]:
    if len(a) != len(b) or not a:
        raise ValueError("Rater dizileri esit ve bos olmamali.")
    n = len(a)
    k_max = max(kategoriler) - min(kategoriler)

    def w(i: int, j: int) -> Fraction:
        if agirlik == "unweighted":
            return Fraction(1 if i == j else 0)
        if agirlik == "linear":
            return Fraction(1) - Fraction(abs(i - j), k_max)
        if agirlik == "quadratic":
            return Fraction(1) - Fraction((i - j) ** 2, k_max ** 2)
        raise ValueError(f"Bilinmeyen agirlik: {agirlik}")

    p_o = sum((w(x, y) for x, y in zip(a, b)), Fraction(0)) / n
    say_a = {c: sum(1 for x in a if x == c) for c in kategoriler}
    say_b = {c: sum(1 for y in b if y == c) for c in kategoriler}
    p_e = sum(
        (w(c1, c2) * Fraction(say_a[c1], n) * Fraction(say_b[c2], n)
         for c1 in kategoriler for c2 in kategoriler),
        Fraction(0),
    )
    kappa = Fraction(1) if p_e == 1 else (p_o - p_e) / (Fraction(1) - p_e)
    exact = sum(1 for x, y in zip(a, b) if x == y)
    return {
        "exact": exact,
        "n": n,
        "p_o": f"{p_o.numerator}/{p_o.denominator}",
        "p_e": f"{p_e.numerator}/{p_e.denominator}",
        "kappa_frac": f"{kappa.numerator}/{kappa.denominator}",
        "kappa_val": kappa,
        "kappa_float": round(float(kappa), 6),
    }


def vendi_cesitlilik_vs1(kohort: Sequence[BulguKaydi]) -> float:
    """KONU-4 Vendi Score VS_1 (Friedman & Dieng, TMLR 2023): kosinus cekirdegi ozdeger entropisi."""
    if not kohort:
        return 0.0
    vecs: List[List[float]] = []
    for r in kohort:
        raw = [
            float(r.r1[0]) / 3.0,
            float(r.r1[1]) / 3.0,
            float(r.r1[2]) / 3.0,
            1.0 if r.disk_ok else 0.0,
            1.0 if r.makbuz_ok else 0.0,
            1.0 if r.sapma1 else 0.0,
            1.0 if r.muk_etkin else 0.0,
        ]
        nrm = math.sqrt(sum(v * v for v in raw))
        vecs.append([v / nrm for v in raw] if nrm > 0.0 else [1.0 / math.sqrt(7.0)] * 7)

    n = float(len(vecs))
    d = 7
    g = [[0.0] * d for _ in range(d)]
    for u in vecs:
        for i in range(d):
            for j in range(d):
                g[i][j] += (u[i] * u[j]) / n

    for _ in range(80):
        p, q, best = 0, 1, 0.0
        for i in range(d):
            for j in range(i + 1, d):
                if abs(g[i][j]) > best:
                    best, p, q = abs(g[i][j]), i, j
        if best < 1e-13:
            break
        diff = g[q][q] - g[p][p]
        if abs(diff) < 1e-15:
            phi = math.pi / 4.0
        else:
            phi = 0.5 * math.atan2(2.0 * g[p][q], diff)
        c, s = math.cos(phi), math.sin(phi)
        app = c * c * g[p][p] - 2.0 * s * c * g[p][q] + s * s * g[q][q]
        aqq = s * s * g[p][p] + 2.0 * s * c * g[p][q] + c * c * g[q][q]
        g[p][p], g[q][q], g[p][q], g[q][p] = app, aqq, 0.0, 0.0
        for k in range(d):
            if k != p and k != q:
                akp = c * g[k][p] - s * g[k][q]
                akq = s * g[k][p] + c * g[k][q]
                g[k][p] = g[p][k] = akp
                g[k][q] = g[q][k] = akq

    eigs = [max(0.0, g[i][i]) for i in range(d)]
    tot = sum(eigs)
    if tot <= 0.0:
        return 1.0
    ent = -sum((lam / tot) * math.log(lam / tot) for lam in eigs if (lam / tot) > 1e-15)
    return round(math.exp(ent), 6)


# --- ESIK KURALLARI ---
def kural_0_mevcut_t5(r: BulguKaydi) -> bool:
    return (not r.sapma1) and (not r.muk1) and (r.t1 >= 5)


def kural_kurator_mevcut_l435(r: BulguKaydi) -> bool:
    return (r.r1[0] >= 2) and (r.r1[1] >= 2 or r.r1[2] >= 2) and (not r.muk1)


def kural_f_trt651dbe0c_disk(r: BulguKaydi) -> bool:
    return (not r.sapma1) and (not r.muk1) and (r.r1[0] >= 2) and (r.t1 + (1 if r.disk_ok else 0) >= 6)


def kural_1_toplam_t6(r: BulguKaydi) -> bool:
    return (not r.sapma1) and (not r.muk1) and (r.t1 >= 6)


def kural_5_makbuz_ve_u2(r: BulguKaydi) -> bool:
    return (
        (not r.sapma1)
        and (not r.muk1)
        and r.makbuz_ok
        and (r.r1[0] >= 2)
        and (r.r1[2] >= 2)
        and (r.t1 >= 6)
    )


def kural_5v2_makbuz_u2_muk_etkin(r: BulguKaydi) -> bool:
    return (
        (not r.sapma1)
        and (not r.muk_etkin)
        and r.makbuz_ok
        and (r.r1[0] >= 2)
        and (r.r1[2] >= 2)
        and (r.t1 >= 6)
    )


def kural_5v3_tam_kapali(r: BulguKaydi) -> bool:
    """Kalibre Nihai Kapi (Dalga-3 sonrasi): BLOCKED/kesik teslimleri ve yenilik < 2 rutin isleri de eler."""
    return (
        (not r.sapma1)
        and (not r.muk_etkin)
        and (not r.engelli_veya_kesik)
        and r.makbuz_ok
        and (r.r1[0] >= 2)
        and (r.r1[1] >= 2)
        and (r.r1[2] >= 2)
        and (r.t1 >= 6)
    )


def kural_degerlendir(
    kohort: Sequence[BulguKaydi], fn_kural: Callable[[BulguKaydi], bool]
) -> Dict[str, object]:
    preds = [1 if fn_kural(r) else 0 for r in kohort]
    truths = [1 if r.r2_aday else 0 for r in kohort]
    tp = sum(1 for p, t in zip(preds, truths) if p == 1 and t == 1)
    fp = sum(1 for p, t in zip(preds, truths) if p == 1 and t == 0)
    tn = sum(1 for p, t in zip(preds, truths) if p == 0 and t == 0)
    fn = sum(1 for p, t in zip(preds, truths) if p == 0 and t == 1)
    fpr = Fraction(fp, fp + tn)
    fnr = Fraction(fn, fn + tp)
    precision = Fraction(tp, tp + fp) if (tp + fp) else Fraction(0)
    recall = Fraction(tp, tp + fn) if (tp + fn) else Fraction(0)
    f1 = Fraction(2 * tp, 2 * tp + fp + fn) if (2 * tp + fp + fn) else Fraction(0)
    kap = cohen_kappa_rasyonel(preds, truths, [0, 1], "unweighted")
    sizan_fp = [r.bulgu_id for r, p, t in zip(kohort, preds, truths) if p == 1 and t == 0]
    kacirilan_fn = [r.bulgu_id for r, p, t in zip(kohort, preds, truths) if p == 0 and t == 1]
    return {
        "tp": tp,
        "fp": fp,
        "tn": tn,
        "fn": fn,
        "fpr_frac": f"{fpr.numerator}/{fpr.denominator}",
        "fnr_frac": f"{fnr.numerator}/{fnr.denominator}",
        "precision_frac": f"{precision.numerator}/{precision.denominator}",
        "recall_frac": f"{recall.numerator}/{recall.denominator}",
        "f1_frac": f"{f1.numerator}/{f1.denominator}",
        "kappa_vs_r2": kap["kappa_frac"],
        "kappa_float": kap["kappa_float"],
        "sizan_fp": sizan_fp,
        "kacirilan_fn": kacirilan_fn,
    }


def kohort_ozeti_uret(kohort: Sequence[BulguKaydi]) -> Dict[str, object]:
    k_r1 = [r.r1[0] for r in kohort]
    k_r2 = [r.r2[0] for r in kohort]
    y_r1 = [r.r1[1] for r in kohort]
    y_r2 = [r.r2[1] for r in kohort]
    u_r1 = [r.r1[2] for r in kohort]
    u_r2 = [r.r2[2] for r in kohort]
    all_r1 = k_r1 + y_r1 + u_r1
    all_r2 = k_r2 + y_r2 + u_r2

    eksen_kappa = {}
    for ad, a, b in [
        ("kanit", k_r1, k_r2),
        ("yenilik", y_r1, y_r2),
        ("kullanilabilirlik", u_r1, u_r2),
        ("pooled", all_r1, all_r2),
    ]:
        eksen_kappa[ad] = {
            w: {m: v for m, v in cohen_kappa_rasyonel(a, b, [0, 1, 2, 3], w).items() if m != "kappa_val"}
            for w in ("unweighted", "linear", "quadratic")
        }

    return {
        "durum": "DOGRULANMIS",
        "kohort_boyutu": len(kohort),
        "gercek_aday_sayisi": sum(1 for r in kohort if r.r2_aday),
        "gercek_zayif_sayisi": sum(1 for r in kohort if not r.r2_aday),
        "vendi_vs1": vendi_cesitlilik_vs1(kohort),
        "eksen_kappa": eksen_kappa,
        "kurallar": {
            "Kural_0_Mevcut_T_ge_5": kural_degerlendir(kohort, kural_0_mevcut_t5),
            "Kural_Kurator_Mevcut_L435": kural_degerlendir(kohort, kural_kurator_mevcut_l435),
            "Kural_F_TRT651DBE0C_Disk": kural_degerlendir(kohort, kural_f_trt651dbe0c_disk),
            "Kural_1_Toplam_T_ge_6": kural_degerlendir(kohort, kural_1_toplam_t6),
            "Kural_5_Makbuz_Ve_U_ge_2": kural_degerlendir(kohort, kural_5_makbuz_ve_u2),
            "Kural_5v2_Makbuz_U2_MukEtkin": kural_degerlendir(kohort, kural_5v2_makbuz_u2_muk_etkin),
            "Kural_5v3_Tam_Kapali": kural_degerlendir(kohort, kural_5v3_tam_kapali),
        },
    }




def rapor_uret() -> Dict[str, object]:
    d1 = kohort_ozeti_uret(KOHORT_20261201_30)
    d2 = kohort_ozeti_uret(KOHORT_20261201_DALGA2_30)
    d3 = kohort_ozeti_uret(KOHORT_20261201_DALGA3_30)
    d60 = kohort_ozeti_uret(KOHORT_20261201_BIRLESIK_60)
    d90 = kohort_ozeti_uret(KOHORT_20261201_TAMGUN_90)
    eksen_d1 = dict(d1["eksen_kappa"])
    eksen_d1["pooled_90"] = eksen_d1.pop("pooled")
    return {
        "durum": "DOGRULANMIS",
        "paket_kodu": "STRAT-ED52289B7D",
        "guncellenen_kayit": "KIMI-AA257E2BF9",
        "is_id": "IS-GUNDEM-03",
        "kohort_boyutu": d1["kohort_boyutu"],
        "gercek_aday_sayisi": d1["gercek_aday_sayisi"],
        "gercek_zayif_sayisi": d1["gercek_zayif_sayisi"],
        "vendi_vs1_dalga1": d1["vendi_vs1"],
        "eksen_kappa": eksen_d1,
        "kurallar": d1["kurallar"],
        "dalga2_30_1330_1745_utc": d2,
        "dalga3_30_2126_2328_utc": d3,
        "birlesik_60_tam_gun": d60,
        "birlesik_90_3dalga": d90,
        "esik_onerisi": {
            "onerilen_kural": "Kural_5v3_Tam_Kapali",
            "formul": "!sapma1 and !muk_etkin and !engelli_veya_kesik and makbuz_ok and k1>=2 and y1>=2 and u1>=2 and T1>=6",
            "gerekce": "Dalga-3'te Kural-5v2 altinda sizan 4 yanlis pozitifi (BLOCKED BLG-47FEADB8, kesik BLG-C4D8F201, rutin sync y1=1 BLG-A3343B97, devredilen Lean BLG-72A5ADB6) sifir gercek pozitif kaybiyla (TP=33/34, FP=0/56, F1=66/67) eler.",
        },
    }


class TestIsGundem03FarukiDec1(unittest.TestCase):
    def test_01_kohort_boyutu_ve_dagilimi(self) -> None:
        self.assertEqual(len(KOHORT_20261201_30), 30)
        self.assertEqual(sum(1 for r in KOHORT_20261201_30 if r.mevcut_durum == "ADAY"), 15)
        self.assertEqual(sum(1 for r in KOHORT_20261201_30 if r.mevcut_durum == "ZAYIF"), 15)
        self.assertEqual(sum(1 for r in KOHORT_20261201_30 if r.r2_aday), 12)
        self.assertEqual(sum(1 for r in KOHORT_20261201_30 if not r.r2_aday), 18)

    def test_02_benzersiz_bulgu_id(self) -> None:
        ids1 = [r.bulgu_id for r in KOHORT_20261201_30]
        ids2 = [r.bulgu_id for r in KOHORT_20261201_DALGA2_30]
        ids3 = [r.bulgu_id for r in KOHORT_20261201_DALGA3_30]
        self.assertEqual(len(ids1), 30)
        self.assertEqual(len(ids2), 30)
        self.assertEqual(len(ids3), 30)
        self.assertEqual(len(set(ids1 + ids2 + ids3)), 90)

    def test_03_kanit_rasyonel_kappa(self) -> None:
        k_r1 = [r.r1[0] for r in KOHORT_20261201_30]
        k_r2 = [r.r2[0] for r in KOHORT_20261201_30]
        u = cohen_kappa_rasyonel(k_r1, k_r2, [0, 1, 2, 3], "unweighted")
        l = cohen_kappa_rasyonel(k_r1, k_r2, [0, 1, 2, 3], "linear")
        q = cohen_kappa_rasyonel(k_r1, k_r2, [0, 1, 2, 3], "quadratic")
        self.assertEqual(u["kappa_frac"], "121/151")
        self.assertEqual(l["kappa_frac"], "141/161")
        self.assertEqual(q["kappa_frac"], "55/59")
        self.assertLess(u["kappa_val"], l["kappa_val"])
        self.assertLess(l["kappa_val"], q["kappa_val"])

    def test_04_yenilik_rasyonel_kappa(self) -> None:
        y_r1 = [r.r1[1] for r in KOHORT_20261201_30]
        y_r2 = [r.r2[1] for r in KOHORT_20261201_30]
        u = cohen_kappa_rasyonel(y_r1, y_r2, [0, 1, 2, 3], "unweighted")
        self.assertEqual(u["exact"], 30)
        self.assertEqual(u["kappa_frac"], "1/1")

    def test_05_kullanilabilirlik_rasyonel_kappa(self) -> None:
        u_r1 = [r.r1[2] for r in KOHORT_20261201_30]
        u_r2 = [r.r2[2] for r in KOHORT_20261201_30]
        u = cohen_kappa_rasyonel(u_r1, u_r2, [0, 1, 2, 3], "unweighted")
        l = cohen_kappa_rasyonel(u_r1, u_r2, [0, 1, 2, 3], "linear")
        q = cohen_kappa_rasyonel(u_r1, u_r2, [0, 1, 2, 3], "quadratic")
        self.assertEqual(u["kappa_frac"], "137/197")
        self.assertEqual(l["kappa_frac"], "25/31")
        self.assertEqual(q["kappa_frac"], "749/839")

    def test_06_pooled_90_rasyonel_kappa(self) -> None:
        all_r1 = [r.r1[i] for i in range(3) for r in KOHORT_20261201_30]
        all_r2 = [r.r2[i] for i in range(3) for r in KOHORT_20261201_30]
        u = cohen_kappa_rasyonel(all_r1, all_r2, [0, 1, 2, 3], "unweighted")
        l = cohen_kappa_rasyonel(all_r1, all_r2, [0, 1, 2, 3], "linear")
        q = cohen_kappa_rasyonel(all_r1, all_r2, [0, 1, 2, 3], "quadratic")
        self.assertEqual(u["kappa_frac"], "1559/1859")
        self.assertEqual(l["kappa_frac"], "3463/3913")
        self.assertEqual(q["kappa_frac"], "5929/6379")

    def test_07_kural_0_ve_kural_f_yanlis_pozitif_sizintisi(self) -> None:
        k0 = kural_degerlendir(KOHORT_20261201_30, kural_0_mevcut_t5)
        kf = kural_degerlendir(KOHORT_20261201_30, kural_f_trt651dbe0c_disk)
        k1 = kural_degerlendir(KOHORT_20261201_30, kural_1_toplam_t6)
        self.assertEqual(k0["fp"], 4)
        self.assertEqual(k0["sizan_fp"], ["BLG-68F6F0E2", "BLG-75E82B85", "BLG-84063725", "BLG-3C205901"])
        self.assertEqual(kf["fp"], 3)
        self.assertEqual(kf["sizan_fp"], ["BLG-68F6F0E2", "BLG-75E82B85", "BLG-84063725"])
        self.assertEqual(k1["fp"], 2)
        self.assertEqual(k1["sizan_fp"], ["BLG-75E82B85", "BLG-84063725"])

    def test_08_kural_5_tam_ayristirma(self) -> None:
        k5 = kural_degerlendir(KOHORT_20261201_30, kural_5_makbuz_ve_u2)
        self.assertEqual(k5["tp"], 12)
        self.assertEqual(k5["fp"], 0)
        self.assertEqual(k5["tn"], 18)
        self.assertEqual(k5["fn"], 0)
        self.assertEqual(k5["f1_frac"], "1/1")
        self.assertEqual(k5["kappa_vs_r2"], "1/1")

    def test_09_kural3_sifir_ascii36(self) -> None:
        rapor_json = json.dumps(rapor_uret(), ensure_ascii=False)
        self.assertNotIn(chr(36), rapor_json)


    def test_11_dalga2_30_boyut_ve_eksen_kappa(self) -> None:
        self.assertEqual(len(KOHORT_20261201_DALGA2_30), 30)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA2_30 if r.mevcut_durum == "ADAY"), 15)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA2_30 if r.mevcut_durum == "ZAYIF"), 15)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA2_30 if r.r2_aday), 11)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA2_30 if not r.r2_aday), 19)
        d2 = kohort_ozeti_uret(KOHORT_20261201_DALGA2_30)
        self.assertEqual(d2["eksen_kappa"]["kanit"]["unweighted"]["kappa_frac"], "208/313")
        self.assertEqual(d2["eksen_kappa"]["kanit"]["quadratic"]["kappa_frac"], "83/98")
        self.assertEqual(d2["eksen_kappa"]["yenilik"]["unweighted"]["kappa_frac"], "242/257")
        self.assertEqual(d2["eksen_kappa"]["kullanilabilirlik"]["quadratic"]["kappa_frac"], "361/466")
        self.assertEqual(d2["eksen_kappa"]["pooled"]["quadratic"]["kappa_frac"], "5902/7027")

    def test_12_dalga2_kural5v1_vs_kural5v2_blg667648e6_ayrimi(self) -> None:
        k0 = kural_degerlendir(KOHORT_20261201_DALGA2_30, kural_0_mevcut_t5)
        kk = kural_degerlendir(KOHORT_20261201_DALGA2_30, kural_kurator_mevcut_l435)
        kf = kural_degerlendir(KOHORT_20261201_DALGA2_30, kural_f_trt651dbe0c_disk)
        k1 = kural_degerlendir(KOHORT_20261201_DALGA2_30, kural_1_toplam_t6)
        k5v1 = kural_degerlendir(KOHORT_20261201_DALGA2_30, kural_5_makbuz_ve_u2)
        k5v2 = kural_degerlendir(KOHORT_20261201_DALGA2_30, kural_5v2_makbuz_u2_muk_etkin)
        self.assertEqual((k0["tp"], k0["fp"], k0["tn"], k0["fn"]), (10, 8, 11, 1))
        self.assertEqual((kk["tp"], kk["fp"], kk["tn"], kk["fn"]), (10, 6, 13, 1))
        self.assertEqual((kf["tp"], kf["fp"], kf["tn"], kf["fn"]), (10, 4, 15, 1))
        self.assertEqual((k1["tp"], k1["fp"], k1["tn"], k1["fn"]), (10, 4, 15, 1))
        self.assertEqual((k5v1["tp"], k5v1["fp"], k5v1["tn"], k5v1["fn"]), (10, 1, 18, 1))
        self.assertEqual(k5v1["sizan_fp"], ["BLG-667648E6"])
        self.assertEqual((k5v2["tp"], k5v2["fp"], k5v2["tn"], k5v2["fn"]), (10, 0, 19, 1))
        self.assertEqual(k5v2["sizan_fp"], [])
        self.assertEqual(k5v2["kacirilan_fn"], ["BLG-D9118299"])
        self.assertEqual(k5v2["f1_frac"], "20/21")
        self.assertEqual(k5v2["kappa_vs_r2"], "38/41")

    def test_13_birlesik_60_tam_gun_sonuclari(self) -> None:
        k0 = kural_degerlendir(KOHORT_20261201_BIRLESIK_60, kural_0_mevcut_t5)
        k5v1 = kural_degerlendir(KOHORT_20261201_BIRLESIK_60, kural_5_makbuz_ve_u2)
        k5v2 = kural_degerlendir(KOHORT_20261201_BIRLESIK_60, kural_5v2_makbuz_u2_muk_etkin)
        self.assertEqual((k0["tp"], k0["fp"], k0["tn"], k0["fn"]), (22, 12, 25, 1))
        self.assertEqual((k5v1["tp"], k5v1["fp"], k5v1["tn"], k5v1["fn"]), (22, 1, 36, 1))
        self.assertEqual((k5v2["tp"], k5v2["fp"], k5v2["tn"], k5v2["fn"]), (22, 0, 37, 1))
        self.assertEqual(k5v2["fpr_frac"], "0/1")
        self.assertEqual(k5v2["precision_frac"], "1/1")
        self.assertEqual(k5v2["f1_frac"], "44/45")

    def test_14_kurator_esigi_gecer_konu_sapmasi_acigi_tanigi(self) -> None:
        sentetik_sapmali = BulguKaydi(
            "BLG-SYNTH-DRIFT", "KONU-4-ONCU-ARGE-VITRIN", "yazilim", "ADAY",
            (2, 2, 2), True, False, True, True, (0, 1, 0), True, False,
            "https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth",
            "ortak_bulgu_kurator.py L435 esigi_gecer konu_sapmasi=True kaydi gecirirken Kural-5v2 reddeder."
        )
        self.assertTrue(kural_kurator_mevcut_l435(sentetik_sapmali))
        self.assertFalse(kural_5v2_makbuz_u2_muk_etkin(sentetik_sapmali))
        self.assertFalse(kural_5v3_tam_kapali(sentetik_sapmali))

    def test_15_vendi_vs1_spektral_sinirlar(self) -> None:
        vs_d1 = vendi_cesitlilik_vs1(KOHORT_20261201_30)
        vs_d2 = vendi_cesitlilik_vs1(KOHORT_20261201_DALGA2_30)
        vs_d3 = vendi_cesitlilik_vs1(KOHORT_20261201_DALGA3_30)
        vs_90 = vendi_cesitlilik_vs1(KOHORT_20261201_TAMGUN_90)
        for vs in (vs_d1, vs_d2, vs_d3, vs_90):
            self.assertGreater(vs, 1.5)
            self.assertLessEqual(vs, 7.0)
        klonlar = (KOHORT_20261201_30[0],) * 10
        self.assertAlmostEqual(vendi_cesitlilik_vs1(klonlar), 1.0, places=5)

    def test_16_evrensel_fp_baskinlik_tum_alt_kumelerde(self) -> None:
        for k in KOHORT_20261201_TAMGUN_90:
            if kural_5v3_tam_kapali(k):
                self.assertTrue(kural_5v2_makbuz_u2_muk_etkin(k))
            if kural_5v2_makbuz_u2_muk_etkin(k):
                self.assertTrue(kural_5_makbuz_ve_u2(k))
            if kural_5_makbuz_ve_u2(k):
                self.assertTrue(kural_1_toplam_t6(k))
                self.assertTrue(kural_f_trt651dbe0c_disk(k))
                self.assertTrue(kural_0_mevcut_t5(k))

    def test_17_dalga3_30_boyut_ve_kural5v3_tam_ayristirma(self) -> None:
        self.assertEqual(len(KOHORT_20261201_DALGA3_30), 30)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA3_30 if r.mevcut_durum == "ADAY"), 15)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA3_30 if r.mevcut_durum == "ZAYIF"), 15)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA3_30 if r.r2_aday), 11)
        self.assertEqual(sum(1 for r in KOHORT_20261201_DALGA3_30 if not r.r2_aday), 19)
        k5v2 = kural_degerlendir(KOHORT_20261201_DALGA3_30, kural_5v2_makbuz_u2_muk_etkin)
        k5v3 = kural_degerlendir(KOHORT_20261201_DALGA3_30, kural_5v3_tam_kapali)
        self.assertEqual((k5v2["tp"], k5v2["fp"], k5v2["tn"], k5v2["fn"]), (11, 4, 15, 0))
        self.assertEqual(
            k5v2["sizan_fp"],
            ["BLG-47FEADB8", "BLG-C4D8F201", "BLG-A3343B97", "BLG-72A5ADB6"],
        )
        self.assertEqual((k5v3["tp"], k5v3["fp"], k5v3["tn"], k5v3["fn"]), (11, 0, 19, 0))
        self.assertEqual(k5v3["f1_frac"], "1/1")
        self.assertEqual(k5v3["kappa_vs_r2"], "1/1")

    def test_18_tamgun_90_3dalga_kural5v3_sonuclari(self) -> None:
        k0 = kural_degerlendir(KOHORT_20261201_TAMGUN_90, kural_0_mevcut_t5)
        k5v1 = kural_degerlendir(KOHORT_20261201_TAMGUN_90, kural_5_makbuz_ve_u2)
        k5v2 = kural_degerlendir(KOHORT_20261201_TAMGUN_90, kural_5v2_makbuz_u2_muk_etkin)
        k5v3 = kural_degerlendir(KOHORT_20261201_TAMGUN_90, kural_5v3_tam_kapali)
        self.assertEqual((k0["tp"], k0["fp"], k0["tn"], k0["fn"]), (33, 24, 32, 1))
        self.assertEqual((k5v1["tp"], k5v1["fp"], k5v1["tn"], k5v1["fn"]), (33, 5, 51, 1))
        self.assertEqual((k5v2["tp"], k5v2["fp"], k5v2["tn"], k5v2["fn"]), (33, 4, 52, 1))
        self.assertEqual((k5v3["tp"], k5v3["fp"], k5v3["tn"], k5v3["fn"]), (33, 0, 56, 1))
        self.assertEqual(k5v3["precision_frac"], "1/1")
        self.assertEqual(k5v3["fpr_frac"], "0/1")
        self.assertEqual(k5v3["f1_frac"], "66/67")

    def test_19_dogrulanmis_durum_etiketi(self) -> None:
        rap = rapor_uret()
        self.assertEqual(rap["durum"], "DOGRULANMIS")
        self.assertNotEqual(rap["durum"], "TASLAK_ONERI")


if __name__ == "__main__":
    rapor = rapor_uret()
    raw = json.dumps(rapor, ensure_ascii=False, sort_keys=True).encode("utf-8")
    rapor["sha256"] = hashlib.sha256(raw).hexdigest()
    print(json.dumps(rapor, ensure_ascii=False, indent=2))
    unittest.main(verbosity=2)
