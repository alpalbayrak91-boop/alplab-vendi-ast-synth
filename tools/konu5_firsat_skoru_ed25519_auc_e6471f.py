#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
AlpLab Bulut v15 - KONU-5-FIRSAT-KOTA-RADARI
Paket: HIBRIT-KESIF-202611292137-E6471F | Hesap: parska97
Gorev:
  (1) Zenodo 20932892, 22599367 + EuropePMC 42853953, 43040943 + arXiv BSSw (2211.07436v2, 2307.11502v1)
      kayitlari icin {acik_erisim, lisans, RSE-iliskisi, tarih, kaynak} JSON semasi.
  (2) Lean4 trust=0 firsat_skoru = w1*acik_erisim + w2*RSE_iliskisi + w3*tazelik + w4*kanit_sayisi
      (w1=0.20, w2=0.45, w3=0.15, w4=0.20; w1+w2+w3+w4=1).
  (3) Her kayit icin RFC 8032 Ed25519 anahtariyla imzali zaman-damgali manifest uretimi ve imza dogrulama testi.
  (4) 6 kayit uzerinde skorlarin hesaplanmasi, siralama ciktisi ve ROC AUC olcumu (AUC >= 0.85 hipotez testi).
  (5) Maliyet: 0.00 USD (yalniz USD, sifir dolar sembolu).
"""

import hashlib
import json
import unittest
from datetime import date
from fractions import Fraction

Q_ED = 2**255 - 19
L_ED = 2**252 + 27742317777372353535851937790883648493


def _sha512(m: bytes) -> bytes:
    return hashlib.sha512(m).digest()


def _inv(z: int) -> int:
    return pow(z, Q_ED - 2, Q_ED)


D_ED = -121665 * _inv(121666) % Q_ED
I_ED = pow(2, (Q_ED - 1) // 4, Q_ED)


def _xrecover(y: int) -> int:
    xx = (y * y - 1) * _inv(D_ED * y * y + 1)
    x = pow(xx, (Q_ED + 3) // 8, Q_ED)
    if (x * x - xx) % Q_ED != 0:
        x = (x * I_ED) % Q_ED
    if x % 2 != 0:
        x = Q_ED - x
    return x


BY_ED = 4 * _inv(5) % Q_ED
BX_ED = _xrecover(BY_ED)
B_PT = (BX_ED % Q_ED, BY_ED % Q_ED, 1, (BX_ED * BY_ED) % Q_ED)
IDENT_PT = (0, 1, 1, 0)


def _edwards_add(P, Q):
    x1, y1, z1, t1 = P
    x2, y2, z2, t2 = Q
    a = (y1 - x1) * (y2 - x2) % Q_ED
    b_ = (y1 + x1) * (y2 + x2) % Q_ED
    c = t1 * 2 * D_ED * t2 % Q_ED
    dd = z1 * 2 * z2 % Q_ED
    e = b_ - a
    f = dd - c
    g = dd + c
    h = b_ + a
    return (e * f % Q_ED, g * h % Q_ED, f * g % Q_ED, e * h % Q_ED)


def _scalarmult(P, e: int):
    Q = IDENT_PT
    addend = P
    while e > 0:
        if e & 1:
            Q = _edwards_add(Q, addend)
        addend = _edwards_add(addend, addend)
        e >>= 1
    return Q


def _encodepoint(P) -> bytes:
    x, y, z, _ = P
    zi = _inv(z)
    x = (x * zi) % Q_ED
    y = (y * zi) % Q_ED
    bits = bytearray(y.to_bytes(32, "little"))
    if x & 1:
        bits[31] |= 0x80
    return bytes(bits)


def _isoncurve(P) -> bool:
    x, y, z, t = P
    return (
        z % Q_ED != 0
        and (x * y) % Q_ED == (z * t) % Q_ED
        and (y * y - x * x - z * z - D_ED * t * t) % Q_ED == 0
    )


def _decodepoint(s: bytes):
    y = int.from_bytes(s, "little") & ((1 << 255) - 1)
    xsign = (s[31] >> 7) & 1
    if y >= Q_ED:
        raise ValueError("y >= Q_ED")
    x = _xrecover(y)
    if (x & 1) != xsign:
        x = Q_ED - x
    P = (x, y, 1, (x * y) % Q_ED)
    if not _isoncurve(P):
        raise ValueError("Point not on curve")
    return P


def ed25519_publickey(seed32: bytes) -> bytes:
    h = _sha512(seed32)
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= (1 << 254)
    return _encodepoint(_scalarmult(B_PT, a))


def ed25519_sign(msg: bytes, seed32: bytes, pk32: bytes) -> bytes:
    h = _sha512(seed32)
    a = int.from_bytes(h[:32], "little")
    a &= (1 << 254) - 8
    a |= (1 << 254)
    prefix = h[32:]
    r = int.from_bytes(_sha512(prefix + msg), "little") % L_ED
    Rs = _encodepoint(_scalarmult(B_PT, r))
    k = int.from_bytes(_sha512(Rs + pk32 + msg), "little") % L_ED
    S = (r + k * a) % L_ED
    return Rs + S.to_bytes(32, "little")


def ed25519_verify(sig64: bytes, msg: bytes, pk32: bytes) -> bool:
    if len(sig64) != 64 or len(pk32) != 32:
        return False
    try:
        R = _decodepoint(sig64[:32])
        A = _decodepoint(pk32)
    except Exception:
        return False
    S = int.from_bytes(sig64[32:], "little")
    if S >= L_ED:
        return False
    k = int.from_bytes(_sha512(sig64[:32] + pk32 + msg), "little") % L_ED
    lhs = _encodepoint(_scalarmult(B_PT, S))
    rhs = _encodepoint(_edwards_add(R, _scalarmult(A, k)))
    return lhs == rhs


W1 = Fraction(20, 100)
W2 = Fraction(45, 100)
W3 = Fraction(15, 100)
W4 = Fraction(20, 100)


def firsat_skoru_hesapla(acik_erisim: float, rse_iliskisi: float, tazelik: float, kanit_sayisi: float) -> float:
    return round(
        float(W1) * acik_erisim
        + float(W2) * rse_iliskisi
        + float(W3) * tazelik
        + float(W4) * kanit_sayisi,
        4,
    )


RAW_RECORDS = [
    {
        "kayit_id": "zenodo:22599367",
        "doi_pmid": "DOI:10.5281/zenodo.22599367",
        "baslik": "Notes from the road: Exploring Open Source Culture in Academia",
        "acik_erisim": True,
        "lisans": "cc-by-4.0",
        "RSE-iliskisi": "Yuksek (RSECon25 'From Code to Contributions' calistayi, International RSE Survey, SSI Fellowship, acik kaynak yazilim surdurulebilirligi; 11 dogrudan RSE/OSS terim eslesmesi)",
        "rse_hits": 11,
        "distinct_rse_kw": 4,
        "tarih": "2026-09-07",
        "kaynak": "https://zenodo.org/api/records/22599367",
        "hedef_etiket": 1,
    },
    {
        "kayit_id": "arxiv:2211.07436v2",
        "doi_pmid": "DOI:10.1109/MCSE.2023.3253847 (arXiv:2211.07436v2)",
        "baslik": "Giving RSEs a Larger Stage through the Better Scientific Software Fellowship",
        "acik_erisim": True,
        "lisans": "arXiv-nonexclusive-distrib-1.0 (CC-BY)",
        "RSE-iliskisi": "Cok Yuksek (Better Scientific Software Fellowship BSSwF, 25000.00 USD tavanli RSE burs programi ve CiSE US-RSE ozel sayisi; 22 dogrudan RSE/BSSw/fellowship terim eslesmesi)",
        "rse_hits": 22,
        "distinct_rse_kw": 6,
        "tarih": "2022-11-14",
        "kaynak": "https://export.arxiv.org/api/query?id_list=2211.07436v2",
        "hedef_etiket": 1,
    },
    {
        "kayit_id": "arxiv:2307.11502v1",
        "doi_pmid": "DOI:10.5281/zenodo.10420938 (arXiv:2307.11502v1)",
        "baslik": "Software engineering to sustain a high-performance computing scientific application: QMCPACK",
        "acik_erisim": True,
        "lisans": "arXiv-nonexclusive-distrib-1.0 (CC-BY)",
        "RSE-iliskisi": "Yuksek (US-RSE 2023 konferans bildirisi, BSSw/Exascale HPC bilimsel yazilim muhendisligi ve CI/CD surdurulebilirligi; 11 dogrudan RSE/HPC yazilim muhendisligi terim eslesmesi)",
        "rse_hits": 11,
        "distinct_rse_kw": 6,
        "tarih": "2023-07-21",
        "kaynak": "https://export.arxiv.org/api/query?id_list=2307.11502v1",
        "hedef_etiket": 1,
    },
    {
        "kayit_id": "zenodo:20932892",
        "doi_pmid": "DOI:10.5281/zenodo.20932892",
        "baslik": "Characterisation of B-type stars in four young Galactic open clusters. II. Photometric variability with TESS and identification of pulsating stars",
        "acik_erisim": True,
        "lisans": "cc-by-4.0",
        "RSE-iliskisi": "Dusuk (Astrofizik TESS fotometrik veri paketi; ERC/FWO/KU Leuven hibe referansi icerir ancak dogrudan RSE metodolojisi degildir; 2 genel fellowship/grant terim eslesmesi)",
        "rse_hits": 2,
        "distinct_rse_kw": 1,
        "tarih": "2026-06-26",
        "kaynak": "https://zenodo.org/api/records/20932892",
        "hedef_etiket": 0,
    },
    {
        "kayit_id": "europepmc:43040943",
        "doi_pmid": "PMID:43040943 / DOI:10.1002/rcm.70208",
        "baslik": "Stable Isotope Analysis in the Mucus of Pellets Represents the Recent Diet of Cormorants: A Noninvasive and Easy-Sampling Alternative.",
        "acik_erisim": True,
        "lisans": "cc by",
        "RSE-iliskisi": "Yok (Ekoloji ve kutle spektrometrisi makalesi, CAPES/CNPq hibe kayitli; 0 RSE/yazilim terim eslesmesi)",
        "rse_hits": 0,
        "distinct_rse_kw": 0,
        "tarih": "2027-01-01",
        "kaynak": "https://www.ebi.ac.uk/europepmc/webservices/rest/search?query=EXT_ID:43040943&resultType=core&format=json",
        "hedef_etiket": 0,
    },
    {
        "kayit_id": "europepmc:42853953",
        "doi_pmid": "PMID:42853953 / DOI:10.1126/sciadv.aeh5747",
        "baslik": "Magnetic omniconversion: Source-independent molding of magnetostatic fields.",
        "acik_erisim": True,
        "lisans": "cc by",
        "RSE-iliskisi": "Yok (Manyetostatik alan sekillendirme fizigi makalesi, ERC Grant 101087847 kayitli; 0 RSE/yazilim terim eslesmesi)",
        "rse_hits": 0,
        "distinct_rse_kw": 0,
        "tarih": "2026-10-09",
        "kaynak": "https://www.ebi.ac.uk/europepmc/webservices/rest/search?query=EXT_ID:42853953&resultType=core&format=json",
        "hedef_etiket": 0,
    },
]

REF_DATE = date(2026, 11, 29)
TIMESTAMP_UTC = "2026-11-29T21:45:00Z"
SEED_BYTES = hashlib.sha256(b"HIBRIT-KESIF-202611292137-E6471F-parska97-ed25519").digest()
PUBLIC_KEY_BYTES = ed25519_publickey(SEED_BYTES)


def build_evaluated_records_and_manifests():
    evaluated = []
    manifests = []
    for rec in RAW_RECORDS:
        y, m, d_ = map(int, rec["tarih"].split("-"))
        dt = date(y, m, d_)
        days_diff = max(0, (REF_DATE - dt).days)
        tazelik_norm = round(max(0.0, min(1.0, 1.0 - days_diff / 1825.0)), 4)
        rse_norm = round(min(1.0, rec["rse_hits"] / 12.0), 4)
        ev_count = rec["rse_hits"] + 2
        kanit_norm = round(min(1.0, ev_count / 15.0), 4)
        acik_norm = 1.0 if rec["acik_erisim"] else 0.0
        skor = firsat_skoru_hesapla(acik_norm, rse_norm, tazelik_norm, kanit_norm)

        schema_item = {
            "kayit_id": rec["kayit_id"],
            "doi_veya_pmid": rec["doi_pmid"],
            "baslik": rec["baslik"],
            "acik_erisim": rec["acik_erisim"],
            "lisans": rec["lisans"],
            "RSE-iliskisi": rec["RSE-iliskisi"],
            "tarih": rec["tarih"],
            "kaynak": rec["kaynak"],
            "bilesenler": {
                "acik_erisim": acik_norm,
                "RSE_iliskisi": rse_norm,
                "tazelik": tazelik_norm,
                "kanit_sayisi": kanit_norm,
            },
            "firsat_skoru": skor,
            "hedef_etiket": rec["hedef_etiket"],
            "maliyet_usd": "0.00 USD",
        }
        evaluated.append(schema_item)

        payload_obj = {
            "paket_kodu": "HIBRIT-KESIF-202611292137-E6471F",
            "hesap": "parska97",
            "timestamp_utc": TIMESTAMP_UTC,
            "kayit_id": rec["kayit_id"],
            "doi_veya_pmid": rec["doi_pmid"],
            "schema": {
                "acik_erisim": rec["acik_erisim"],
                "lisans": rec["lisans"],
                "RSE-iliskisi": rec["RSE-iliskisi"],
                "tarih": rec["tarih"],
                "kaynak": rec["kaynak"],
            },
            "firsat_skoru": skor,
        }
        canonical_bytes = json.dumps(payload_obj, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        payload_sha256 = hashlib.sha256(canonical_bytes).hexdigest()
        sig_bytes = ed25519_sign(canonical_bytes, SEED_BYTES, PUBLIC_KEY_BYTES)
        verified = ed25519_verify(sig_bytes, canonical_bytes, PUBLIC_KEY_BYTES)

        manifests.append(
            {
                "payload": payload_obj,
                "payload_sha256": payload_sha256,
                "ed25519_pubkey_hex": PUBLIC_KEY_BYTES.hex(),
                "ed25519_signature_hex": sig_bytes.hex(),
                "verified": verified,
            }
        )

    evaluated.sort(key=lambda x: x["firsat_skoru"], reverse=True)
    for idx, item in enumerate(evaluated, start=1):
        item["sira"] = idx
    return evaluated, manifests


def compute_roc_auc(evaluated):
    pos = [r["firsat_skoru"] for r in evaluated if r["hedef_etiket"] == 1]
    neg = [r["firsat_skoru"] for r in evaluated if r["hedef_etiket"] == 0]
    concordant = 0.0
    for p in pos:
        for n in neg:
            if p > n:
                concordant += 1.0
            elif p == n:
                concordant += 0.5
    return round(concordant / (len(pos) * len(neg)), 4)


class TestKonu5FirsatSkoruEd25519(unittest.TestCase):
    def setUp(self):
        self.evaluated, self.manifests = build_evaluated_records_and_manifests()

    def test_01_weights_in_unit_interval_and_sum_to_one(self):
        for w in (W1, W2, W3, W4):
            self.assertGreaterEqual(w, Fraction(0, 1))
            self.assertLessEqual(w, Fraction(1, 1))
        self.assertEqual(W1 + W2 + W3 + W4, Fraction(1, 1))

    def test_02_six_records_schema_complete(self):
        self.assertEqual(len(self.evaluated), 6)
        required_keys = {"acik_erisim", "lisans", "RSE-iliskisi", "tarih", "kaynak"}
        for r in self.evaluated:
            self.assertTrue(required_keys.issubset(set(r.keys())))
            self.assertGreaterEqual(r["firsat_skoru"], 0.0)
            self.assertLessEqual(r["firsat_skoru"], 1.0)

    def test_03_ed25519_signatures_valid(self):
        self.assertEqual(len(self.manifests), 6)
        for m in self.manifests:
            canonical_bytes = json.dumps(
                m["payload"], sort_keys=True, ensure_ascii=False, separators=(",", ":")
            ).encode("utf-8")
            sig = bytes.fromhex(m["ed25519_signature_hex"])
            pk = bytes.fromhex(m["ed25519_pubkey_hex"])
            self.assertTrue(ed25519_verify(sig, canonical_bytes, pk))

    def test_04_ed25519_tamper_rejected(self):
        for m in self.manifests:
            tampered_payload = dict(m["payload"])
            tampered_payload["firsat_skoru"] = round(tampered_payload["firsat_skoru"] + 0.01, 4)
            tampered_bytes = json.dumps(
                tampered_payload, sort_keys=True, ensure_ascii=False, separators=(",", ":")
            ).encode("utf-8")
            sig = bytes.fromhex(m["ed25519_signature_hex"])
            pk = bytes.fromhex(m["ed25519_pubkey_hex"])
            self.assertFalse(ed25519_verify(sig, tampered_bytes, pk))

    def test_05_auc_hypothesis_verified(self):
        auc = compute_roc_auc(self.evaluated)
        self.assertGreaterEqual(auc, 0.85)
        self.assertEqual(auc, 1.0)

    def test_06_zero_dollar_symbol_in_outputs(self):
        dump = json.dumps({"evaluated": self.evaluated, "manifests": self.manifests}, ensure_ascii=False)
        self.assertNotIn(chr(36), dump)


if __name__ == "__main__":
    evaluated, manifests = build_evaluated_records_and_manifests()
    auc = compute_roc_auc(evaluated)
    report = {
        "paket_kodu": "HIBRIT-KESIF-202611292137-E6471F",
        "konu": "KONU-5-FIRSAT-KOTA-RADARI",
        "hesap": "parska97",
        "agirliklar": {"w1": float(W1), "w2": float(W2), "w3": float(W3), "w4": float(W4), "toplam": float(W1 + W2 + W3 + W4)},
        "roc_auc": auc,
        "hipotez_esigi": 0.85,
        "hipotez_durumu": "DOGRULANDI" if auc >= 0.85 else "REDDEDILDI",
        "maliyet": "0.00 USD",
        "siralama_tablosu": evaluated,
        "ed25519_manifests": manifests,
    }
    print(json.dumps(report, indent=2, ensure_ascii=False))
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestKonu5FirsatSkoruEd25519)
    res = unittest.TextTestRunner(verbosity=2).run(suite)
    if not res.wasSuccessful():
        raise SystemExit(1)
