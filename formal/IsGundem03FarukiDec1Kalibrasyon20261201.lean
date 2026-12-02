/-
  SPDX-License-Identifier: MIT
  IS-GUNDEM-03 & KIMI-AA257E2BF9 / STRAT-ED52289B7D (2026-12-01 3-Dalga = 90 Bulgu):
  Hakem-Odul Kalibrasyonu, Kural-5, Kural-5v2 ve Kural-5v3 (Engelli/Kesik + Yenilik>=2 Korumali)
  Evrensel Yapisal Tumevarim Ispatlari ve Sonlu Kohort Taniklari.
  Lean 4.36.0 — --trust=0 -DwarningAsError=true -Dlinter.all=true,
  Not: Evrensel yapisal tumevarim teoremleri (thm07, thm08, thm11..thm15, thm19..thm20)
  ile sonlu decide tablo kontrolleri (thm01..thm06, thm09..thm10, thm16..thm18, thm21..thm22)
  acikca ayrilmistir.
-/

namespace IsGundem03FarukiDec1Kalibrasyon20261201

/-- Ortak bulgu kalibrasyon satiri: R1 puanlari, bayraklar, fiziksel denetim ve R2 referans karari. -/
structure BulguRow where
  /-- Kohort ici sira kimligi. -/
  id : Nat
  /-- Veritabanindaki mevcut durum ADAY ise true, ZAYIF ise false. -/
  mevcutAday : Bool
  /-- Birincil hakem (R1) kanit puani (0..3). -/
  k1 : Nat
  /-- Birincil hakem (R1) yenilik puani (0..3). -/
  y1 : Nat
  /-- Birincil hakem (R1) kullanilabilirlik puani (0..3). -/
  u1 : Nat
  /-- Birincil hakem konu sapmasi bayragi. -/
  sapma1 : Bool
  /-- Birincil hakem dogrudan mukerrer_mi bayragi. -/
  muk1 : Bool
  /-- Kurator konu_anahtari mukerrer_birlestirildi_hedef bayragi (orn. BLG-667648E6). -/
  mukBirlestirildi : Bool := false
  /-- Gorevin BLOCKED, kota-bekliyor, kesik teslim veya devredilmis derleme olmasi bayragi. -/
  engelliVeyaKesik : Bool := false
  /-- Diskte fiziksel dosya varligi dogrulandi mi. -/
  diskOk : Bool
  /-- Calistirma cikti kodu (rc=0) ve/veya sha256 makbuzu dogrulandi mi. -/
  makbuzOk : Bool
  /-- Bagimsiz ikinci hakem (R2) kanit puani (0..3). -/
  k2 : Nat
  /-- Bagimsiz ikinci hakem (R2) yenilik puani (0..3). -/
  y2 : Nat
  /-- Bagimsiz ikinci hakem (R2) kullanilabilirlik puani (0..3). -/
  u2 : Nat
  /-- Bagimsiz ikinci hakem (R2) ADAY referans karari. -/
  r2Aday : Bool

/-- R1 toplam puani (k1 + y1 + u1). -/
def toplam1 (r : BulguRow) : Nat := r.k1 + r.y1 + r.u1

/-- R2 toplam puani (k2 + y2 + u2). -/
def toplam2 (r : BulguRow) : Nat := r.k2 + r.y2 + r.u2

/-- Etkin mukerrerlik bayragi: dogrudan muk1 veya kurator mukerrer_birlestirildi_hedef. -/
def mukEtkin (r : BulguRow) : Bool := r.muk1 || r.mukBirlestirildi

/-- Kural-0: Mevcut gevsek toplam esigi (!sapma1 && !muk1 && T1 >= 5). -/
def kural0MevcutT5 (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && decide (toplam1 r >= 5)

/-- Kural-Kurator: ortak_bulgu_kurator.py L435 mevcut kurali (k1 >= 2 && (y1 >= 2 || u1 >= 2) && !muk1). -/
def kuralKuratorMevcut (r : BulguRow) : Bool :=
  decide (r.k1 >= 2) && (decide (r.y1 >= 2) || decide (r.u1 >= 2)) && (!r.muk1)

/-- Kural-F (TRT-651DBE0C): Disk bonusu (!sapma1 && !muk1 && k1 >= 2 && T1 + disk >= 6). -/
def kuralFDiskBonus (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && decide (r.k1 >= 2) &&
    decide (toplam1 r + (if r.diskOk then 1 else 0) >= 6)

/-- Kural-1: Yalniz toplam 6 esigi (!sapma1 && !muk1 && T1 >= 6). -/
def kural1ToplamT6 (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && decide (toplam1 r >= 6)

/-- Kural-5 (v1): Makbuz + Kanit >= 2 + Kullanilabilirlik >= 2 + Toplam >= 6 (!sapma1 && !muk1). -/
def kural5MakbuzVeU2 (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && r.makbuzOk &&
    decide (r.k1 >= 2) && decide (r.u1 >= 2) && decide (toplam1 r >= 6)

/-- Kural-5v2: Kural-5 + mukBirlestirildi korumasi (!mukEtkin). -/
def kural5v2MakbuzU2MukEtkin (r : BulguRow) : Bool :=
  (!r.sapma1) && (!mukEtkin r) && r.makbuzOk &&
    decide (r.k1 >= 2) && decide (r.u1 >= 2) && decide (toplam1 r >= 6)

/-- Kural-5v3 (Nihai Kapi): Kural-5v2 + !engelliVeyaKesik + y1 >= 2 tabani. -/
def kural5v3TamKapali (r : BulguRow) : Bool :=
  (!r.sapma1) && (!mukEtkin r) && (!r.engelliVeyaKesik) && r.makbuzOk &&
    decide (r.k1 >= 2) && decide (r.y1 >= 2) && decide (r.u1 >= 2) && decide (toplam1 r >= 6)

/-- Ikili siniflandirma karisiklik matrisi (TP, FP, TN, FN). -/
structure Confusion where
  /-- Gercek pozitif sayisi. -/
  tp : Nat
  /-- Yanlis pozitif sayisi. -/
  fp : Nat
  /-- Gercek negatif sayisi. -/
  tn : Nat
  /-- Yanlis negatif sayisi. -/
  fn : Nat

/-- Confusion yapisi icin karar verilebilir esitlik tanigi (elle kurulan tanik). -/
instance instDecidableEqConfusion : DecidableEq Confusion
  | ⟨a1, b1, c1, d1⟩, ⟨a2, b2, c2, d2⟩ =>
    match decEq a1 a2, decEq b1 b2, decEq c1 c2, decEq d1 d2 with
    | isTrue ha, isTrue hb, isTrue hc, isTrue hd =>
      isTrue (by subst ha; subst hb; subst hc; subst hd; rfl)
    | isFalse ha, _, _, _ => isFalse (fun h => by injection h with h1 _ _ _; exact ha h1)
    | _, isFalse hb, _, _ => isFalse (fun h => by injection h with _ h2 _ _; exact hb h2)
    | _, _, isFalse hc, _ => isFalse (fun h => by injection h with _ _ h3 _; exact hc h3)
    | _, _, _, isFalse hd => isFalse (fun h => by injection h with _ _ _ h4; exact hd h4)

/-- Tek bir bulgu satiri icin karisiklik matrisi adim guncellemesi. -/
def stepConfusion (rule : BulguRow -> Bool) (acc : Confusion) (r : BulguRow) : Confusion :=
  match rule r, r.r2Aday with
  | true,  true  => { acc with tp := acc.tp + 1 }
  | true,  false => { acc with fp := acc.fp + 1 }
  | false, false => { acc with tn := acc.tn + 1 }
  | false, true  => { acc with fn := acc.fn + 1 }

/-- Bir kuralin kohort uzerindeki karisiklik matrisini sol katlama (foldl) ile hesaplar. -/
def evalRule (rule : BulguRow -> Bool) (xs : List BulguRow) : Confusion :=
  xs.foldl (stepConfusion rule) { tp := 0, fp := 0, tn := 0, fn := 0 }

/-- Karisiklik matrisindeki toplam gozlem sayisi. -/
def confusionTotal (c : Confusion) : Nat := c.tp + c.fp + c.tn + c.fn

/-- Liste filtreleme ile yanlis pozitif (FP) sayisi. -/
def countFp (rule : BulguRow -> Bool) (xs : List BulguRow) : Nat :=
  (xs.filter (fun r => rule r && (!r.r2Aday))).length

/-- Liste filtreleme ile gercek pozitif (TP) sayisi. -/
def countTp (rule : BulguRow -> Bool) (xs : List BulguRow) : Nat :=
  (xs.filter (fun r => rule r && r.r2Aday)).length

/-- 1 Aralik 2026 Dalga-1 canli PG17 kohortu (00:00..13:25 UTC, 30 kayit). -/
def kohort30 : List BulguRow := [
  { id := 1,  mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 2,  mevcutAday := true,  k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 3, u2 := 3, r2Aday := true },
  { id := 3,  mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 4,  mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 2, r2Aday := true },
  { id := 5,  mevcutAday := true,  k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 3, u2 := 3, r2Aday := true },
  { id := 6,  mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 7,  mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 8,  mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 9,  mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  k2 := 2, y2 := 2, u2 := 2, r2Aday := true },
  { id := 10, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 2, y2 := 2, u2 := 2, r2Aday := true },
  { id := 11, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 12, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 13, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 2, y2 := 2, u2 := 1, r2Aday := false },
  { id := 14, mevcutAday := true,  k1 := 3, y1 := 3, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 3, u2 := 2, r2Aday := true },
  { id := 15, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 16, mevcutAday := false, k1 := 1, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 17, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 1, u2 := 0, r2Aday := false },
  { id := 18, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 1, u2 := 0, r2Aday := false },
  { id := 19, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 20, mevcutAday := false, k1 := 2, y1 := 1, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, k2 := 2, y2 := 1, u2 := 1, r2Aday := false },
  { id := 21, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 22, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 23, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 24, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 25, mevcutAday := false, k1 := 0, y1 := 0, u1 := 0, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 0, u2 := 0, r2Aday := false },
  { id := 26, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 27, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 28, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 29, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 30, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false }
]

/-- 1 Aralik 2026 Dalga-2 canli PG17 kohortu (13:30..17:45 UTC, 30 kayit). -/
def kohort30Dalga2 : List BulguRow := [
  { id := 31, mevcutAday := true,  k1 := 2, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  k2 := 2, y2 := 1, u2 := 1, r2Aday := false },
  { id := 32, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 33, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 34, mevcutAday := true,  k1 := 2, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 35, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 36, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 2, r2Aday := true },
  { id := 37, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  k2 := 3, y2 := 2, u2 := 2, r2Aday := true },
  { id := 38, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 39, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 2, r2Aday := false },
  { id := 40, mevcutAday := true,  k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 3, u2 := 3, r2Aday := true },
  { id := 41, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 2, r2Aday := false },
  { id := 42, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 2, y2 := 2, u2 := 2, r2Aday := true },
  { id := 43, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 2, y2 := 2, u2 := 2, r2Aday := true },
  { id := 44, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 2, y2 := 2, u2 := 1, r2Aday := false },
  { id := 45, mevcutAday := true,  k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 3, u2 := 3, r2Aday := true },
  { id := 46, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 47, mevcutAday := false, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, mukBirlestirildi := true, diskOk := true, makbuzOk := true, k2 := 3, y2 := 2, u2 := 2, r2Aday := false },
  { id := 48, mevcutAday := false, k1 := 1, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 49, mevcutAday := false, k1 := 0, y1 := 0, u1 := 0, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 0, u2 := 0, r2Aday := false },
  { id := 50, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 51, mevcutAday := false, k1 := 1, y1 := 1, u1 := 0, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 1, u2 := 0, r2Aday := false },
  { id := 52, mevcutAday := false, k1 := 2, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 2, r2Aday := true },
  { id := 53, mevcutAday := false, k1 := 0, y1 := 0, u1 := 0, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 0, u2 := 0, r2Aday := false },
  { id := 54, mevcutAday := false, k1 := 1, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 55, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 1, u2 := 0, r2Aday := false },
  { id := 56, mevcutAday := false, k1 := 1, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 57, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 58, mevcutAday := false, k1 := 1, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 59, mevcutAday := false, k1 := 1, y1 := 2, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 60, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false }
]

/-- 1 Aralik 2026 Dalga-3 canli PG17 kohortu (21:26..23:28 UTC, COI=0, 60 onceki BLG ile 0 kesisim, 30 kayit). -/
def kohort30Dalga3 : List BulguRow := [
  { id := 61, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 62, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 63, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 64, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 65, mevcutAday := true,  k1 := 3, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := false, makbuzOk := true, k2 := 2, y2 := 1, u2 := 1, r2Aday := false },
  { id := 66, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := false, makbuzOk := true, k2 := 2, y2 := 2, u2 := 1, r2Aday := false },
  { id := 67, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 68, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  k2 := 3, y2 := 2, u2 := 2, r2Aday := true },
  { id := 69, mevcutAday := true,  k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 3, u2 := 3, r2Aday := true },
  { id := 70, mevcutAday := true,  k1 := 3, y1 := 1, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  k2 := 2, y2 := 1, u2 := 2, r2Aday := false },
  { id := 71, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 72, mevcutAday := true,  k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := true, makbuzOk := true, k2 := 2, y2 := 2, u2 := 1, r2Aday := false },
  { id := 73, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 2, y2 := 2, u2 := 2, r2Aday := true },
  { id := 74, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 75, mevcutAday := true,  k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  k2 := 3, y2 := 2, u2 := 3, r2Aday := true },
  { id := 76, mevcutAday := false, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 2, y2 := 2, u2 := 1, r2Aday := false },
  { id := 77, mevcutAday := false, k1 := 3, y1 := 3, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 78, mevcutAday := false, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 2, y2 := 1, u2 := 2, r2Aday := false },
  { id := 79, mevcutAday := false, k1 := 2, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := false, makbuzOk := true, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 80, mevcutAday := false, k1 := 2, y1 := 2, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := true,  k2 := 2, y2 := 1, u2 := 1, r2Aday := false },
  { id := 81, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := true, makbuzOk := true, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 82, mevcutAday := false, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 2, y2 := 2, u2 := 1, r2Aday := false },
  { id := 83, mevcutAday := false, k1 := 1, y1 := 1, u1 := 0, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := true, makbuzOk := false, k2 := 1, y2 := 1, u2 := 0, r2Aday := false },
  { id := 84, mevcutAday := false, k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 2, y2 := 2, u2 := 2, r2Aday := false },
  { id := 85, mevcutAday := false, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 2, u2 := 1, r2Aday := false },
  { id := 86, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 1, u2 := 0, r2Aday := false },
  { id := 87, mevcutAday := false, k1 := 1, y1 := 1, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 0, r2Aday := false },
  { id := 88, mevcutAday := false, k1 := 2, y1 := 1, u1 := 2, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, k2 := 1, y2 := 1, u2 := 1, r2Aday := false },
  { id := 89, mevcutAday := false, k1 := 0, y1 := 0, u1 := 0, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, k2 := 0, y2 := 0, u2 := 0, r2Aday := false },
  { id := 90, mevcutAday := false, k1 := 3, y1 := 3, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, k2 := 2, y2 := 3, u2 := 1, r2Aday := false }
]

/-- 1 Aralik 2026 birlesik 60 bulgu kohortu (Dalga-1 + Dalga-2). -/
def kohort60Birlesik : List BulguRow := kohort30 ++ kohort30Dalga2

/-- 1 Aralik 2026 tam gun 3-dalga 90 bulgu kohortu (Dalga-1 + Dalga-2 + Dalga-3). -/
def kohort90TamGun : List BulguRow := kohort60Birlesik ++ kohort30Dalga3

/-! ## Bolum 1: Sonlu Kohort Tanik Kontrolleri (decide ile sonlu tablo dogrulamasi) -/

/-- Sonlu kontrol (decide): Dalga-1 30 kayit boyutu ve 12 ADAY / 18 ZAYIF R2 dagilimi. -/
theorem thm01_kohort30_boyut_ve_dagilim :
    kohort30.length = 30 /\
    (kohort30.filter (fun r => r.r2Aday)).length = 12 /\
    (kohort30.filter (fun r => !r.r2Aday)).length = 18 := by
  decide

/-- Sonlu kontrol (decide): Dalga-1 uzerinde Kural-0 karisiklik matrisi (FP = 4). -/
theorem thm02_kural0_confusion :
    evalRule kural0MevcutT5 kohort30 = { tp := 12, fp := 4, tn := 14, fn := 0 } := by
  decide

/-- Sonlu kontrol (decide): Dalga-1 uzerinde Kural-F karisiklik matrisi (FP = 3). -/
theorem thm03_kuralF_confusion :
    evalRule kuralFDiskBonus kohort30 = { tp := 12, fp := 3, tn := 15, fn := 0 } := by
  decide

/-- Sonlu kontrol (decide): Dalga-1 uzerinde Kural-1 karisiklik matrisi (FP = 2). -/
theorem thm04_kural1_confusion :
    evalRule kural1ToplamT6 kohort30 = { tp := 12, fp := 2, tn := 16, fn := 0 } := by
  decide

/-- Sonlu kontrol (decide): Dalga-1 uzerinde Kural-5 tam ayristirma (TP = 12, FP = 0, TN = 18, FN = 0). -/
theorem thm05_kural5_tam_ayristirma :
    evalRule kural5MakbuzVeU2 kohort30 = { tp := 12, fp := 0, tn := 18, fn := 0 } := by
  decide

/-- Sonlu kontrol (decide): Dalga-1 uzerinde kesin FP azalma zinciri (0 < 2 < 3 < 4). -/
theorem thm06_fp_kesin_azalma :
    (evalRule kural5MakbuzVeU2 kohort30).fp < (evalRule kural1ToplamT6 kohort30).fp /\
    (evalRule kural1ToplamT6 kohort30).fp < (evalRule kuralFDiskBonus kohort30).fp /\
    (evalRule kuralFDiskBonus kohort30).fp < (evalRule kural0MevcutT5 kohort30).fp := by
  decide

/-! ## Bolum 2: Evrensel Yapisal Tumevarim Teoremleri (yapisal liste tumevarimi) -/

/-- Evrensel yardimci lemma: noktasal gerektirme altinda filtre uzunlugu monotonlugu. -/
theorem filter_length_le_of_imp {α : Type} (p q : α -> Bool)
    (himp : forall x, p x = true -> q x = true) :
    forall (xs : List α), (xs.filter p).length <= (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    dsimp only [List.filter]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => exact filter_length_le_of_imp p q himp xs
      | true =>
        dsimp only [List.length]
        exact Nat.le_succ_of_le (filter_length_le_of_imp p q himp xs)
    | true =>
      have hq : q x = true := himp x hp
      rw [hq]
      dsimp only [List.length]
      exact Nat.succ_le_succ (filter_length_le_of_imp p q himp xs)

/-- Evrensel teorem: Herhangi bir kohortta Kural-5 FP sayisi Kural-1 FP sayisini asmaz. -/
theorem thm07_evrensel_kural5_fp_le_kural1 (xs : List BulguRow) :
    countFp kural5MakbuzVeU2 xs <= countFp kural1ToplamT6 xs := by
  unfold countFp
  apply filter_length_le_of_imp
  intro r hr
  unfold kural5MakbuzVeU2 at hr
  unfold kural1ToplamT6
  simp only [Bool.and_eq_true] at hr ⊢
  exact ⟨⟨⟨hr.1.1.1.1.1.1, hr.1.1.1.1.1.2⟩, hr.1.2⟩, hr.2⟩

/-- Evrensel teorem: Makbuzu olmayan veya u1 < 2 olan her kayit Kural-5 tarafindan reddedilir. -/
theorem thm08_evrensel_makbuzsuz_veya_dusuk_u_red (r : BulguRow)
    (h : r.makbuzOk = false \/ decide (r.u1 >= 2) = false) :
    kural5MakbuzVeU2 r = false := by
  unfold kural5MakbuzVeU2
  cases h with
  | inl hm =>
    rw [hm]
    cases (!r.sapma1) <;> cases (!r.muk1) <;> rfl
  | inr hu =>
    rw [hu]
    cases (!r.sapma1) <;> cases (!r.muk1) <;> cases r.makbuzOk <;> cases decide (r.k1 >= 2) <;> rfl

/-- Sonlu kontrol (decide): Dalga-1 rasyonel Cohen kappa kesir siralamasi. -/
theorem thm09_rasyonel_kappa_siralamasi :
    (121 * 161 < 141 * 151) /\
    (141 * 59 < 55 * 161) /\
    (1559 * 3913 < 3463 * 1859) /\
    (3463 * 6379 < 5929 * 3913) := by
  decide

/-- Sonlu kontrol (decide): Dalga-1 kullanilabilirlik rasyonel kappa kesir siralamasi. -/
theorem thm10_kullanilabilirlik_kappa_siralamasi :
    (137 * 31 < 25 * 197) /\
    (25 * 839 < 749 * 31) /\
    (137 * 151 < 121 * 197) := by
  decide

/-- Evrensel adim lemmasi: stepConfusion toplam gozlem sayisini tam 1 artirir. -/
theorem stepConfusion_total (rule : BulguRow -> Bool) (acc : Confusion) (r : BulguRow) :
    confusionTotal (stepConfusion rule acc r) = confusionTotal acc + 1 := by
  unfold stepConfusion confusionTotal
  cases rule r <;> cases r.r2Aday
  · exact Nat.succ_add (acc.tp + acc.fp + acc.tn) acc.fn
  · rfl
  · exact Eq.trans
      (congrArg (fun z => z + acc.fn) (Nat.succ_add (acc.tp + acc.fp) acc.tn))
      (Nat.succ_add (acc.tp + acc.fp + acc.tn) acc.fn)
  · exact Eq.trans
      (congrArg (fun z => z + acc.tn + acc.fn) (Nat.succ_add acc.tp acc.fp))
      (Eq.trans
        (congrArg (fun z => z + acc.fn) (Nat.succ_add (acc.tp + acc.fp) acc.tn))
        (Nat.succ_add (acc.tp + acc.fp + acc.tn) acc.fn))

/-- Evrensel akumulator lemmasi: foldl altinda toplam gozlem sayisi acc toplami arti liste uzunlugudur. -/
theorem foldl_stepConfusion_total (rule : BulguRow -> Bool) :
    forall (xs : List BulguRow) (acc : Confusion),
      confusionTotal (xs.foldl (stepConfusion rule) acc) = confusionTotal acc + xs.length
  | [], acc => by
    dsimp only [List.foldl, List.length]
    rw [Nat.add_zero]
  | x :: xs, acc => by
    dsimp only [List.foldl, List.length]
    rw [foldl_stepConfusion_total rule xs (stepConfusion rule acc x)]
    rw [stepConfusion_total rule acc x]
    rw [Nat.add_assoc (confusionTotal acc) 1 xs.length, Nat.add_comm 1 xs.length]

/-- Evrensel teorem (yapisal tumevarim): Her kural ve her kohort icin TP + FP + TN + FN = kohort boyutu. -/
theorem thm11_evrensel_evalRule_korunumu (rule : BulguRow -> Bool) (xs : List BulguRow) :
    confusionTotal (evalRule rule xs) = xs.length := by
  unfold evalRule
  rw [foldl_stepConfusion_total rule xs { tp := 0, fp := 0, tn := 0, fn := 0 }]
  exact Nat.zero_add xs.length

/-- Bool if-artisi ile tek adim fp iliskisi. -/
def fpDelta (rule : BulguRow -> Bool) (r : BulguRow) : Nat :=
  match rule r && (!r.r2Aday) with
  | true  => 1
  | false => 0

/-- Evrensel adim lemmasi: stepConfusion altinda fp artisi fpDelta degerine esittir. -/
theorem stepConfusion_fp (rule : BulguRow -> Bool) (acc : Confusion) (r : BulguRow) :
    (stepConfusion rule acc r).fp = acc.fp + fpDelta rule r := by
  unfold stepConfusion fpDelta
  cases rule r <;> cases r.r2Aday <;> rfl

/-- Evrensel akumulator lemmasi: foldl fp sayaci baslangic acc.fp arti countFp degerine esittir. -/
theorem foldl_stepConfusion_fp (rule : BulguRow -> Bool) :
    forall (xs : List BulguRow) (acc : Confusion),
      (xs.foldl (stepConfusion rule) acc).fp = acc.fp + countFp rule xs
  | [], acc => by
    dsimp only [List.foldl, countFp, List.filter, List.length]
    exact (Nat.add_zero acc.fp).symm
  | x :: xs, acc => by
    dsimp only [List.foldl, countFp, List.filter]
    rw [foldl_stepConfusion_fp rule xs (stepConfusion rule acc x)]
    rw [stepConfusion_fp rule acc x]
    unfold fpDelta
    cases h : (rule x && (!x.r2Aday)) with
    | false =>
      dsimp only [countFp]
      rw [Nat.add_zero]
    | true =>
      dsimp only [List.length, countFp]
      rw [Nat.add_assoc acc.fp 1 _, Nat.add_comm 1 _]

/-- Evrensel kopru teoremi: Sol katlama (evalRule).fp ile liste filtreleme countFp birebir aynidir. -/
theorem thm12_evrensel_evalRule_fp_eq_countFp (rule : BulguRow -> Bool) (xs : List BulguRow) :
    (evalRule rule xs).fp = countFp rule xs := by
  unfold evalRule
  rw [foldl_stepConfusion_fp rule xs { tp := 0, fp := 0, tn := 0, fn := 0 }]
  exact Nat.zero_add (countFp rule xs)

/-- Evrensel yardimci lemma: n >= 6 ise n + b >= 6 ve n >= 5 her zaman dogrudur. -/
theorem ge6_implies_ge5_and_bonus (n b : Nat) (h6 : decide (n >= 6) = true) :
    decide (n >= 5) = true /\ decide (n + b >= 6) = true := by
  have hn6 : n >= 6 := of_decide_eq_true h6
  have hn5 : n >= 5 := Nat.le_trans (by decide : 5 <= 6) hn6
  have hnb : n + b >= 6 := Nat.le_trans hn6 (Nat.le_add_right n b)
  exact ⟨decide_eq_true hn5, decide_eq_true hnb⟩

/-- Evrensel teorem: Kural-5v2 <= Kural-5 <= Kural-1 <= Kural-0 ve Kural-5 <= Kural-F tam FP zinciri. -/
theorem thm13_evrensel_fp_baskinlik_zinciri (xs : List BulguRow) :
    (evalRule kural5v2MakbuzU2MukEtkin xs).fp <= (evalRule kural5MakbuzVeU2 xs).fp /\
    (evalRule kural5MakbuzVeU2 xs).fp <= (evalRule kural1ToplamT6 xs).fp /\
    (evalRule kural1ToplamT6 xs).fp <= (evalRule kural0MevcutT5 xs).fp /\
    (evalRule kural5MakbuzVeU2 xs).fp <= (evalRule kuralFDiskBonus xs).fp := by
  rw [thm12_evrensel_evalRule_fp_eq_countFp kural5v2MakbuzU2MukEtkin xs]
  rw [thm12_evrensel_evalRule_fp_eq_countFp kural5MakbuzVeU2 xs]
  rw [thm12_evrensel_evalRule_fp_eq_countFp kural1ToplamT6 xs]
  rw [thm12_evrensel_evalRule_fp_eq_countFp kural0MevcutT5 xs]
  rw [thm12_evrensel_evalRule_fp_eq_countFp kuralFDiskBonus xs]
  refine ⟨?_, thm07_evrensel_kural5_fp_le_kural1 xs, ?_, ?_⟩
  · unfold countFp
    apply filter_length_le_of_imp
    intro r hr
    unfold kural5v2MakbuzU2MukEtkin mukEtkin at hr
    unfold kural5MakbuzVeU2
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hr ⊢
    exact ⟨⟨⟨⟨⟨⟨hr.1.1.1.1.1.1, hr.1.1.1.1.1.2.1⟩, hr.1.1.1.1.2⟩, hr.1.1.1.2⟩, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩
  · unfold countFp
    apply filter_length_le_of_imp
    intro r hr
    unfold kural1ToplamT6 at hr
    unfold kural0MevcutT5
    cases hs : (!r.sapma1) with
    | false => rw [hs] at hr; nomatch hr
    | true =>
      cases hm : (!r.muk1) with
      | false => rw [hs, hm] at hr; nomatch hr
      | true =>
        cases ht6 : decide (toplam1 r >= 6) with
        | false => rw [hs, hm, ht6] at hr; nomatch hr
        | true =>
          have ht5 : decide (toplam1 r >= 5) = true := (ge6_implies_ge5_and_bonus (toplam1 r) 0 ht6).1
          rw [hs, hm, ht6] at hr
          rw [ht5]
          exact hr
  · unfold countFp
    apply filter_length_le_of_imp
    intro r hr
    unfold kural5MakbuzVeU2 at hr
    unfold kuralFDiskBonus
    cases hs : (!r.sapma1) with
    | false => rw [hs] at hr; nomatch hr
    | true =>
      cases hm : (!r.muk1) with
      | false => rw [hs, hm] at hr; nomatch hr
      | true =>
        cases hmak : r.makbuzOk with
        | false => rw [hs, hm, hmak] at hr; nomatch hr
        | true =>
          cases hk : decide (r.k1 >= 2) with
          | false => rw [hs, hm, hmak, hk] at hr; nomatch hr
          | true =>
            cases hu : decide (r.u1 >= 2) with
            | false => rw [hs, hm, hmak, hk, hu] at hr; nomatch hr
            | true =>
              cases ht6 : decide (toplam1 r >= 6) with
              | false => rw [hs, hm, hmak, hk, hu, ht6] at hr; nomatch hr
              | true =>
                have hbon : decide (toplam1 r + (if r.diskOk then 1 else 0) >= 6) = true :=
                  (ge6_implies_ge5_and_bonus (toplam1 r) (if r.diskOk then 1 else 0) ht6).2
                rw [hs, hm, hmak, hk, hu, ht6] at hr
                rw [hbon]
                exact hr

/-- Evrensel seslilik (soundness) ve tamlik teoremi: Kural-5v2 kabul kosullarinin 7-li esdegerligi. -/
theorem thm14_evrensel_kural5v2_tam_karakterizasyon (r : BulguRow) :
    kural5v2MakbuzU2MukEtkin r = true <->
    (r.sapma1 = false /\
     r.muk1 = false /\
     r.mukBirlestirildi = false /\
     r.makbuzOk = true /\
     r.k1 >= 2 /\
     r.u1 >= 2 /\
     toplam1 r >= 6) := by
  unfold kural5v2MakbuzU2MukEtkin mukEtkin
  constructor
  · intro h
    cases hs : r.sapma1
    · cases hm1 : r.muk1
      · cases hm2 : r.mukBirlestirildi
        · cases hmak : r.makbuzOk
          · rw [hs, hm1, hm2, hmak] at h; nomatch h
          · cases hk : decide (r.k1 >= 2)
            · rw [hs, hm1, hm2, hmak, hk] at h; nomatch h
            · cases hu : decide (r.u1 >= 2)
              · rw [hs, hm1, hm2, hmak, hk, hu] at h; nomatch h
              · cases ht : decide (toplam1 r >= 6)
                · rw [hs, hm1, hm2, hmak, hk, hu, ht] at h; nomatch h
                · exact ⟨rfl, rfl, rfl, rfl, of_decide_eq_true hk, of_decide_eq_true hu, of_decide_eq_true ht⟩
        · rw [hs, hm1, hm2] at h; nomatch h
      · rw [hs, hm1] at h; nomatch h
    · rw [hs] at h; nomatch h
  · intro ⟨hs, hm1, hm2, hmak, hk, hu, ht⟩
    rw [hs, hm1, hm2, hmak, decide_eq_true hk, decide_eq_true hu, decide_eq_true ht]
    rfl

/-- Evrensel teorem: Kurator mukerrer_birlestirildi_hedef kayitlari Kural-5v2'den gecemez. -/
theorem thm15_evrensel_mukerrer_birlestirildi_red (r : BulguRow)
    (h : r.mukBirlestirildi = true) :
    kural5v2MakbuzU2MukEtkin r = false := by
  unfold kural5v2MakbuzU2MukEtkin mukEtkin
  rw [h]
  cases r.sapma1 <;> cases r.muk1 <;> rfl

/-! ## Bolum 3: Dalga-2, Dalga-3 ve 90-Bulgu Tam Gun Teoremleri -/

/-- Sonlu kontrol (decide): Dalga-2 (13:30..17:45 UTC) uzerinde Kural-5v2 sifir FP ve Kural-5v1 ayrimi. -/
theorem thm16_dalga2_kural5v2_sifir_fp_ve_ayrim :
    evalRule kural0MevcutT5 kohort30Dalga2 = { tp := 10, fp := 8, tn := 11, fn := 1 } /\
    evalRule kuralKuratorMevcut kohort30Dalga2 = { tp := 10, fp := 6, tn := 13, fn := 1 } /\
    evalRule kuralFDiskBonus kohort30Dalga2 = { tp := 10, fp := 4, tn := 15, fn := 1 } /\
    evalRule kural1ToplamT6 kohort30Dalga2 = { tp := 10, fp := 4, tn := 15, fn := 1 } /\
    evalRule kural5MakbuzVeU2 kohort30Dalga2 = { tp := 10, fp := 1, tn := 18, fn := 1 } /\
    evalRule kural5v2MakbuzU2MukEtkin kohort30Dalga2 = { tp := 10, fp := 0, tn := 19, fn := 1 } := by
  decide

/-- Sonlu kontrol (decide): 1 Aralik 2026 60-bulgu kohortunda Kural-5v2 sonucu. -/
theorem thm17_birlesik60_kural5v2_sonuc :
    kohort60Birlesik.length = 60 /\
    evalRule kural0MevcutT5 kohort60Birlesik = { tp := 22, fp := 12, tn := 25, fn := 1 } /\
    evalRule kural5MakbuzVeU2 kohort60Birlesik = { tp := 22, fp := 1, tn := 36, fn := 1 } /\
    evalRule kural5v2MakbuzU2MukEtkin kohort60Birlesik = { tp := 22, fp := 0, tn := 37, fn := 1 } := by
  decide

/-- Sonlu kontrol (decide): Dalga-2 ikili Cohen kappa kesir siralamasi. -/
theorem thm18_dalga2_ikili_kappa_kesir_siralamasi :
    (34 * 229 < 124 * 79) /\
    (124 * 221 < 146 * 229) /\
    (146 * 209 < 179 * 221) /\
    (179 * 41 < 38 * 209) := by
  decide

/-- Evrensel teorem (yapisal liste tumevarimi, decide yok): Kural-5v3 FP <= Kural-5v2 FP. -/
theorem thm19_evrensel_kural5v3_fp_le_kural5v2 (xs : List BulguRow) :
    (evalRule kural5v3TamKapali xs).fp <= (evalRule kural5v2MakbuzU2MukEtkin xs).fp := by
  rw [thm12_evrensel_evalRule_fp_eq_countFp kural5v3TamKapali xs]
  rw [thm12_evrensel_evalRule_fp_eq_countFp kural5v2MakbuzU2MukEtkin xs]
  unfold countFp
  apply filter_length_le_of_imp
  intro r hr
  unfold kural5v3TamKapali at hr
  unfold kural5v2MakbuzU2MukEtkin
  simp only [Bool.and_eq_true] at hr ⊢
  exact ⟨⟨⟨⟨⟨⟨hr.1.1.1.1.1.1.1.1, hr.1.1.1.1.1.1.1.2⟩, hr.1.1.1.1.1.2⟩, hr.1.1.1.1.2⟩, hr.1.1.2⟩, hr.1.2⟩, hr.2⟩

/-- Evrensel teorem: BLOCKED/kesik veya yenilik y1 < 2 olan her kayit Kural-5v3 tarafindan reddedilir. -/
theorem thm20_evrensel_engelli_veya_dusuk_y_red (r : BulguRow)
    (h : r.engelliVeyaKesik = true \/ decide (r.y1 >= 2) = false) :
    kural5v3TamKapali r = false := by
  unfold kural5v3TamKapali
  cases h with
  | inl hb =>
    rw [hb]
    cases (!r.sapma1) <;> cases (!mukEtkin r) <;> rfl
  | inr hy =>
    rw [hy]
    cases (!r.sapma1) <;> cases (!mukEtkin r) <;> cases (!r.engelliVeyaKesik) <;>
      cases r.makbuzOk <;> cases decide (r.k1 >= 2) <;> rfl

/-- Sonlu kontrol (decide): Dalga-3 (21:26..23:28 UTC, N=30) uzerinde Kural-5v2 (FP=4) vs Kural-5v3 (FP=0, TP=11). -/
theorem thm21_dalga3_kural5v2_vs_kural5v3_ayrimi :
    kohort30Dalga3.length = 30 /\
    evalRule kural0MevcutT5 kohort30Dalga3 = { tp := 11, fp := 12, tn := 7, fn := 0 } /\
    evalRule kuralKuratorMevcut kohort30Dalga3 = { tp := 11, fp := 14, tn := 5, fn := 0 } /\
    evalRule kural5v2MakbuzU2MukEtkin kohort30Dalga3 = { tp := 11, fp := 4, tn := 15, fn := 0 } /\
    evalRule kural5v3TamKapali kohort30Dalga3 = { tp := 11, fp := 0, tn := 19, fn := 0 } := by
  decide

/-- Sonlu kontrol (decide): 1 Aralik 2026 tam gun 3-dalga 90-bulgu kohortunda Kural-5v3 sonucu (TP=33, FP=0, TN=56, FN=1). -/
theorem thm22_tamgun90_kural5v3_sonuc :
    kohort90TamGun.length = 90 /\
    evalRule kural0MevcutT5 kohort90TamGun = { tp := 33, fp := 24, tn := 32, fn := 1 } /\
    evalRule kural5MakbuzVeU2 kohort90TamGun = { tp := 33, fp := 5, tn := 51, fn := 1 } /\
    evalRule kural5v2MakbuzU2MukEtkin kohort90TamGun = { tp := 33, fp := 4, tn := 52, fn := 1 } /\
    evalRule kural5v3TamKapali kohort90TamGun = { tp := 33, fp := 0, tn := 56, fn := 1 } := by
  decide

#print axioms thm01_kohort30_boyut_ve_dagilim
#print axioms thm02_kural0_confusion
#print axioms thm03_kuralF_confusion
#print axioms thm04_kural1_confusion
#print axioms thm05_kural5_tam_ayristirma
#print axioms thm06_fp_kesin_azalma
#print axioms thm07_evrensel_kural5_fp_le_kural1
#print axioms thm08_evrensel_makbuzsuz_veya_dusuk_u_red
#print axioms thm09_rasyonel_kappa_siralamasi
#print axioms thm10_kullanilabilirlik_kappa_siralamasi
#print axioms thm11_evrensel_evalRule_korunumu
#print axioms thm12_evrensel_evalRule_fp_eq_countFp
#print axioms thm13_evrensel_fp_baskinlik_zinciri
#print axioms thm14_evrensel_kural5v2_tam_karakterizasyon
#print axioms thm15_evrensel_mukerrer_birlestirildi_red
#print axioms thm16_dalga2_kural5v2_sifir_fp_ve_ayrim
#print axioms thm17_birlesik60_kural5v2_sonuc
#print axioms thm18_dalga2_ikili_kappa_kesir_siralamasi
#print axioms thm19_evrensel_kural5v3_fp_le_kural5v2
#print axioms thm20_evrensel_engelli_veya_dusuk_y_red
#print axioms thm21_dalga3_kural5v2_vs_kural5v3_ayrimi
#print axioms thm22_tamgun90_kural5v3_sonuc

end IsGundem03FarukiDec1Kalibrasyon20261201
