-- SPDX-License-Identifier: MIT
/-!
# Semantic-Axis Vendi AST-Operator v8.1 — Pure-Init Lean 4.36.0 Biçimsel Sağlamlık Kanıtı

Referans bağlam: Semantic-Axis Vendi AST-Operator v8.1 (Krell et al., arXiv:2612.04967v1 + Vendi Score).
Derleme ortamı: Pure-Init Lean 4.36.0 (harici kütüphane / Mathlib bağımlılığı yoktur).

## NEYİ KANITLAR (What This File Proves)
Bu dosya yalnızca tamsayı/doğal sayı (`Nat`) tabanlı cebirsel değişmezleri ve kapı (gate)
monotonluğunu evrensel niceleyicilerle (`∀`, sonlu `decide` kontrolü olmadan) kanıtlar:
1. `coverage_bps_le_10000`: Kapsanan öğe sayısı toplamı aşmadığında (`covered ≤ total`, `total > 0`),
   baz puan (bps, 10000 ölçeği) kapsama oranının 10000'i aşmadığını.
2. `coverage_monotone`: Pozitif toplam üzerinde kapsam arttıkça baz puan kapsama oranının azalmadığını.
3. `gate_fail_closed_open_pr`: Açık PR varken (`open_pr > 0`) kapı skorunun 0'a kilitlendiğini (fail-closed).
4. `gate_fail_closed_unsound`: Sağlamlık skoru 10000'in altındayken (`s < 10000`) kapı skorunun 0'a kilitlendiğini.
5. `gate_fail_closed_low_cov`: Kapsama oranı 7500 bps'nin altındayken (`c < 7500`) kapı skorunun 0'a kilitlendiğini.
6. `gate_bounded_10000`: Tüm girdiler için kapı skorunun 10000 üst sınırını aşmadığını.
7. `gate_monotone_vendi_cov`: Geçerli çalışma bölgesinde (`open_pr = 0`, `s ≥ 10000`, `c1 ≥ 7500`),
   Vendi skoru (`v1 ≤ v2`) ve kapsama (`c1 ≤ c2`) arttıkça kapı skorunun azalmadığını (monoton).
8. `gram_frobenius_decorrelation_strict`: 2×2 simetrik normalize Gram matrisi için of-diyagonal
   korelasyon büyüklüğü `0 ≤ r1 < r2` iken `diag_sq + 2 * r1^2 < diag_sq + 2 * r2^2` olduğunu;
   yani of-diyagonal korelasyon azaldıkça Frobenius norm karesinin kesin azaldığını (ve buna bağlı
   olarak 2. derece Vendi skoru VS_2 = (Tr G)^2 / ‖G‖_F^2 paydasının kesin küçüldüğünü).

## NEYİ KANITLAMAZ (What This File Does NOT Prove)
- Gerçek sayı (`Real`) veya IEEE-754 kayan nokta (`Float`) özdeğer (eigenvalue) ayrışımını,
  Jacobi/QR yinelemelerinin yakınsamasını veya sayısal yuvarlama hata sınırlarını kanıtlamaz.
- Genel `n × n` (`n > 2`) pozitif yarı-tanımlı Gram matrisleri için Shannon/Vendi entropisini (`q = 1`)
  veya genel `q`-derece Vendi skoru özelliklerini kanıtlamaz.
- Tam AST (Abstract Syntax Tree) sözdizimi/semantiğini, semantik eksen gömme (embedding) doğruluğunu,
  Krell et al. (arXiv:2612.04967v1) deneysel sonuçlarını veya üretim kodunun bu soyut modele
  birebir eşdeğerliğini (refinement) kanıtlamaz.
-/

namespace SemanticAxisVendiV81

/-- Baz puan (bps) değerini `[0, 10000]` aralığına sıkıştırır. -/
def clampBps (x : Nat) : Nat :=
  min x 10000

/--
Semantic-Axis Vendi AST-Operator v8.1 kapı (gate) skoru (baz puan cinsinden):
- `open_pr > 0` ise fail-closed (`0`),
- `s < 10000` (tam sağlamlık sağlanmamış) ise fail-closed (`0`),
- `c < 7500` (kapsama eşiği %75 altı) ise fail-closed (`0`),
- Aksi halde sıkıştırılmış Vendi (`v`) ve kapsama (`c`) baz puanlarının ölçekli çarpımı.
-/
def gateBps (v c s open_pr : Nat) : Nat :=
  if open_pr > 0 then 0
  else if s < 10000 then 0
  else if c < 7500 then 0
  else (clampBps v * clampBps c) / 10000

private theorem clampBps_le_10000 (x : Nat) : clampBps x ≤ 10000 := by
  unfold clampBps
  exact Nat.min_le_right x 10000

private theorem clampBps_monotone {x y : Nat} (h : x ≤ y) : clampBps x ≤ clampBps y := by
  unfold clampBps
  omega

/-- 1. Kapsama oranı baz puan cinsinden 10000'i aşmaz. -/
theorem coverage_bps_le_10000 :
    ∀ (covered total : Nat), covered ≤ total → total > 0 → (covered * 10000) / total ≤ 10000 := by
  intro covered total hle hpos
  have hmul : covered * 10000 ≤ total * 10000 := Nat.mul_le_mul_right 10000 hle
  have hdiv : (covered * 10000) / total ≤ (total * 10000) / total :=
    Nat.div_le_div_right hmul
  rw [Nat.mul_div_cancel_left 10000 hpos] at hdiv
  exact hdiv

/-- 2. Kapsama oranı, kapsanan öğe sayısına göre azalmayandır (monoton). -/
theorem coverage_monotone :
    ∀ (c1 c2 total : Nat), c1 ≤ c2 → total > 0 → (c1 * 10000) / total ≤ (c2 * 10000) / total := by
  intro c1 c2 total hle _hpos
  have hmul : c1 * 10000 ≤ c2 * 10000 := Nat.mul_le_mul_right 10000 hle
  exact Nat.div_le_div_right hmul

/-- 3. Açık PR varken kapı kapalı hata (fail-closed) ile 0 döner. -/
theorem gate_fail_closed_open_pr :
    ∀ (v c s open_pr : Nat), open_pr > 0 → gateBps v c s open_pr = 0 := by
  intro v c s open_pr hpr
  simp [gateBps, hpr]

/-- 4. Sağlamlık skoru 10000'den küçükken kapı kapalı hata (fail-closed) ile 0 döner. -/
theorem gate_fail_closed_unsound :
    ∀ (v c s open_pr : Nat), s < 10000 → gateBps v c s open_pr = 0 := by
  intro v c s open_pr hs
  unfold gateBps
  split
  · rfl
  · rfl

/-- 5. Kapsama 7500 bps altındayken kapı kapalı hata (fail-closed) ile 0 döner. -/
theorem gate_fail_closed_low_cov :
    ∀ (v c s open_pr : Nat), c < 7500 → gateBps v c s open_pr = 0 := by
  intro v c s open_pr hc
  unfold gateBps
  split
  · rfl
  · split
    · rfl
    · rfl

/-- 6. Kapı skoru her girdi kombinasyonu için 10000 ile üstten sınırlıdır. -/
theorem gate_bounded_10000 :
    ∀ (v c s open_pr : Nat), gateBps v c s open_pr ≤ 10000 := by
  intro v c s open_pr
  unfold gateBps
  split
  · omega
  · split
    · omega
    · split
      · omega
      · have hv : clampBps v ≤ 10000 := clampBps_le_10000 v
        have hcb : clampBps c ≤ 10000 := clampBps_le_10000 c
        have hmul : clampBps v * clampBps c ≤ 10000 * 10000 := Nat.mul_le_mul hv hcb
        have hdiv : (clampBps v * clampBps c) / 10000 ≤ (10000 * 10000) / 10000 :=
          Nat.div_le_div_right hmul
        exact Nat.le_trans hdiv (by omega)

/-- 7. Geçerli bölgede Vendi ve kapsama arttıkça kapı skoru azalmayandır (monoton). -/
theorem gate_monotone_vendi_cov :
    ∀ (v1 v2 c1 c2 s open_pr : Nat),
      open_pr = 0 → s ≥ 10000 → c1 ≥ 7500 → v1 ≤ v2 → c1 ≤ c2 →
      gateBps v1 c1 s open_pr ≤ gateBps v2 c2 s open_pr := by
  intro v1 v2 c1 c2 s open_pr hpr hs hc1 hv hc
  have hpr_not : ¬ (open_pr > 0) := by omega
  have hs_not : ¬ (s < 10000) := by omega
  have hc1_not : ¬ (c1 < 7500) := by omega
  have hc2_not : ¬ (c2 < 7500) := by omega
  simp [gateBps, hpr_not, hs_not, hc1_not, hc2_not]
  have hmv : clampBps v1 ≤ clampBps v2 := clampBps_monotone hv
  have hmc : clampBps c1 ≤ clampBps c2 := clampBps_monotone hc
  exact Nat.div_le_div_right (Nat.mul_le_mul hmv hmc)

/--
8. 2×2 simetrik normalize Gram matrisi için of-diyagonal korelasyon büyüklüğü
`0 ≤ r1 < r2` iken Frobenius norm karesi `diag_sq + 2 * r^2` kesin artar;
eşdeğer olarak of-diyagonal korelasyon azaldıkça Frobenius norm karesi kesin azalır
ve dolayısıyla 2. derece Vendi skoru `VS_2` kesin artar.
-/
theorem gram_frobenius_decorrelation_strict :
    ∀ (diag_sq r1 r2 : Nat), 0 ≤ r1 → r1 < r2 →
      diag_sq + 2 * r1 ^ 2 < diag_sq + 2 * r2 ^ 2 := by
  intro diag_sq r1 r2 _h0 hlt
  have h1 : r1 * r1 ≤ r1 * r2 := Nat.mul_le_mul_left r1 (Nat.le_of_lt hlt)
  have h2 : r1 * r2 < r2 * r2 := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hsq : r1 * r1 < r2 * r2 := Nat.lt_of_le_of_lt h1 h2
  have hpow : r1 ^ 2 < r2 ^ 2 := by
    simpa [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using hsq
  omega

end SemanticAxisVendiV81

#print axioms SemanticAxisVendiV81.coverage_bps_le_10000
#print axioms SemanticAxisVendiV81.coverage_monotone
#print axioms SemanticAxisVendiV81.gate_fail_closed_open_pr
#print axioms SemanticAxisVendiV81.gate_fail_closed_unsound
#print axioms SemanticAxisVendiV81.gate_fail_closed_low_cov
#print axioms SemanticAxisVendiV81.gate_bounded_10000
#print axioms SemanticAxisVendiV81.gate_monotone_vendi_cov
#print axioms SemanticAxisVendiV81.gram_frobenius_decorrelation_strict
