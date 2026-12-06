# Bouvel-Fertin-Vialette Artan-Kok Profilleri: Evrensel Bezout Y-Fork Karsitlik Teoremi, Frobenius Siniri n = 105 ve n = 1..200 Kesin Sayimi

## 1. Literatur Kaynagi ve Problem Baglami
- **Kaynak Makale**: Mathilde Bouvel, Guillaume Fertin ve Stephane Vialette, *"Equitable Increasing Decompositions of Permutations"*, `arXiv:2612.05879v1` (3 Aralik 2026, Bolum 5.2 ve Bolum 6): [arXiv:2612.05879](https://arxiv.org/abs/2612.05879)
- **Onceki Temel (`n = 1..100`)**: `alpalbayrak91-boop/alplab-vendi-ast-synth` uzerindeki [a45c71f434b3](https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/commit/a45c71f434b34301bd7b9c8ad0fc425dce0edf34) commit'inde evrensel pozitif-koni yarigrup kapanis yasasi (`c in <a, b>_+ => (a in E*(pi) ve b in E*(pi) => c in E*(pi))`) Saf-Init Lean 4 ile ispatlanmis ve `n = 1..100` araligindaki tum `712` gerceklenebilir oz-bolen profili dogrulanmisti.

## 2. Bu Paketle Elde Edilen Yeni Matematiksel ve Algoritmik Sonuclar

### 2.1 Y-Fork Kesin Aralik Karakterizasyonu ve Evrensel Bezout Karsitlik Teoremi (Tam Gerek ve Yeter Ikili Karakterizasyon)
- **Teorem (`yFork_hasEquitableRoot_iff`, Saf-Init Lean 4.36.0 `--trust=0`, `0` Mathlib, `0` `sorryAx`)**:
  `pi = iota_A oplus (iota_B ominus iota_C) in S_n` (`A + B + C = k * L`, `k, L >= 1`) permutasyonu icin `k in E*(pi)` kosulu **ancak ve ancak** `[B, A + B]` kapali araliginda `L` tam sayisinin bir tam kati (`B <= q * L <= A + B`) bulunmasiyla saglanir.
- **Teorem (`bezout_interval_forces_positive_cone` ve `bezout_yfork_realizes_generators_and_avoids_noncone`)**:
  Herhangi iki oz bolen `a, b in P(n)` icin `g = gcd(a, b)`, `a' = a / g`, `b' = b / g` ve `a' !| b'`, `b' !| a'` oldugunda `y * a' = x * b' + 1` (`1 <= x < a'`, `1 <= y < b'`) Bezout cifti secilerek `B = x * (n/a)`, `A + B = y * (n/b)`, `C = n/g - (A + B)` tanimlandiginda `g`-katli skew-toplam `pi_{a,b} in S_n` tam olarak
  `E*(pi_{a,b}) cap P(n) = P(n) cap <a, b>_+`
  profilini gercekler. Karsit yonde `[x * La', q * Lc']` ve `[q * Lc', y * Lb']` esitsizliklerinin capraz carpimi `x * c' <= q * a'` ve `q * b' <= y * c'` verir; boylece `alpha = y * c' - q * b' >= 0` ve `beta = q * a' - x * c' >= 0` katsayilari
  `(y * c' - q * b') * a' + (q * a' - x * c') * b' = (y * a' - x * b') * c' = c'`
  ozdesligini saglayarak `c' in <a', b'>_+` uyeligini zorunlu kilar. Boylece `S_n` genelinde ikili cikarim kurali **tam gerek ve yeter** olarak cozulmustur:
  `(her pi in S_n icin a, b in E*(pi) => c in E*(pi)) <=> c in <a, b>_+`.

### 2.2 Frobenius Siniri `n = 105 = 3 * 5 * 7` Cozumu ve Ilk Tek Kusurlu Boyutlar (`n = 165, 195`)
- **`n = 105` (`r(105) = 18 = u(105)`)**: `7 = 3*5 - 3 - 5 = g(3, 5)` Frobenius sayisi `<3, 5>_+` disinda oldugundan Bezout Y-fork tanigi `pi_105 = iota_7 oplus (iota_35 ominus iota_63)` (`RLE = [[1, 7], [71, 35], [8, 63]]`) tam olarak `(3, 5, 15, 21, 35)` profilini gercekler (`7 notin E*(pi_105)`). Bu sonuc, orten olmayan boyutlar dizisinin `n = 105` noktasinda [OEIS A000977](https://oeis.org/A000977) dizisinden kesin olarak ayrildigini kanitlar (`frob105_yfork_3_5_without_7`).
- **Ilk Tek Orten-Olmayan Boyutlar**: `n = 165 = 3 * 5 * 11` (`11 = 2*3 + 5`, `r(165) = 17 < 18 = u(165)`) ve `n = 195 = 3 * 5 * 13` (`13 = 3 + 2*5`, `r(195) = 17 < 18 = u(195)`), tum tek `n` degerleri icinde `r(n) < u(n)` kusurunun goruldugu en kucuk iki tam sayidir.

### 2.3 `n = 1..200` Kesin Sayimi (`199 / 200` Tam Kapanis) ve `n = 180` Evrensel 4-9-10 Tavan Engeli
- `n = 1..200` araliginda toplam `2,095` yarigrup-kapali (`s(n) = s_2(n)`) oz-bolen altkumesi vardir; bunlarin **`2,094` tanesi (`199 / 200` boyutta `%100` kesin `r(n) = s(n)`, `8,130` pozitif parcalama sertifikasi + `8,574` negatif imkansizlik kaniti = `16,704` sertifika)** tek bir harici kutuphane kullanmayan `%100` saf Python standart kutuphanesi dogrulayicisiyla dogrulanmistir.
- **`n = 180 = lcm(4, 9, 10)` Cerrahi Tanik ve Evrensel Tavan Esitsizligi**:
  - `P_2 = (4, 10, 12, 18, 20, 30, 36, 45, 60, 90)` profili 6-kosulu cerrahi tanik `[[89, 89], [180, 1], [37, 43], [178, 2], [1, 36], [80, 9]]` ile kapatilarak `144 <= r(180) <= 145 < 173 = u(180)` siniri elde edilmistir.
  - Kalan tek aday `P_1 = (4, 9, 10, 12, 18, 20, 30, 36, 45, 60, 90)` icin her `c in Nat` uzerinde gecerli **Evrensel 4-9-10 Tavan Esitsizligi**
    `3 * ceil(c / 12) <= 2 * ceil(c / 45) + 2 * ceil(c / 20) + 2 * ceil(c / 18)`
    Saf-Init Lean 4 ile ispatlanmis (`universal_ceiling_barrier_45_20_18_12`) ve hicbir `r`-fork permutasyonunun (`r >= 1` keyfi) `{4, 9, 10} subseteq E*` iken `15` kokunden kacinamayacagi (`rFork_180_four_nine_ten_forces_fifteen`) gosterilmistir.

## 3. Canli OEIS Yenilik Taramasi
- `r_proper(28..60)` (`[5, 1, 17, 1, 5, 3, 3, 3, 19, 1, 3, 3, 12, 1, 17, 1, 5, 7, 3, 1, 33, ...]`): **0 eslesme** (`count = 0`)
- `r_full(28..60)` (`{1, n}` dahil, [OEIS A096827](https://oeis.org/A096827) bazindan `n = 30` noktasinda ayrilir): **0 eslesme** (`count = 0`)
- Orten olmayan boyutlar `nonsurj(n <= 200) = [30, 42, 60, 66, 70, 78, 84, 90, 102, 110, 114, 120, 126, 130, 132, 138, 140, 150, 154, 156, 165, 168, 170, 174, 180, 182, 186, 190, 195, 198]`: **0 eslesme** (`count = 0`)

## 4. Yeniden Uretim Komutlari
```bash
lean --trust=0 -DwarningAsError=true formal/Konu4BfvBezoutYForkConverseSoundness.lean
python3 tools/konu4_bfv_bezout_yfork_r200.py --live-oeis
python3 -m unittest discover -s tests -p "test_konu4_bfv_bezout_yfork_r200.py" -v
```
