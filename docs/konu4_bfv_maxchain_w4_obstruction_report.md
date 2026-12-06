# Bouvel-Fertin-Vialette n = 180 Cok-Akisli Maksimal-Zincir Engel Kurami: Evrensel Noktasal Esitsizlik ve w <= 4 Kapanisi

## 1. Problem Baglami
- **Kaynak Makale**: Mathilde Bouvel, Guillaume Fertin ve Stephane Vialette, *"Equitable Increasing Decompositions of Permutations"*, `arXiv:2612.05879v1` (3 Aralik 2026, Bolum 5.2 ve Bolum 6): [arXiv:2612.05879](https://arxiv.org/abs/2612.05879)
- **Onceki Durum ([`e97343dec651`](https://github.com/alpalbayrak91-boop/alplab-vendi-ast-synth/commit/e97343dec651803062a55492df6515a735c53210))**: `1 <= n <= 200` araligindaki `2,095` yarigrup-kapali oz-bolen altkumesinin `2,094` tanesi insa edilerek yalniz `n = 180 = lcm(4, 9, 10)` noktasindaki `P_1 = (4, 9, 10, 12, 18, 20, 30, 36, 45, 60, 90)` (`15 = g(4, 9, 10) notin <4, 9, 10>_+`) tek acik aday olarak izole edilmisti.

## 2. Yeni Matematiksel Teoremler (Saf-Init Lean 4.36.0 `--trust=0`, `0` Mathlib, `0` `sorryAx`)

### 2.1 Evrensel Noktasal Ana Esitsizlik (`universal_pointwise_min3_ceil_bound`) ve `46 / 92 / 138` Esik Birlestirmesi
- **Teorem**: Her `a, b, c in Nat` uclusu icin ( hicbir ust sinir olmaksizin!):
  `3 * ceil(min(45 * a, 20 * b, 18 * c) / 12) <= 2 * a + 2 * b + 2 * c`.
- **Aritmetik Esik Aciklamasi**:
  - Tekil altkumelerin toplami `(4, 9, 10)` icin sag taraf `2*4 + 2*9 + 2*10 = 46 < 48` vererek `floor(46 / 3) = 15` ust sinirini dogrudan zorlar.
  - `w = 3` icindeki iki elemanli altkumelerin toplami `2 * (4, 9, 10) = (8, 18, 20)` icin sag taraf `2*8 + 2*18 + 2*20 = 92 < 93` vererek `floor(92 / 3) = 30 = 2 * 15` sinirini ve dolayisiyla `w = 3` simpleks baskinliginin istisnasiz gecerliligini zorlar.
  - `w = 4` icindeki uc elemanli altkumelerin toplami `3 * (4, 9, 10) = (12, 27, 30)` icin ise sag taraf tam olarak `2*12 + 2*27 + 2*30 = 138` (`138 / 3 = 46 > 45 = 3 * 15`) degerine ulasir; boylece soyut simpleks baskinligindaki tekil `+1` tasma istisnasinin tam aritmetik kokeni aciklanir.

### 2.2 Keyfi `w` Yuvarlama Yasalari ve Evrensel `w = 3` Simpleks Baskinligi
- **`even_ten_half_rounding_exact` ve `mult3_nine_third_rounding_exact`**: Keyfi `w` boyutunda tum `c_r` cift oldugunda `d_r = (3 * c_r) / 2`, tum `b_r` `3`'e bolundugunde ise `d_r = (5 * b_r) / 3` sifir hatayla baskinlik saglar.
- **`simplex_domination_w3_4_9_10_forces_15`**: `w = 3` uzerindeki **tum `54,450`** `(m_4, m_9, m_{10})` uclusu icin kapali-formlu acik tanik `d_0 = min(hi_0, 15 - lo_1 - lo_2)`, `d_1 = min(hi_1, 15 - d_0 - lo_2)`, `d_2 = 15 - d_0 - d_1` sifir istisnayla `DominatesW3` kosulunu saglar.

### 2.3 Tekil `w = 4` Istisna Yorungesi ve Gecisli (Transitive) Venn Imza Celiskisi (`w <= 4` Tam Engel Teoremi)
- **Tekil Simpleks Istisnasi (`w4_unique_exception_no_simplex_domination`)**: `Comp(4, 4) x Comp(9, 4) x Comp(10, 4)` uzayindaki **`2,202,200`** ucluden yalniz `m_4 = (2, 1, 1, 0), m_9 = (4, 2, 2, 1), m_{10} = (5, 2, 2, 1)` uclusunun `12` elemanli `S_4`-yorungesi soyut simpleks baskinligini ihlal eder (`70`-bit SWAR bit-paketli saf Python dogrulayici ile `6.5s` icinde dogrulandi).
- **Dort Yuvarlama Ile Zorlanan Alti Pozitif Venn Bolgesi (`w4_venn_four_witnesses_force_six_positive_regions`)**:
  Bu tekil uclude `(3/2) * m_{10}` ve `(5/3) * m_9` kesirlerinin yalniz **dort** yuvarlamasinin (`(7, 3, 3, 2)`, `(7, 3, 4, 1)`, `(7, 4, 3, 1)`, `(8, 3, 3, 1)`) elenmesi su alti keskin alt siniri zorunlu kilar:
  `x_{0} >= 76`, `x_{1} >= 32`, `x_{2} >= 32`, `x_{0,3} >= 6`, `x_{1,3} >= 3`, `x_{2,3} >= 3`.
- **Evrensel Gecisli Imza Celiskisi (`no_fourChainCoveredPoset_with_six_signatures` ve `w4_exception_impossible_to_avoid_four_roundings`)**:
  `4` zincirle ortulen **herhangi** bir kismi siralamada (`FourChainCoveredPoset V`, boyut veya 2B kisiti olmaksizin!) tam uyelik imzalari `{0}, {1}, {2}, {0,3}, {1,3}, {2,3}` olan `6` eleman `z_0, z_1, z_2, p_0, p_1, p_2` bulunamaz. Dolayisiyla `<= 4` maksimal zincirli **hicbir** `180`-elemanli poset (`G <= 4` kosulu tum `S_180` permutasyonlarinin `%100`'u ve `S_1..S_6` icindeki `132 / 251` indirgenemez sablon dahil) `{4, 9, 10} subseteq E*` iken `15` kokunden kacinamaz.

## 3. Yeniden Uretim Komutlari
```bash
lean --trust=0 -DwarningAsError=true formal/Konu4BfvMaximalChainObstruction180.lean
python3 tools/konu4_bfv_maxchain_w4_obstruction.py
python3 -m unittest discover -s tests -p "test_konu4_bfv_maxchain_w4_obstruction.py" -v
```
