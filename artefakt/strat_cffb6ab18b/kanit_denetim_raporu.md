# Kanıt Denetim Raporu: STRAT-CFFB6AB18B (Erdős #272, Zarankiewicz K_{3,3} ve Erdős–Gyárfás #64)

- **Görev / Paket Kodu:** `STRAT-CFFB6AB18B` (`id: 69169a93-a8e1-49dc-be20-dd406c71ee6f`)
- **Çalışma Konusu:** `KONU-4-ONCU-ARGE-VITRIN`
- **Tarih / Ortam:** `2026-12-01` | Lean `4.36.0` (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, `--trust=0 -DwarningAsError=true`), Python `3.12` + OR-Tools CP-SAT, `g++ -O3 -std=c++20 -fopenmp`
- **Ek Maliyet / Tampon Kuralı:** `0.0000 USD` (sıfır para sembolü; YKS yüzde 10 çalışma tamponuna dokunulmadı)
- **Karar İlkesi:** Yeniden üretilebilir sert kanıt (`exit_code=0 + sha256`) bulunmayan hiçbir iddia "çözüldü" olarak işaretlenmemiştir. Lean 4 dosyalarında evrensel yapısal ispatlar (`omega`), sonlu tanık kontrolleri (`decide` — açıkça `[FINITE_DECIDE]` olarak etiketli) ve açık/sertifikasız adımlar (`sorry` envanteri) birbirinden kesin olarak ayrılmıştır.

## 1. RAPORDA_KALDI Kök Neden Tespiti

1. **Sertifikasız Görsel/PDF Artefaktları ve Hayalet Dosyalar:** `v2.0.0-frontier-2026` sürümünde `z(23,24;3,3) <= 233` ve `z(24,24;3,3) <= 242` iddiaları statik PDF olarak yayımlanmış, son adım `456 (a,b)` eleme betiği ve DRAT UNSAT sertifikası depoya konulmamıştır (`zaran_234_p10.log` içinde `19` çift `UNKNOWN`); ayrıca `SHA256SUMS.txt` içinde listelenen `erdos_272/run_e272.out` ve `run_e272_min3.out` dosyaları dizinde mevcut değildir.
2. **arXiv vs. Hexagon Kaynak Çarpışması (`2611.01224v1`):** Canlı [arXiv:2611.01224v1](https://arxiv.org/abs/2611.01224v1) kaydı (`2026-10-31`) Mantero, Mastroeni ve McCullough'un *"Quadratic and Koszul Licci Ideals"* (`math.AC`) makalesidir; Jason Davies'in Zarankiewicz ön-baskısı yalnızca [Hexagon 2611.01224v1](https://hexagonmath.org/2611.01224v1) (`2026-11-28`) üzerindedir (`arXiv:2611.01224` atfı **DOGRULANMADI**).
3. **Kaynakça Hataları ve Öncelik Durumu:** [arXiv:2607.23004v1](https://arxiv.org/abs/2607.23004v1) (Zhanfu Yang, `2026-07-25`) ve [arXiv:2609.04686v1](https://arxiv.org/abs/2609.04686v1) (Daniel Garcia, `2026-09-04`) gerçektir; ancak `albayrak_erdos_gyarfas_8546.tex` kaynakçasında `L. M. Garcia` ön adı, `f(5)<=690 / H_11` iddiası, `arXiv:2511.07247` yazar listesi ve `Zenodo 24604702` (Bailey Pillon, `2026-11-26`) yazar/başlık bilgileri hatalıdır. `f(5) <= 370` önceliği Kias Henry'dedir ([Zenodo 23886386](https://zenodo.org/records/23886386), `2026-11-03`).

## 2. Lean 4.36.0 İskeletleri ve Tam `sorry` Envanteri (`exit_code=0`)

- `Erdos272FormalSkeleton.lean`: `4` evrensel (`omega`), `2` sonlu (`decide`), `4` `sorry` (`SORRY-E272-1..4`, `t(13)=82` sertifikasız olduğu için `SORRY-E272-2` açık).
- `Zarankiewicz23x24_24x24Skeleton.lean`: `5` evrensel (`omega`), `3` sonlu (`decide` — `[7,7,7]` regresyonu + `24x24` `240` bir ve `23x24` `230` bir 3-düzlemli tanıkları), `4` `sorry` (`SORRY-ZAR-1..4`, `(2,9)` ve `(2,10)` DRAT beklediği için `z(23,24)<=233` ve `z(24,24)<=242` `RAPORDA_KALDI`).
- `ErdosGyarfas64Skeleton.lean`: `5` evrensel (`omega` — `g >= 15` komşu `H_7` geçerliliği, `8,546` / `8,604` mertebe özdeşlikleri ve `AGL(1,29)` yörünge imkânsızlığı), `2` sonlu (`decide` — `H_7` `s_min(u)=2, s_min(v-w)=3` ve Tutte–Coxeter `370` penceresi), `3` `sorry` (`SORRY-EG64-1..3`).

## 3. Doğrulanmış Tanıklar ve Sayısal Denetim

- **Zarankiewicz:** CP-SAT ile sıfırdan sentezlenen `24x24` 3-düzlemli (`C_3 x Q_8`, `[[24,40,16],[16,24,40],[40,16,24]]`) tanık (`240` bir) ve Tabu (`6,000` adım) + CP-SAT LNS ile doğrulanan `23x24` 3-düzlemli (`[[24,40,16],[16,24,40],[35,14,21]]`) tanık (`230` bir); `15` grubun tam CP-SAT taramasında `6` değil **9 grubun** `240` bir verdiği kanıtlandı.
- **Erdős #272:** C++20 `verify_fz_fast_3_14` ile `3 <= N <= 14` (`109,142` kanonik çift) `|F_z| <= C(N,2)` sınırı (`exit_code=0`) ve CP-SAT ile `N = 3..7` kesin `t(N) = B(N)`, `t_ns(N) = C(N,2) + 1` değerleri yeniden üretildi.
- **Erdős–Gyárfás #64:** 8-prizma negatif kontrollü C++20 `verify_f6_explicit` ile `G8546` (`8,546` köşe, `248 H_7 + 454 H_15`) ve `G8604` (`8,604` köşe, `S(31)`) üzerinde `C_4 = C_8 = C_16 = 0` (`exit_code=0`) doğrulandı.
