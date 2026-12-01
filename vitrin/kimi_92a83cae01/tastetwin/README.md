# TasteTwin (`IS-KONU4-TASTETWIN-VENDI-ALLERGEN-20261201`)

TasteTwin, yalnızca Python standart kütüphanesi üzerine inşa edilmiş, sıfır sızıntılı **14-bit AB-1169 alerjen güvenlik kapısı**, **USD bütçe üst sınırı filtresi**, **boyutlu duyusal damak vektörü kosinüs ikiz benzerliği** ve **KONU-4 Schur-Hadamard Vendi Çeşitlilik Skoru** ile çalışan deterministik bir menü seçki (slate recommendation) motorudur.

## Mimari Özeti

1. **Şema ve Kimlik Doğrulama**: Tüm kimlikler `\A[A-Za-z0-9_.-]{1,64}\Z` düzenli ifadesi ile doğrulanır; eksik veya hatalı tipler `ValidationError` üretir ve CLI katmanında `exit_code=2` ile raporlanır.
2. **14-Bit AB-1169 Sert Alerjen Güvenlik Kapısı**: AB 1169/2011 Ek II kapsamındaki 14 temel alerjen (`0..13` bitleri, maske aralığı `0..16383`) bit düzeyinde denetlenir. `(allergen_mask & candidate_mask) == 0` koşulunu sağlamayan her aday sıfır toleransla elenir.
3. **USD Bütçe Üst Sınırı Filtresi**: Aday yemeğin `price_usd` değeri kullanıcının `max_budget_usd` üst sınırını aşıyorsa (`price_usd > max_budget_usd`) seçki havuzundan çıkarılır.
4. **Duyusal Damak İkizi Benzerliği (`cosine_similarity`)**: Kullanıcının çok boyutlu duyusal damak vektörü ile her adayın duyusal vektörü arasındaki L2-normalize kosinüs benzerliği hesaplanır.
5. **KONU-4 Schur-Hadamard Vendi Çeşitlilik Skoru ve Seçici (`recommend_slate`)**:
   - Adayların L2-normalize birincil duyusal Gram matrisi `G_s` ile ikincil doku/mutfak Gram matrisi `G_t` eleman bazlı **Schur-Hadamard çarpımı** (`K = G_s o G_t`) ile birleştirilir. Schur çarpım teoremi gereği `K` simetrik, pozitif yarı-belirli (PSD) ve birim köşegenlidir (`K_ii = 1`).
   - Normalize çekirdek `A = K / m` üzerinden iki mertebeli Vendi çeşitliliği hesaplanır:
     - `vendi_score_q1`: Jacobi simetrik özdeğer ayrıştırması ile özdeğer Shannon/von Neumann entropisi üsteli `exp(-sum(lambda_i * ln(lambda_i)))`.
     - `vendi_score_q2`: Çarpışma (Rényi `q=2`) Vendi skoru `1 / tr(A^2) = m^2 / sum_{i,j} K_{ij}^2`. Özdeş klonlarda tam olarak `1.0`, birbirine dik `m` adayda `m` değerini alır.
   - **Greedy Incumbent-as-Ingredient** seçicisi, mevcut yerleşik bileşenleri (`incumbent_ids` veya en yüksek ikiz skorlu çapa adayı) başlangıç malzemesi kabul ederek her adımda ortalama damak ikiz uyumu ile normalize `vendi_score_q2` kazancını birlikte maksimize eder; klon yemek yığılmasını önler ve baz kosinüs sıralamasına kıyasla `vendi_q2_lift` kazancını raporlar.

## Dizin Yapısı

- `pyproject.toml` ve `requirements.txt`: Python >=3.11 paket ve pytest tanımları
- `src/tastetwin/engine.py`: Alerjen kapısı, bütçe filtresi, kosinüs ikiz benzerliği, Schur-Hadamard çekirdeği, `vendi_score_q1`, `vendi_score_q2` ve `recommend_slate`
- `src/tastetwin/cli.py` ve `src/tastetwin_cli.py`: `run --input <json> --output <json>` komut satırı arayüzü
- `examples/sample_input.json` ve `examples/sample_output.json`: Gerçekçi uçtan uca örnek girdi ve CLI çıktısı
- `tests/test_tastetwin.py`: Kapsamlı birim ve uçtan uca doğrulama testleri
- `reports/test_report.json`: Test koşumu, CLI doğrulaması ve dosya `sha256` özetleri

## Uçtan Uca Çalıştırma ve Test Komutları

`tastetwin/` dizini içinden doğrudan çalıştırma:

```bash
python3 src/tastetwin_cli.py run --input examples/sample_input.json --output examples/sample_output.json
```

Test paketini çalıştırma:

```bash
PYTHONPATH=src pytest -v
```
