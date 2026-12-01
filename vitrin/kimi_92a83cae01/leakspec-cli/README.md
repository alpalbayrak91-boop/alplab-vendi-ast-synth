# leakspec-cli

İş Kimliği (`is_id`): `IS-KONU4-LEAKSPEC-CLI-AST-TEMPORAL-20261201`

`leakspec-cli`, yalnızca Python standart kütüphanesi (`>=3.11`) kullanarak tablosal/zamansal veri kümelerinde ve Python ön-işleme boru hatlarında veri sızıntısını (data leakage) denetleyen deterministik bir komut satırı aracıdır. JSON tanı raporu ve SARIF v2.1.0 çıktısı üretir.

## Denetlenen 4 Sızıntı Kuralı

| Kural Kodu | Kategori | Açıklama |
| :--- | :--- | :--- |
| `LS-SPLIT-001` | Bölünme ve Yakın-Kopya Sızıntısı | `train` ve `test` kümeleri arasında birebir kayıt kimliği (`id`) kesişimini ve 64-bit SimHash (`blake2b` tabanlı Hamming uzaklığı `<= 3`) yakın-kopya özellik sızıntısını tespit eder. |
| `LS-TIME-001` | Zamansal Sıra ve Embargo İhlali | Negatif ve `bool` indeks koruyucusu altında küme içi zaman damgası monotonluğunu (`ts[i] <= ts[i+1]`) ve küme arası embargo boşluğunu (`min_test_ts - max_train_ts >= embargo_sec`) doğrular. |
| `LS-TARGET-001` | Doğrudan Hedef Sızıntısı | Özellik (`feature`) sütunlarında hedef (`target`) sütununun birebir kopyasını, deterministik etiket eşlemesini veya tam doğrusal korelasyonunu (`abs(r) >= 0.9999`) yakalar. |
| `LS-AST-001` | Python AST Ön-İşleme Sızıntısı | KONU-4 statik AST analiz operatörü ile verilen Python boru hattında `train_test_split` öncesinde (veya bölünmemiş tam veri / test verisi üzerinde) `fit` ya da `fit_transform` çağrılmasını tespit eder. |

## CLI Argümanları

Komut sözdizimi:

```text
python3 src/leakspec_runner.py audit --dataset <json> [--pipeline <py>] [--embargo-sec <int>] [--output <json>] [--sarif-out <json>]
```

Parametreler:

- `--dataset <json>` (zorunlu): `train` ve `test` kayıt dizilerini içeren veri kümesi JSON dosyası.
- `--pipeline <py>` (isteğe bağlı): `LS-AST-001` kuralıyla statik olarak analiz edilecek Python boru hattı betiği.
- `--embargo-sec <int>` (isteğe bağlı, varsayılan `0`): `min_test_ts - max_train_ts` için zorunlu minimum saniye boşluğu (negatif olmayan tam sayı).
- `--output <json>` (isteğe bağlı): Yapılandırılmış denetim raporunun yazılacağı JSON dosya yolu.
- `--sarif-out <json>` (isteğe bağlı): OASIS SARIF v2.1.0 uyumlu statik/veri denetim çıktısının yazılacağı JSON dosya yolu.

## Çıkış Kodları

| Çıkış Kodu | Durum (`status`) | Anlamı |
| :--- | :--- | :--- |
| `0` | `CLEAN` | Veri kümesi ve boru hattında hiçbir sızıntı kuralı ihlal edilmedi. |
| `2` | `LEAK_DETECTED` | En az bir sızıntı kuralı (`LS-SPLIT-001`, `LS-TIME-001`, `LS-TARGET-001`, `LS-AST-001`) ihlal edildi; tanı özeti `stderr` ve JSON çıktısına yazılır. |
| `3` | `INPUT_ERROR` | Eksik dosya, bozuk JSON, Python sözdizimi hatası veya geçersiz veri şeması; ham traceback yerine kontrollü hata mesajı `stderr` üzerine yazılır. |

## Örnek Çağrılar

Temiz veri kümesi ve temiz boru hattı doğrulaması (`exit_code=0`):

```bash
python3 src/leakspec_runner.py audit \
  --dataset examples/clean_dataset.json \
  --pipeline examples/clean_pipeline.py \
  --embargo-sec 3600 \
  --output examples/clean_output.json
```

Sızıntılı veri kümesi ve sızıntılı boru hattı denetimi (`exit_code=2`):

```bash
python3 src/leakspec_runner.py audit \
  --dataset examples/leaky_dataset.json \
  --pipeline examples/leaky_pipeline.py \
  --embargo-sec 3600 \
  --output examples/leaky_output.json \
  --sarif-out reports/leaky_audit.sarif.json
```

Eksik veya bozuk girdi kontrolü (`exit_code=3`):

```bash
python3 src/leakspec_runner.py audit --dataset examples/nonexistent.json
```

Test paketini çalıştırma (tutarlar `USD` cinsinden temsil edilir):

```bash
PYTHONPATH=src pytest -v
```
