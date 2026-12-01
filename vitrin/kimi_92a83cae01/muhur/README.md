# Muhur (`IS-KONU4-MUHUR-MERKLE-JCS-20261201`)

`muhur`, yalnizca Python standart kutuphanesi uzerine insa edilmis deterministik kriptografik makbuz ve kayit muhurleme moduludur. Uc cekirdek katmani birlestirir:

1. **RFC 8785 Deterministik Kanonik JSON (`canonical_jcs_bytes`)**:
   - UTF-16 kod birimi siralamasina gore nesne anahtari kanoniklestirme.
   - `-0.0 -> 0` ve tamsayi degerli kayan nokta normalizasyonu (`42.0 -> 42`, ECMAScript/RFC 8785 sayi bicimlendirme kurallari).
   - `NaN`, `Infinity` ve yasakli `chr(36)` karakteri icin fail-closed `MuhurValidationError` reddi (para birimi yalnizca `USD` olarak temsil edilir).
2. **RFC 6962 Alan-Ayrimli Ikili Merkle Agaci**:
   - Yaprak dugumu ozeti: `SHA-256(0x00 || JCS_BYTES)` (`leaf_digest`).
   - Ic dugum ozeti: `SHA-256(0x01 || SOL_OZET || SAG_OZET)` (`node_digest`).
   - Tekil makbuz muhurleme (`seal_receipt`), toplu kayit muhurleme (`seal_batch`), kapsama kaniti uretimi (`build_inclusion_proof`) ve topoloji-duyarli kanit/zarf dogrulamasi (`verify_inclusion_proof`, `verify_bundle`).
3. **KONU-4 Python AST Yapisal Parmak Izi (`ast_structural_sha256`)**:
   - Python kaynak kodunu soyut sozdizimi agacina (`ast.AST`) ayristirir; yorum, bosluk ve bicimlendirme farklarindan bagimsiz deterministik SHA-256 yapisal ozet cikarir.

## Dizin Yapisi

```text
muhur/
  pyproject.toml
  requirements.txt
  README.md
  src/
    muhur_cli.py
    muhur/
      __init__.py
      core.py
      cli.py
  examples/
    sample_input.json
    sample_output.json
  tests/
    test_muhur.py
  reports/
    test_report.json
```

## CLI Kullanimi

### 1. Muhurleme (`seal`)

```bash
python3 src/muhur_cli.py seal --input examples/sample_input.json --output examples/sample_output.json
```

Alternatif olarak modul uzerinden:

```bash
PYTHONPATH=src python3 -m muhur.cli seal --input examples/sample_input.json --output examples/sample_output.json
```

Basarili islem `exit_code=0` dondurur ve `merkle_root` ile `bundle_sha256` bilgilerini JSON olarak standart ciktiya yazar.

### 2. Dogrulama (`verify`)

```bash
python3 src/muhur_cli.py verify --receipt examples/sample_output.json
```

Cikis kodlari:
- `0`: Makbuz zarfi, tum yaprak ozetleri, RFC 6962 kapsama kanitlari ve `bundle_sha256` gecerli.
- `2`: Kayit verisi, yaprak ozeti, Merkle kapsama kaniti veya zarf ust verisi tahrif edilmis.
- `3`: Dosya okunamadi, JSON gecersiz, yasakli `chr(36)` iceriyor veya makbuz semasi bozuk.

## Test Komutu

```bash
PYTHONPATH=src pytest -v
```

## Ornek Girdi ve Cikti Ozeti

- **Ornek Girdi (`examples/sample_input.json`)**: `IS-KONU4-MUHUR-MERKLE-JCS-20261201` kimligi altinda `USD` para birimli uc adet B2B / Ar-Ge kaydi (`REC-ARGE-001`, `REC-B2B-002`, `REC-ARGE-003`) icerir.
- **Ornek Cikti (`examples/sample_output.json`)**: CLI `seal` alt komutu tarafindan uretilmis gercek zarf ciktisidir; `merkle_root`, modulun `ast_structural_sha256` parmak izi, her kayit icin `canonical_jcs_sha256`, `0x00` alan-ayrimli `leaf_hash`, `inclusion_proof` adimlari ve zarf genel `bundle_sha256` muhrunu barindirir.
