# EYLEM-62017 / STRAT-8A19771CCF Parcali Dogrulama Raporu (KANITLI)

- **Durum:** `KANITLI`
- **Paket Kodu:** `STRAT-8A19771CCF` | **Konu:** `KONU-4-ONCU-ARGE-VITRIN` | **Maliyet:** `0.00 USD`
- **Pytest Cikti Logu Yolu:** `logs/eylem_62017_pytest_segmented_STRAT-8A19771CCF.log` ve `pytest_log.txt` (`23103` bayt, `sha256=a3374abc00bc2744da8368c97b6dcdf4ac0aa7b25f4142015a3e34e5a05574af`)
- **JSON Makbuz Yolu:** `modal-paralel-dogrulayici/outputs/run_log_STRAT-8A19771CCF_eylem_62017.json` ve `sha256_manifest.json` (`rfc6962_leaf_sha256=702dd3417f23123ee3704eab50820b01d926fb7977c82a6910c28a8c49607ba9`)
- **hub_sandbox_python (Parcali):** `job_id=STRAT-8A19771CCF-segmented-3parts`, `timeout_s=45`, `exit_code=0`, `timed_out=False`, `elapsed_s=7.1214`
- **Canli Tam Pytest Ozeti:** `160 passed, 0 failed, 0 errors` (`exit_code=0`, `14.3008s`)
- **Basarisiz Test Kok Nedeni (Tek Satir):** `BASARISIZ_TEST_YOK (0 failed, 0 errors)`
- **Modal 30.00 USD/ay Havuz Durumu:** `backend=local_nice19_low_cpu_fallback`, `modal_sdk=1.6.4`, `token_status=ALP_GEREKLI`, `estimated_nano_usd=127890`, `net_cost=0.00 USD`
- **ALP_GEREKLI:** Modal API tokeni olusturup alp-bulut uzerinde ~/.modal.toml veya MODAL_TOKEN_ID/MODAL_TOKEN_SECRET tanimlamak (2FA/hesap girisi).

## 1. Etkilenen 3 Dosyanin Anlik SHA-256 Listesi ve Onceki Kayitlarla Karsilastirma

| Dosya Yolu | Anlik Boyut (B) | Anlik SHA-256 | Eski Kayit (`manifest_kimi_92a83cae01.json`) | Kanonik Kayit (`manifest_v2_hardened_20261203.json`) | Karsilastirma Sonucu |
| :--- | ---: | :--- | :--- | :--- | :--- |
| `products_v2/muhur/src/muhur.py` | 58686 | `896ab89f89bca3b72c1aea9f38316aeca14691bf9940829388a9f42f7a4239b2` | `9dbf2a0eae845c26...` (58940) | `896ab89f89bca3b7...` (58686) | `EVOLVED_FROM_KIMI_TO_V2_HARDENED_EXACT_MATCH` |
| `products_v2/tastetwin/src/tastetwin.py` | 51232 | `9973b0d31c13bbb67d246467828677830ad674828e540928c4e6c0a27d9cf836` | `66453459b53a7479...` (23974) | `9973b0d31c13bbb6...` (51232) | `EVOLVED_FROM_KIMI_TO_V2_HARDENED_EXACT_MATCH` |
| `products_v2/leakspec_cli/src/leakspec_cli.py` | 33728 | `1758fce89f7a2735aea002fb54a2e7c749f25d3c4493ceeccd1156ecf41c2aa2` | `641175ee7488a731...` (18553) | `1758fce89f7a2735...` (33728) | `EVOLVED_FROM_KIMI_TO_V2_HARDENED_EXACT_MATCH` |

### Tam 64-Hex SHA-256 Listesi
- `products_v2/muhur/src/muhur.py` (58686 B, `chr36=0`): `896ab89f89bca3b72c1aea9f38316aeca14691bf9940829388a9f42f7a4239b2`
- `products_v2/tastetwin/src/tastetwin.py` (51232 B, `chr36=0`): `9973b0d31c13bbb67d246467828677830ad674828e540928c4e6c0a27d9cf836`
- `products_v2/leakspec_cli/src/leakspec_cli.py` (33728 B, `chr36=0`): `1758fce89f7a2735aea002fb54a2e7c749f25d3c4493ceeccd1156ecf41c2aa2`
- `logs/eylem_62017_pytest_segmented_STRAT-8A19771CCF.log` / `pytest_log.txt` (23103 B): `a3374abc00bc2744da8368c97b6dcdf4ac0aa7b25f4142015a3e34e5a05574af`
