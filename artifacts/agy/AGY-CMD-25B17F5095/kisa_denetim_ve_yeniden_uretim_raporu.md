# AGY-CMD-25B17F5095 Tek-Atim Atomik Icra ve Kanit Raporu (KIMI-96CA4AB070)

- **Komut ID:** `AGY-CMD-25B17F5095`
- **Paket Kodu / Hesap:** `KIMI-96CA4AB070` / `mahmutmaho3169@gmail.com`
- **Yuva / Model:** `aile2` / `gemini-4-carbon-high` (Tamamlayici Onceki Yuva: `aile3` / `gemini-4-neon-high`, `exit_code=0`, `213.4452s`)
- **Dis Baslangic / Bitis (UTC):** `2026-12-01T21:50:49.000000+00:00` -> `2026-12-01T21:55:49.000000+00:00` (`300.0` sn, gateway `_dc_shell` tavani; `agy --print-timeout 420s`)
- **Ic Dogrulama Baslangic / Bitis (UTC):** `2026-12-01T21:51:55.337119+00:00` -> `2026-12-01T21:55:27.199985+00:00` (`211.8628` sn)
- **Dis Cikis Kodu / Kok Neden:** `124` (`GATEWAY_DC_SHELL_300S_CAP_AFTER_INNER_VERIFY_COMPLETE`) — `inner_verify_25b17f5095.py` tum 5 kanit dosyasini urettikten 21.8 sn sonra `gateway.py:95` `min(timeout_s, 300)` tavani dis sarmalayiciyi sonlandirdi; `pgid_alive_after_cleanup=False` (`ZERO_ORPHANS`).
- **PG17 Baglanti Kaniti (`pg_baglan()`):** `ok=True`, `db=alplab`, `user=alplab`, `server=172.18.0.2:5432`
- **Yarisimsiz Yerel Unittest Kaniti (`origin/main`):** `exit_code=0`
- **Maliyet:** `0.0000 USD`

## Yeniden Uretim Komutu

```bash
HOME=/home/alp/agy-homes/aile2 XDG_CONFIG_HOME=/home/alp/agy-homes/aile2/.config XDG_DATA_HOME=/home/alp/agy-homes/aile2/.local/share DBUS_SESSION_BUS_ADDRESS=unix:path=/nonexistent/agy-no-keyring /home/alp/dunyalab/.venv/bin/python /home/alp/dunyalab/artifacts/agy/AGY-CMD-25B17F5095/run_atomic_agy_25b17f5095.py --yuva aile2 --home /home/alp/agy-homes/aile2 --model gemini-4-carbon-high
```
