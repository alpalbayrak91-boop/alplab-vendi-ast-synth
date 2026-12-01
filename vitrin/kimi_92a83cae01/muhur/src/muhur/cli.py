"""Muhur Komut Satiri Arayuzu (CLI).

Cikis kodlari:
- 0: Basarili muhurleme veya gecerli makbuz dogrulamasi
- 2: Tahrif edilmis makbuz / kriptografik dogrulama hatasi
- 3: Dosya okuma, JSON ayristirma, yasakli karakter veya sema hatasi
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any, Sequence

from .core import (
    FORBIDDEN_CHAR,
    IS_ID,
    MuhurError,
    canonical_jcs_bytes,
    seal_batch,
    seal_receipt,
    verify_bundle,
)

EXIT_OK = 0
EXIT_TAMPERED = 2
EXIT_INVALID_INPUT = 3


def _load_strict_json(path: Path) -> Any:
    try:
        raw_text = path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ValueError(f"Dosya okunamadi ({path}): {exc}") from exc

    if FORBIDDEN_CHAR in raw_text:
        raise ValueError("Ham dosyada yasakli karakter (chr(36)) tespit edildi.")

    def _reject_constant(const: str) -> Any:
        raise ValueError(f"Gecersiz JSON sayisal sabiti: {const}")

    try:
        data = json.loads(raw_text, parse_constant=_reject_constant)
    except json.JSONDecodeError as exc:
        raise ValueError(f"Bozuk JSON yapisi: {exc.msg}") from exc

    canonical_jcs_bytes(data)
    return data


def _handle_seal(input_path: Path, output_path: Path) -> int:
    try:
        payload = _load_strict_json(input_path)
        if isinstance(payload, list):
            sealed = seal_batch(payload, is_id=IS_ID)
        elif isinstance(payload, dict) and "records" in payload:
            records = payload["records"]
            if not isinstance(records, list):
                raise ValueError("'records' alani bir liste olmalidir.")
            custom_is_id = payload.get("is_id", IS_ID)
            if not isinstance(custom_is_id, str) or not custom_is_id.strip():
                raise ValueError("'is_id' bos olmayan bir dize olmalidir.")
            extra_meta = {
                k: v for k, v in payload.items() if k not in ("records", "is_id")
            }
            metadata = extra_meta if extra_meta else None
            sealed = seal_batch(records, is_id=custom_is_id, metadata=metadata)
        elif isinstance(payload, dict):
            custom_is_id = payload.get("is_id", IS_ID) if isinstance(payload.get("is_id"), str) else IS_ID
            sealed = seal_receipt(payload, is_id=custom_is_id)
        else:
            raise ValueError("Girdi JSON bir nesne veya kayit listesi olmalidir.")

        output_path.parent.mkdir(parents=True, exist_ok=True)
        rendered = json.dumps(sealed, ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        if FORBIDDEN_CHAR in rendered:
            raise ValueError("Uretilen ciktida yasakli karakter tespit edildi.")
        output_path.write_text(rendered, encoding="utf-8")
    except (ValueError, MuhurError, OSError) as exc:
        print(json.dumps({"status": "error", "reason": str(exc)}, ensure_ascii=False), file=sys.stderr)
        return EXIT_INVALID_INPUT

    print(
        json.dumps(
            {
                "status": "sealed",
                "is_id": sealed["is_id"],
                "bundle_type": sealed["bundle_type"],
                "tree_size": sealed["tree_size"],
                "merkle_root": sealed["merkle_root"],
                "bundle_sha256": sealed["bundle_sha256"],
                "output": str(output_path),
            },
            ensure_ascii=False,
        )
    )
    return EXIT_OK


def _handle_verify(receipt_path: Path) -> int:
    try:
        bundle = _load_strict_json(receipt_path)
        result = verify_bundle(bundle)
    except (ValueError, MuhurError, OSError) as exc:
        print(
            json.dumps({"status": "invalid_schema", "reason": str(exc)}, ensure_ascii=False),
            file=sys.stderr,
        )
        return EXIT_INVALID_INPUT

    if result["valid"]:
        print(
            json.dumps(
                {
                    "status": "verified",
                    "is_id": result["is_id"],
                    "bundle_type": result["bundle_type"],
                    "tree_size": result["tree_size"],
                    "merkle_root": result["merkle_root"],
                },
                ensure_ascii=False,
            )
        )
        return EXIT_OK

    print(
        json.dumps(
            {
                "status": "tampered",
                "is_id": result["is_id"],
                "errors": result["errors"],
            },
            ensure_ascii=False,
        ),
        file=sys.stderr,
    )
    return EXIT_TAMPERED


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="muhur",
        description="KONU-4 RFC 8785 JCS + RFC 6962 Merkle Muhurleme ve Dogrulama Araci",
    )
    subparsers = parser.add_subparsers(dest="command")

    seal_p = subparsers.add_parser("seal", help="JSON girdisini muhurler ve cikti dosyasina yazar.")
    seal_p.add_argument("--input", required=True, type=Path, help="Girdi JSON dosya yolu")
    seal_p.add_argument("--output", required=True, type=Path, help="Cikti muhurlu JSON dosya yolu")

    verify_p = subparsers.add_parser("verify", help="Muhurlu makbuz JSON dosyasini dogrular.")
    verify_p.add_argument("--receipt", required=True, type=Path, help="Dogrulanacak makbuz JSON yolu")

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(argv)
    except SystemExit as exc:
        code = exc.code if isinstance(exc.code, int) else EXIT_INVALID_INPUT
        return EXIT_OK if code == 0 else EXIT_INVALID_INPUT

    if args.command == "seal":
        return _handle_seal(args.input, args.output)
    if args.command == "verify":
        return _handle_verify(args.receipt)

    parser.print_help(sys.stderr)
    return EXIT_INVALID_INPUT


if __name__ == "__main__":
    raise SystemExit(main())
