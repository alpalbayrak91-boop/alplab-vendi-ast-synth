"""KONU-4 Muhur Cekirdek Modulu.

Bilesenler:
- RFC 8785 uyumlu deterministik JSON kanoniklestirme (JCS)
- RFC 6962 alan-ayrimli (0x00 yaprak, 0x01 ic dugum) ikili Merkle agaci
- Python AST yapisal parmak izi (ast_structural_sha256)
- Tekil ve toplu makbuz muhurleme ile butunluk dogrulama
"""

from __future__ import annotations

import ast
import hashlib
import hmac
import math
import re
from decimal import Decimal
from pathlib import Path
from typing import Any

IS_ID = "IS-KONU4-MUHUR-MERKLE-JCS-20261201"
SCHEMA_VERSION = "muhur.v1"
FORBIDDEN_CHAR = chr(36)
HEX64_RE = re.compile(r"\A[0-9a-f]{64}\Z")


class MuhurError(Exception):
    """Temel Muhur istisnasi."""


class MuhurValidationError(MuhurError, ValueError):
    """Gecersiz veri, NaN/Infinity veya yasakli karakter istisnasi (fail-closed)."""


class MuhurSchemaError(MuhurError, ValueError):
    """Bozuk zarf veya eksik/hatali makbuz semasi istisnasi."""


def _reject_forbidden_text(text: str, context: str = "metin") -> None:
    if not isinstance(text, str):
        raise MuhurValidationError(f"{context} str tipinde olmalidir.")
    if FORBIDDEN_CHAR in text:
        raise MuhurValidationError(
            f"Yasakli karakter (chr(36)) tespit edildi ({context}); para birimi icin USD kullanin."
        )
    for ch in text:
        code = ord(ch)
        if 0xD800 <= code <= 0xDFFF:
            raise MuhurValidationError(f"Gecersiz tekil UTF-16 vekil kod noktasi ({context}).")


def _encode_jcs_string(value: str) -> str:
    _reject_forbidden_text(value, "JSON dizesi")
    out: list[str] = ['"']
    escapes = {
        0x08: "\\b",
        0x09: "\\t",
        0x0A: "\\n",
        0x0C: "\\f",
        0x0D: "\\r",
        0x22: '\\"',
        0x5C: "\\\\",
    }
    for ch in value:
        code = ord(ch)
        if code in escapes:
            out.append(escapes[code])
        elif code < 0x20:
            out.append(f"\\u{code:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _format_jcs_float(value: float) -> str:
    if math.isnan(value) or math.isinf(value):
        raise MuhurValidationError("NaN ve Infinity degerleri RFC 8785 JCS icinde yasaktir.")
    if value == 0.0:
        return "0"

    negative = value < 0.0
    abs_val = -value if negative else value
    dec = Decimal(repr(abs_val)).normalize()
    _, digit_tuple, exponent = dec.as_tuple()
    if not digit_tuple:
        return "0"

    digits = "".join(str(d) for d in digit_tuple)
    k = len(digits)
    n = k + int(exponent)

    if k <= n <= 21:
        body = digits + ("0" * (n - k))
    elif 0 < n <= 21:
        body = f"{digits[:n]}.{digits[n:]}"
    elif -6 < n <= 0:
        body = "0." + ("0" * (-n)) + digits
    else:
        sci_exp = n - 1
        exp_sign = "+" if sci_exp >= 0 else "-"
        mantissa = digits if k == 1 else f"{digits[0]}.{digits[1:]}"
        body = f"{mantissa}e{exp_sign}{abs(sci_exp)}"

    return f"-{body}" if negative else body


def _utf16_sort_key(key: str) -> bytes:
    _reject_forbidden_text(key, "JSON nesne anahtari")
    return key.encode("utf-16-be")


def _serialize_jcs(value: Any) -> str:
    if value is None:
        return "null"
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, float):
        return _format_jcs_float(value)
    if isinstance(value, str):
        return _encode_jcs_string(value)
    if isinstance(value, (list, tuple)):
        return "[" + ",".join(_serialize_jcs(item) for item in value) + "]"
    if isinstance(value, dict):
        for k in value.keys():
            if not isinstance(k, str):
                raise MuhurValidationError("Tum JSON nesne anahtarlari str olmalidir.")
        sorted_items = sorted(value.items(), key=lambda kv: _utf16_sort_key(kv[0]))
        rendered = [
            f"{_encode_jcs_string(k)}:{_serialize_jcs(v)}" for k, v in sorted_items
        ]
        return "{" + ",".join(rendered) + "}"
    raise MuhurValidationError(f"Desteklenmeyen JCS veri tipi: {type(value).__name__}")


def canonical_jcs_bytes(value: Any) -> bytes:
    """RFC 8785 uyumlu deterministik kanonik JSON UTF-8 bayt dizisi uretir."""
    return _serialize_jcs(value).encode("utf-8")


def canonical_jcs_sha256(value: Any) -> str:
    """Verinin kanonik JCS baytlari uzerinden SHA-256 hex ozetini dondurur."""
    return hashlib.sha256(canonical_jcs_bytes(value)).hexdigest()


def _validate_hex64(digest: str, label: str = "sha256") -> str:
    if not isinstance(digest, str) or not HEX64_RE.match(digest):
        raise MuhurSchemaError(f"Gecersiz 64-karakter kucuk harf hex {label} ozeti.")
    return digest


def leaf_digest(leaf_bytes: bytes) -> str:
    """RFC 6962 Bolum 2.1 yaprak ozeti: SHA-256(0x00 || leaf_bytes)."""
    if not isinstance(leaf_bytes, (bytes, bytearray, memoryview)):
        raise MuhurValidationError("leaf_bytes bayt dizisi olmalidir.")
    return hashlib.sha256(b"\x00" + bytes(leaf_bytes)).hexdigest()


def node_digest(left_hex: str, right_hex: str) -> str:
    """RFC 6962 Bolum 2.1 ic dugum ozeti: SHA-256(0x01 || left || right)."""
    left_clean = _validate_hex64(left_hex, "sol dugum")
    right_clean = _validate_hex64(right_hex, "sag dugum")
    payload = b"\x01" + bytes.fromhex(left_clean) + bytes.fromhex(right_clean)
    return hashlib.sha256(payload).hexdigest()


def _largest_power_of_two_less_than(n: int) -> int:
    return 1 << ((n - 1).bit_length() - 1)


def _mth_from_leaf_hashes(leaf_hashes: list[str]) -> str:
    n = len(leaf_hashes)
    if n == 0:
        return hashlib.sha256(b"").hexdigest()
    if n == 1:
        return _validate_hex64(leaf_hashes[0], "yaprak")
    k = _largest_power_of_two_less_than(n)
    left = _mth_from_leaf_hashes(leaf_hashes[:k])
    right = _mth_from_leaf_hashes(leaf_hashes[k:])
    return node_digest(left, right)


def compute_merkle_root(records_or_bytes: list[Any]) -> str:
    """Kayit veya bayt listesinden RFC 6962 Merkle kok ozetini hesaplar."""
    if not records_or_bytes:
        return hashlib.sha256(b"").hexdigest()
    leaf_hashes: list[str] = []
    for item in records_or_bytes:
        raw = bytes(item) if isinstance(item, (bytes, bytearray)) else canonical_jcs_bytes(item)
        leaf_hashes.append(leaf_digest(raw))
    return _mth_from_leaf_hashes(leaf_hashes)


def _path_from_leaf_hashes(leaf_hashes: list[str], index: int) -> list[dict[str, str]]:
    n = len(leaf_hashes)
    if n == 1:
        return []
    k = _largest_power_of_two_less_than(n)
    if index < k:
        sub_path = _path_from_leaf_hashes(leaf_hashes[:k], index)
        sibling = _mth_from_leaf_hashes(leaf_hashes[k:])
        sub_path.append({"position": "right", "hash": sibling})
        return sub_path
    sub_path = _path_from_leaf_hashes(leaf_hashes[k:], index - k)
    sibling = _mth_from_leaf_hashes(leaf_hashes[:k])
    sub_path.append({"position": "left", "hash": sibling})
    return sub_path


def _expected_positions(index: int, tree_size: int) -> list[str]:
    if tree_size <= 0 or index < 0 or index >= tree_size:
        raise MuhurValidationError("Gecersiz yaprak indeksi veya agac boyutu.")
    if tree_size == 1:
        return []
    k = _largest_power_of_two_less_than(tree_size)
    if index < k:
        return _expected_positions(index, k) + ["right"]
    return _expected_positions(index - k, tree_size - k) + ["left"]


def build_inclusion_proof(records_or_leaf_hashes: list[Any], index: int, *, prehashed: bool = False) -> list[dict[str, str]]:
    """RFC 6962 uyumlu Merkle kapsama kaniti uretir."""
    if not isinstance(records_or_leaf_hashes, list) or len(records_or_leaf_hashes) == 0:
        raise MuhurValidationError("Kapsama kaniti icin en az bir yaprak gereklidir.")
    if not isinstance(index, int) or isinstance(index, bool) or not (0 <= index < len(records_or_leaf_hashes)):
        raise MuhurValidationError("Yaprak indeksi sinirlar disinda.")
    if prehashed:
        leaf_hashes = [_validate_hex64(h, "yaprak") for h in records_or_leaf_hashes]
    else:
        leaf_hashes = [
            leaf_digest(bytes(item) if isinstance(item, (bytes, bytearray)) else canonical_jcs_bytes(item))
            for item in records_or_leaf_hashes
        ]
    return _path_from_leaf_hashes(leaf_hashes, index)


def verify_inclusion_proof(
    record_or_bytes: Any,
    proof: list[dict[str, str]],
    expected_root: str,
    *,
    leaf_index: int | None = None,
    tree_size: int | None = None,
    is_leaf_hash: bool = False,
) -> bool:
    """RFC 6962 kapsama kanitini beklenilen Merkle koku ve agac topolojisine gore dogrular."""
    try:
        clean_root = _validate_hex64(expected_root, "merkle_root")
        if not isinstance(proof, list):
            return False
        if (leaf_index is None) != (tree_size is None):
            return False
        if leaf_index is not None and tree_size is not None:
            expected_pos = _expected_positions(leaf_index, tree_size)
            if len(proof) != len(expected_pos):
                return False
        else:
            expected_pos = None

        if is_leaf_hash:
            current = _validate_hex64(record_or_bytes, "leaf_hash")
        elif isinstance(record_or_bytes, (bytes, bytearray)):
            current = leaf_digest(bytes(record_or_bytes))
        else:
            current = leaf_digest(canonical_jcs_bytes(record_or_bytes))

        for idx, step in enumerate(proof):
            if not isinstance(step, dict):
                return False
            position = step.get("position")
            sibling_hash = _validate_hex64(step.get("hash", ""), "proof.hash")
            if expected_pos is not None and position != expected_pos[idx]:
                return False
            if position == "left":
                current = node_digest(sibling_hash, current)
            elif position == "right":
                current = node_digest(current, sibling_hash)
            else:
                return False

        return hmac.compare_digest(current, clean_root)
    except MuhurError:
        return False


def _ast_node_to_canonical(node: Any) -> Any:
    if isinstance(node, ast.AST):
        fields_repr: dict[str, Any] = {}
        for field_name, field_val in ast.iter_fields(node):
            fields_repr[field_name] = _ast_node_to_canonical(field_val)
        return {
            "node": type(node).__name__,
            "fields": fields_repr,
        }
    if isinstance(node, list):
        return [_ast_node_to_canonical(item) for item in node]
    if node is None or isinstance(node, (bool, int, str)):
        return node
    if isinstance(node, float):
        if math.isnan(node) or math.isinf(node):
            return {"float_special": repr(node)}
        return node
    if isinstance(node, bytes):
        return {"bytes_hex": node.hex()}
    if isinstance(node, complex):
        return {"complex": [node.real, node.imag]}
    if node is Ellipsis:
        return {"ellipsis": True}
    return {"repr": repr(node)}


def ast_structural_sha256(source_code: str) -> str:
    """Python kaynak kodunun AST dugum yapisindan deterministik SHA-256 parmak izi uretir."""
    _reject_forbidden_text(source_code, "Python kaynak kodu")
    try:
        tree = ast.parse(source_code, mode="exec")
    except SyntaxError as exc:
        raise MuhurValidationError(f"Gecersiz Python sozdizimi: {exc.msg}") from exc
    canonical_ast = _ast_node_to_canonical(tree)
    return canonical_jcs_sha256(canonical_ast)


def _default_module_ast_sha256() -> str:
    source = Path(__file__).read_text(encoding="utf-8")
    return ast_structural_sha256(source)


def seal_batch(
    records: list[Any],
    *,
    is_id: str = IS_ID,
    metadata: dict[str, Any] | None = None,
    source_code: str | None = None,
) -> dict[str, Any]:
    """Birden fazla kaydi RFC 8785 JCS + RFC 6962 Merkle agaci ile muhurler."""
    _reject_forbidden_text(is_id, "is_id")
    if not isinstance(records, list) or len(records) == 0:
        raise MuhurValidationError("seal_batch en az bir kayit iceren bir liste gerektirir.")
    if metadata is not None:
        if not isinstance(metadata, dict):
            raise MuhurValidationError("metadata sozluk tipinde olmalidir.")
        canonical_jcs_bytes(metadata)

    jcs_digests: list[str] = []
    leaf_hashes: list[str] = []
    for rec in records:
        jcs_bytes = canonical_jcs_bytes(rec)
        jcs_digests.append(hashlib.sha256(jcs_bytes).hexdigest())
        leaf_hashes.append(leaf_digest(jcs_bytes))

    merkle_root = _mth_from_leaf_hashes(leaf_hashes)
    entries: list[dict[str, Any]] = []
    for idx, rec in enumerate(records):
        entries.append(
            {
                "leaf_index": idx,
                "record": rec,
                "canonical_jcs_sha256": jcs_digests[idx],
                "leaf_hash": leaf_hashes[idx],
                "inclusion_proof": _path_from_leaf_hashes(leaf_hashes, idx),
            }
        )

    code_fingerprint = (
        ast_structural_sha256(source_code)
        if source_code is not None
        else _default_module_ast_sha256()
    )

    envelope_body: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "bundle_type": "batch",
        "is_id": is_id,
        "tree_size": len(records),
        "merkle_root": merkle_root,
        "ast_structural_sha256": code_fingerprint,
        "entries": entries,
    }
    if metadata is not None:
        envelope_body["metadata"] = metadata

    bundle_digest = canonical_jcs_sha256(envelope_body)
    return {**envelope_body, "bundle_sha256": bundle_digest}


def seal_receipt(
    record: Any,
    *,
    is_id: str = IS_ID,
    metadata: dict[str, Any] | None = None,
    source_code: str | None = None,
) -> dict[str, Any]:
    """Tekil bir makbuz kaydini RFC 8785 JCS ve tek-yaprakli RFC 6962 agaci ile muhurler."""
    _reject_forbidden_text(is_id, "is_id")
    if metadata is not None:
        if not isinstance(metadata, dict):
            raise MuhurValidationError("metadata sozluk tipinde olmalidir.")
        canonical_jcs_bytes(metadata)

    jcs_bytes = canonical_jcs_bytes(record)
    jcs_sha = hashlib.sha256(jcs_bytes).hexdigest()
    l_hash = leaf_digest(jcs_bytes)
    code_fingerprint = (
        ast_structural_sha256(source_code)
        if source_code is not None
        else _default_module_ast_sha256()
    )

    envelope_body: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "bundle_type": "single",
        "is_id": is_id,
        "tree_size": 1,
        "merkle_root": l_hash,
        "ast_structural_sha256": code_fingerprint,
        "entry": {
            "leaf_index": 0,
            "record": record,
            "canonical_jcs_sha256": jcs_sha,
            "leaf_hash": l_hash,
            "inclusion_proof": [],
        },
    }
    if metadata is not None:
        envelope_body["metadata"] = metadata

    bundle_digest = canonical_jcs_sha256(envelope_body)
    return {**envelope_body, "bundle_sha256": bundle_digest}


def _validate_entry_schema(entry: Any, expected_index: int) -> None:
    if not isinstance(entry, dict):
        raise MuhurSchemaError(f"Girdi #{expected_index} sozluk olmalidir.")
    required = {"leaf_index", "record", "canonical_jcs_sha256", "leaf_hash", "inclusion_proof"}
    missing = required - set(entry.keys())
    if missing:
        raise MuhurSchemaError(f"Girdi #{expected_index} eksik alanlar iceriyor: {sorted(missing)}")
    leaf_index = entry["leaf_index"]
    if not isinstance(leaf_index, int) or isinstance(leaf_index, bool) or leaf_index != expected_index:
        raise MuhurSchemaError(f"Gecersiz leaf_index: beklenen {expected_index}.")
    _validate_hex64(entry["canonical_jcs_sha256"], "canonical_jcs_sha256")
    _validate_hex64(entry["leaf_hash"], "leaf_hash")
    proof = entry["inclusion_proof"]
    if not isinstance(proof, list):
        raise MuhurSchemaError("inclusion_proof bir liste olmalidir.")
    for step in proof:
        if not isinstance(step, dict) or set(step.keys()) != {"position", "hash"}:
            raise MuhurSchemaError("Gecersiz inclusion_proof adim semasi.")
        if step["position"] not in ("left", "right"):
            raise MuhurSchemaError("inclusion_proof.position yalnizca left veya right olabilir.")
        _validate_hex64(step["hash"], "inclusion_proof.hash")


def verify_bundle(bundle: Any) -> dict[str, Any]:
    """Muhurlenmis tekil veya toplu makbuz zarfini dogrular.

    Bozuk sema veya yasakli veri durumunda MuhurSchemaError / MuhurValidationError firlatir.
    Kriptografik tahrifat durumunda {'valid': False, 'errors': [...]} dondurur.
    """
    if not isinstance(bundle, dict):
        raise MuhurSchemaError("Makbuz zarfi JSON nesnesi olmalidir.")

    canonical_jcs_bytes(bundle)

    base_required = {
        "schema_version",
        "bundle_type",
        "is_id",
        "tree_size",
        "merkle_root",
        "ast_structural_sha256",
        "bundle_sha256",
    }
    missing = base_required - set(bundle.keys())
    if missing:
        raise MuhurSchemaError(f"Zarf zorunlu alanlari eksik: {sorted(missing)}")

    if bundle["schema_version"] != SCHEMA_VERSION:
        raise MuhurSchemaError(f"Desteklenmeyen schema_version: {bundle['schema_version']}")

    bundle_type = bundle["bundle_type"]
    if bundle_type not in ("single", "batch"):
        raise MuhurSchemaError(f"Gecersiz bundle_type: {bundle_type}")

    if not isinstance(bundle["is_id"], str) or not bundle["is_id"].strip():
        raise MuhurSchemaError("is_id bos olmayan bir dize olmalidir.")

    tree_size = bundle["tree_size"]
    if not isinstance(tree_size, int) or isinstance(tree_size, bool) or tree_size < 1:
        raise MuhurSchemaError("tree_size pozitif tamsayi olmalidir.")

    merkle_root = _validate_hex64(bundle["merkle_root"], "merkle_root")
    _validate_hex64(bundle["ast_structural_sha256"], "ast_structural_sha256")
    claimed_bundle_sha = _validate_hex64(bundle["bundle_sha256"], "bundle_sha256")

    if bundle_type == "single":
        if tree_size != 1 or "entry" not in bundle or "entries" in bundle:
            raise MuhurSchemaError("Tekil zarf tree_size=1 ve 'entry' alani icermelidir.")
        entries = [bundle["entry"]]
        allowed_keys = base_required | {"entry", "metadata"}
    else:
        if "entries" not in bundle or "entry" in bundle or not isinstance(bundle["entries"], list):
            raise MuhurSchemaError("Toplu zarf 'entries' listesi icermelidir.")
        entries = bundle["entries"]
        if len(entries) != tree_size:
            raise MuhurSchemaError("tree_size ile entries uzunlugu uyusmuyor.")
        allowed_keys = base_required | {"entries", "metadata"}

    extra_keys = set(bundle.keys()) - allowed_keys
    if extra_keys:
        raise MuhurSchemaError(f"Tanimlanmayan zarf alanlari: {sorted(extra_keys)}")

    if "metadata" in bundle and not isinstance(bundle["metadata"], dict):
        raise MuhurSchemaError("metadata bir JSON nesnesi olmalidir.")

    for idx, entry in enumerate(entries):
        _validate_entry_schema(entry, idx)

    errors: list[str] = []
    recomputed_leaf_hashes: list[str] = []

    for idx, entry in enumerate(entries):
        rec_bytes = canonical_jcs_bytes(entry["record"])
        actual_jcs_sha = hashlib.sha256(rec_bytes).hexdigest()
        actual_leaf_hash = leaf_digest(rec_bytes)
        recomputed_leaf_hashes.append(actual_leaf_hash)

        if not hmac.compare_digest(actual_jcs_sha, entry["canonical_jcs_sha256"]):
            errors.append(f"entry[{idx}]: canonical_jcs_sha256 uyusmazligi.")
        if not hmac.compare_digest(actual_leaf_hash, entry["leaf_hash"]):
            errors.append(f"entry[{idx}]: leaf_hash uyusmazligi.")
        if not verify_inclusion_proof(
            rec_bytes,
            entry["inclusion_proof"],
            merkle_root,
            leaf_index=idx,
            tree_size=tree_size,
        ):
            errors.append(f"entry[{idx}]: Merkle inclusion_proof dogrulamasi basarisiz.")

    actual_root = _mth_from_leaf_hashes(recomputed_leaf_hashes)
    if not hmac.compare_digest(actual_root, merkle_root):
        errors.append("merkle_root yeniden hesaplanan agac koku ile uyusmuyor.")

    envelope_body = {k: v for k, v in bundle.items() if k != "bundle_sha256"}
    actual_bundle_sha = canonical_jcs_sha256(envelope_body)
    if not hmac.compare_digest(actual_bundle_sha, claimed_bundle_sha):
        errors.append("bundle_sha256 zarf butunluk ozeti uyusmuyor.")

    return {
        "valid": len(errors) == 0,
        "is_id": bundle["is_id"],
        "bundle_type": bundle_type,
        "tree_size": tree_size,
        "merkle_root": merkle_root,
        "errors": errors,
    }
