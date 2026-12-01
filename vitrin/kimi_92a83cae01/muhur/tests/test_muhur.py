"""Muhur (IS-KONU4-MUHUR-MERKLE-JCS-20261201) kapsamli birim ve entegrasyon testleri."""

from __future__ import annotations

import copy
import hashlib
import json
import subprocess
import sys
from pathlib import Path

import pytest

from muhur import (
    IS_ID,
    MuhurSchemaError,
    MuhurValidationError,
    ast_structural_sha256,
    build_inclusion_proof,
    canonical_jcs_bytes,
    compute_merkle_root,
    leaf_digest,
    node_digest,
    seal_batch,
    seal_receipt,
    verify_bundle,
    verify_inclusion_proof,
)
from muhur.cli import main as cli_main

PROJECT_ROOT = Path(__file__).resolve().parent.parent


def test_01_jcs_key_order_and_utf16_invariance() -> None:
    obj_a = {
        "z_key": 10,
        "a_key": {"nested_2": True, "nested_1": None, "items": [3, 2, 1]},
        "m_key": "USD 250",
    }
    obj_b = {
        "m_key": "USD 250",
        "a_key": {"items": [3, 2, 1], "nested_1": None, "nested_2": True},
        "z_key": 10,
    }
    bytes_a = canonical_jcs_bytes(obj_a)
    bytes_b = canonical_jcs_bytes(obj_b)
    assert bytes_a == bytes_b
    assert bytes_a == (
        b'{"a_key":{"items":[3,2,1],"nested_1":null,"nested_2":true},'
        b'"m_key":"USD 250","z_key":10}'
    )

    # RFC 8785 Bolum 3.2.3 UTF-16 kod birimi siralamasi kontrolu:
    # U+E000 (UTF-16: 0xE000) vs U+10000 (UTF-16: 0xD800 0xDC00) -> U+10000 once gelmelidir!
    astral_obj = {"": 1, "𐀀": 2}
    rendered = canonical_jcs_bytes(astral_obj).decode("utf-8")
    assert rendered.index("𐀀") < rendered.index("")


def test_02_jcs_negative_zero_and_integer_float_normalization() -> None:
    payload = {
        "neg_zero": -0.0,
        "pos_zero": 0.0,
        "whole_float": 42.0,
        "large_whole": 1e20,
        "sci_high": 1e21,
        "fixed_low": 1e-6,
        "sci_low": 1e-7,
        "fraction": 12.50,
    }
    jcs = canonical_jcs_bytes(payload).decode("utf-8")
    assert '"neg_zero":0' in jcs
    assert '"pos_zero":0' in jcs
    assert '"whole_float":42' in jcs
    assert '"large_whole":100000000000000000000' in jcs
    assert '"sci_high":1e+21' in jcs
    assert '"fixed_low":0.000001' in jcs
    assert '"sci_low":1e-7' in jcs
    assert '"fraction":12.5' in jcs


def test_03_jcs_rejects_nan_infinity_and_chr36_fail_closed() -> None:
    forbidden = chr(36)
    with pytest.raises(MuhurValidationError):
        canonical_jcs_bytes({"bad_nan": float("nan")})
    with pytest.raises(MuhurValidationError):
        canonical_jcs_bytes({"bad_inf": float("inf")})
    with pytest.raises(MuhurValidationError):
        canonical_jcs_bytes({"bad_ninf": float("-inf")})
    with pytest.raises(MuhurValidationError):
        canonical_jcs_bytes({"price": f"{forbidden}100"})
    with pytest.raises(MuhurValidationError):
        canonical_jcs_bytes({f"key_{forbidden}": "USD 100"})


def test_04_rfc6962_single_leaf_merkle_and_receipt() -> None:
    record = {"invoice_id": "INV-001", "amount": 500, "currency": "USD"}
    jcs_raw = canonical_jcs_bytes(record)
    expected_leaf = hashlib.sha256(b"\x00" + jcs_raw).hexdigest()

    assert leaf_digest(jcs_raw) == expected_leaf
    assert compute_merkle_root([record]) == expected_leaf

    proof = build_inclusion_proof([record], 0)
    assert proof == []
    assert verify_inclusion_proof(record, proof, expected_leaf, leaf_index=0, tree_size=1)

    receipt = seal_receipt(record)
    assert receipt["is_id"] == IS_ID
    assert receipt["merkle_root"] == expected_leaf
    verification = verify_bundle(receipt)
    assert verification["valid"] is True
    assert verification["errors"] == []


def test_05_rfc6962_even_and_odd_multi_leaf_inclusion_proofs() -> None:
    # 2 yaprakli (cift) agac dogrulamasi ve manuel RFC 6962 0x00/0x01 kontrolu
    pair = [{"id": 1, "currency": "USD"}, {"id": 2, "currency": "USD"}]
    h0 = hashlib.sha256(b"\x00" + canonical_jcs_bytes(pair[0])).hexdigest()
    h1 = hashlib.sha256(b"\x00" + canonical_jcs_bytes(pair[1])).hexdigest()
    expected_pair_root = hashlib.sha256(
        b"\x01" + bytes.fromhex(h0) + bytes.fromhex(h1)
    ).hexdigest()
    assert node_digest(h0, h1) == expected_pair_root
    assert compute_merkle_root(pair) == expected_pair_root

    for idx in range(2):
        proof = build_inclusion_proof(pair, idx)
        assert len(proof) == 1
        assert verify_inclusion_proof(
            pair[idx], proof, expected_pair_root, leaf_index=idx, tree_size=2
        )

    # 5 yaprakli (dengesiz RFC 6962 k=4 ayrimi) agac dogrulamasi
    five_records = [{"seq": i, "amount": i * 100, "currency": "USD"} for i in range(5)]
    root5 = compute_merkle_root(five_records)
    for idx, rec in enumerate(five_records):
        proof = build_inclusion_proof(five_records, idx)
        assert verify_inclusion_proof(rec, proof, root5, leaf_index=idx, tree_size=5)
        # Yanlis indeks ile topoloji kontrolu reddetmelidir
        wrong_idx = (idx + 1) % 5
        assert not verify_inclusion_proof(rec, proof, root5, leaf_index=wrong_idx, tree_size=5)


def test_06_tamper_detection_on_record_proof_and_envelope() -> None:
    records = [
        {"tx": "TX-1", "amount": 1000, "currency": "USD"},
        {"tx": "TX-2", "amount": 2000, "currency": "USD"},
        {"tx": "TX-3", "amount": 3000, "currency": "USD"},
    ]
    bundle = seal_batch(records)
    assert verify_bundle(bundle)["valid"] is True

    # 1) Kayit tutari tahrifati
    tampered_amount = copy.deepcopy(bundle)
    tampered_amount["entries"][1]["record"]["amount"] = 999999
    res_amount = verify_bundle(tampered_amount)
    assert res_amount["valid"] is False
    assert any("entry[1]" in err for err in res_amount["errors"])

    # 2) Merkle kanit kardes ozeti tahrifati
    tampered_proof = copy.deepcopy(bundle)
    orig_hash = tampered_proof["entries"][0]["inclusion_proof"][0]["hash"]
    flipped = ("0" if orig_hash[0] != "0" else "1") + orig_hash[1:]
    tampered_proof["entries"][0]["inclusion_proof"][0]["hash"] = flipped
    res_proof = verify_bundle(tampered_proof)
    assert res_proof["valid"] is False
    assert any("inclusion_proof" in err for err in res_proof["errors"])

    # 3) Zarf ust verisi (is_id) tahrifati -> bundle_sha256 yakalar
    tampered_meta = copy.deepcopy(bundle)
    tampered_meta["is_id"] = "IS-SAHTE-KIMLIK"
    res_meta = verify_bundle(tampered_meta)
    assert res_meta["valid"] is False
    assert any("bundle_sha256" in err for err in res_meta["errors"])


def test_07_ast_structural_sha256_invariance_and_sensitivity() -> None:
    src_v1 = (
        "# Ust yorum satiri\n"
        "def compute_fee(amount: int) -> int:\n"
        "    # Ic aciklama\n"
        "    rate = 5\n"
        "    return amount * rate + 10\n"
    )
    src_v2 = (
        "def compute_fee(amount:int)->int:\n\n"
        "    rate=5\n"
        "    return (amount * rate) + 10   # farkli bosluk ve parantez\n"
    )
    src_changed = (
        "def compute_fee(amount: int) -> int:\n"
        "    rate = 5\n"
        "    return amount * rate - 10\n"
    )

    fp_v1 = ast_structural_sha256(src_v1)
    fp_v2 = ast_structural_sha256(src_v2)
    fp_changed = ast_structural_sha256(src_changed)

    assert fp_v1 == fp_v2
    assert fp_v1 != fp_changed

    with pytest.raises(MuhurValidationError):
        ast_structural_sha256(f"x = '{chr(36)}'")


def test_08_cli_seal_and_verify_exit_codes(tmp_path: Path) -> None:
    in_file = tmp_path / "input.json"
    out_file = tmp_path / "sealed.json"
    in_file.write_text(
        json.dumps(
            {
                "is_id": IS_ID,
                "records": [
                    {"item": "Sensor-A", "price": 120.0, "currency": "USD"},
                    {"item": "Sensor-B", "price": 240.5, "currency": "USD"},
                ],
            }
        ),
        encoding="utf-8",
    )

    assert cli_main(["seal", "--input", str(in_file), "--output", str(out_file)]) == 0
    assert out_file.is_file()
    assert cli_main(["verify", "--receipt", str(out_file)]) == 0

    # Tahrif edilmis makbuz -> exit_code == 2
    tampered_path = tmp_path / "tampered.json"
    data = json.loads(out_file.read_text(encoding="utf-8"))
    data["entries"][0]["record"]["price"] = 9999.0
    tampered_path.write_text(json.dumps(data), encoding="utf-8")
    assert cli_main(["verify", "--receipt", str(tampered_path)]) == 2

    # Bozuk JSON / eksik sema -> exit_code == 3
    corrupt_path = tmp_path / "corrupt.json"
    corrupt_path.write_text('{"schema_version": "muhur.v1"}', encoding="utf-8")
    assert cli_main(["verify", "--receipt", str(corrupt_path)]) == 3


def test_09_standalone_cli_entrypoint_and_sample_artifacts() -> None:
    cli_script = PROJECT_ROOT / "src" / "muhur_cli.py"
    sample_output = PROJECT_ROOT / "examples" / "sample_output.json"
    proc = subprocess.run(
        [sys.executable, str(cli_script), "verify", "--receipt", str(sample_output)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0
    payload = json.loads(proc.stdout)
    assert payload["status"] == "verified"
    assert payload["is_id"] == IS_ID


def test_10_repository_zero_chr36_invariant() -> None:
    forbidden = chr(36)
    checked = 0
    for path in sorted(PROJECT_ROOT.rglob("*")):
        if not path.is_file():
            continue
        if "__pycache__" in path.parts or ".pytest_cache" in path.parts:
            continue
        content = path.read_text(encoding="utf-8")
        assert forbidden not in content, f"Yasakli chr(36) bulundu: {path}"
        checked += 1
    assert checked >= 8
