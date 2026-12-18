"""Deterministic Zero-Run-Compressed Hex (`ZHex`) Codec & Malformed-Input Verifier.

Matches `Lean6KernelSlicer/ZHex.lean` and `Erdos76/ZHex.lean` byte-for-byte:
- `'0'..'9'`, `'a'..'f'`: literal 4-bit hex nibble (`0..15`)
- `'G'..'V'`: base-16 digit (`0..15`) of a consecutive `'0'`-nibble run length `z >= 2`
- `','`: element separator inside `List Nat`
- `';'`: block separator inside `List (List Nat)`
- `'!'`: empty inner block `([] : List Nat)` inside `zhex_blocks`
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Dict, List, Sequence


class ZHexDecodeError(ValueError):
    """Raised when a ZHex string violates alphabet or canonical zero-run invariants."""


_HEX_CHARS = set("0123456789abcdef")
_ZRUN_CHARS = {chr(71 + d): d for d in range(16)}  # 'G' (0) .. 'V' (15)


def _encode_zero_run(z: int) -> str:
    if z <= 0:
        return ""
    if z == 1:
        return "0"
    digits: List[str] = []
    cur = z
    while cur > 0:
        digits.append(chr(71 + (cur & 0xF)))
        cur >>= 4
    digits.reverse()
    return "".join(digits)


def encode_zhex_nat(n: int) -> str:
    """Encode a non-negative integer `n` into canonical `ZHex` ASCII."""
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError(f"encode_zhex_nat expects non-negative int, got {n!r}")
    if n == 0:
        return "0"
    raw_hex = format(n, "x")
    out: List[str] = []
    zrun = 0
    for ch in raw_hex:
        if ch == "0":
            zrun += 1
        else:
            if zrun:
                out.append(_encode_zero_run(zrun))
                zrun = 0
            out.append(ch)
    if zrun:
        out.append(_encode_zero_run(zrun))
    return "".join(out)


def decode_zhex_nat(token: str) -> int:
    """Decode a canonical `ZHex` token into a non-negative `int`, rejecting malformed inputs."""
    if not isinstance(token, str) or len(token) == 0:
        raise ZHexDecodeError("empty ZHex token")
    acc = 0
    zrun = 0
    in_run = False
    for ch in token:
        if ch in _ZRUN_CHARS:
            d = _ZRUN_CHARS[ch]
            if not in_run and d == 0:
                raise ZHexDecodeError(f"non-canonical leading 'G' in ZHex zero-run: {token!r}")
            in_run = True
            zrun = (zrun << 4) + d
        elif ch in _HEX_CHARS:
            if in_run:
                if zrun < 2:
                    raise ZHexDecodeError(f"non-canonical ZHex zero-run < 2 in {token!r}")
                acc <<= zrun * 4
                zrun = 0
                in_run = False
            nib = ord(ch) - 48 if ch <= "9" else ord(ch) - 87
            acc = (acc << 4) | nib
        else:
            raise ZHexDecodeError(f"invalid ZHex character {ch!r} in {token!r}")
    if in_run:
        if zrun < 2:
            raise ZHexDecodeError(f"non-canonical trailing ZHex zero-run < 2 in {token!r}")
        acc <<= zrun * 4
    return acc


def encode_zhex_list(values: Sequence[int]) -> str:
    """Encode a `Sequence[int]` into `zhex_list` format (`'!'` when empty)."""
    if len(values) == 0:
        return "!"
    return ",".join(encode_zhex_nat(v) for v in values)


def decode_zhex_list(payload: str) -> List[int]:
    """Decode a `zhex_list` string into `List[int]`."""
    if not isinstance(payload, str) or len(payload) == 0:
        raise ZHexDecodeError("empty ZHex list string (use '!' for empty block)")
    if payload == "!":
        return []
    parts = payload.split(",")
    return [decode_zhex_nat(p) for p in parts]


def encode_zhex_blocks(blocks: Sequence[Sequence[int]]) -> str:
    """Encode a `Sequence[Sequence[int]]` into `zhex_blocks` format."""
    if len(blocks) == 0:
        return ""
    return ";".join(encode_zhex_list(blk) for blk in blocks)


def decode_zhex_blocks(payload: str) -> List[List[int]]:
    """Decode a `zhex_blocks` string into `List[List[int]]`."""
    if not isinstance(payload, str):
        raise ZHexDecodeError("payload must be str")
    if payload == "":
        return []
    return [decode_zhex_list(part) for part in payload.split(";")]


def raw_hex_blocks_byte_length(blocks: Sequence[Sequence[int]]) -> int:
    """Compute uncompressed ASCII hex `List (List Nat)` byte length for compression-ratio comparison."""
    if not blocks:
        return 0
    row_strs: List[str] = []
    for row in blocks:
        if not row:
            row_strs.append("!")
        else:
            row_strs.append(",".join(format(v, "x") for v in row))
    return len(";".join(row_strs))


_ZRN_RE = re.compile(r'zrn\s+"([^"]*)"')
_ZBLOCKS_RE = re.compile(r'zhex_blocks\s+"([^"]*)"')


def audit_erdos76_zhex_shards(paths: Sequence[Path]) -> Dict[str, object]:
    """Verify lossless round-trip decoding & compression ratio on real `Erdos76` ZHex shard files."""
    zrn_count = 0
    zblocks_count = 0
    total_zhex_bytes = 0
    total_raw_hex_bytes = 0
    total_decoded_nats = 0

    for p in paths:
        text = p.read_text(encoding="utf-8")
        for m in _ZRN_RE.finditer(text):
            tok = m.group(1)
            val = decode_zhex_nat(tok)
            reencoded = encode_zhex_nat(val)
            if decode_zhex_nat(reencoded) != val:
                raise ZHexDecodeError(f"round-trip value mismatch in {p.name}")
            zrn_count += 1
            total_decoded_nats += 1
            total_zhex_bytes += len(tok)
            total_raw_hex_bytes += len(format(val, "x"))
        for m in _ZBLOCKS_RE.finditer(text):
            tok = m.group(1)
            blks = decode_zhex_blocks(tok)
            reencoded = encode_zhex_blocks(blks)
            if decode_zhex_blocks(reencoded) != blks:
                raise ZHexDecodeError(f"blocks round-trip value mismatch in {p.name}")
            zblocks_count += 1
            total_decoded_nats += sum(len(r) for r in blks)
            total_zhex_bytes += len(tok)
            total_raw_hex_bytes += raw_hex_blocks_byte_length(blks)

    ratio = (total_zhex_bytes / total_raw_hex_bytes) if total_raw_hex_bytes else 1.0
    return {
        "files_audited": len(paths),
        "zrn_literals_verified": zrn_count,
        "zhex_blocks_verified": zblocks_count,
        "total_decoded_nats": total_decoded_nats,
        "total_raw_hex_bytes": total_raw_hex_bytes,
        "total_zhex_bytes": total_zhex_bytes,
        "byte_savings_pct": round((1.0 - ratio) * 100.0, 2),
        "compression_ratio_zhex_over_raw": round(ratio, 4),
    }
