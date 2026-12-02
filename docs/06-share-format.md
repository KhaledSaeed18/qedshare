# Share format `qs1`

Status: **v1, implemented** in `QedShare/Encoding/Format.lean`, with `decode_encode` proven.

## Requirements

- Copy-pasteable text, safe in email/notes, case-insensitive if possible.
- Self-describing: version, threshold, index.
- Detect typos/corruption before combining.
- Detect shares from different splits.
- No hash functions or other cryptographic primitives implemented here (out of scope, see
  `CLAUDE.md`), and no extra dependency in the trusted base just for checksums.

## Layout

```
qs1-<setid>-<k>-<x>-<payload>-<checksum>
```

| Field | Size | Meaning |
|-------|------|---------|
| `qs1` | — | Format tag (`qedshare`) + version |
| `setid` | 4 random bytes, hex | Same for all shares of one split |
| `k` | 1 byte, hex | Threshold |
| `x` | 1 byte, hex | Share index, `1…255`, never `0` |
| `payload` | `len(secret) + 4` bytes, hex | `f(x)` for each byte of `secret ‖ tag` |
| `checksum` | 4 bytes, hex, CRC-32 | Over the bytes of `setid ‖ k ‖ x ‖ payload`. Detects corruption of this share (not authenticity) |

## Secret integrity tag

Before splitting, append `tag = CRC-32(secret)` (4 bytes) to the secret, and split `secret ‖ tag`
as one byte string. After combining, recompute the tag and compare. This catches a wrong share set
that got past the per-share checks.

The tag is split along with the secret, so it is as hidden as the secret is: no individual share
reveals anything about it. CRC-32 is used for **accident detection only**. It gives no protection
against deliberate forgery, which is out of scope until v2 (Feldman VSS).

## Decisions (Phase 3)

- **Hex, lowercase**, for every field. Decoding also accepts uppercase. Hex is simple, case-insensitive
  and easy to prove round-trips for. Shares are twice the secret size; that's acceptable for keys
  and passwords. Base32 would save ~20%; mnemonic words are a v2 idea.
- `n` is **not** encoded: it is not needed to combine.

Example (3-of-n, share 7, payload `00 41 ff`):

```
qs1-deadbeef-03-07-0041ff-<crc32>
```
