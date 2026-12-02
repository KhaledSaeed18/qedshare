# Share format (draft)

Status: **draft**, to be finalized in Phase 3.

## Requirements

- Copy-pasteable text, safe in email/notes, case-insensitive if possible.
- Self-describing: version, threshold, index.
- Detect typos/corruption before combining.
- Detect shares from different splits.
- No hash functions or other cryptographic primitives implemented here (out of scope, see
  `CLAUDE.md`), and no extra dependency in the trusted base just for checksums.

## Draft layout

```
qs1-<setid>-<k>-<x>-<payload>-<checksum>
```

| Field | Size | Meaning |
|-------|------|---------|
| `qs1` | — | Format tag (`qedshare`) + version |
| `setid` | 4 random bytes | Same for all shares of one split |
| `k` | 1 byte | Threshold |
| `x` | 1 byte | Share index, `1…255`, never `0` |
| `payload` | `len(secret) + 4` bytes | `f(x)` for each byte of `secret ‖ tag` |
| `checksum` | 4 bytes, CRC-32 | Over all previous fields. Detects corruption of this share (not authenticity) |

## Secret integrity tag

Before splitting, append `tag = CRC-32(secret)` (4 bytes) to the secret, and split `secret ‖ tag`
as one byte string. After combining, recompute the tag and compare. This catches a wrong share set
that got past the per-share checks.

The tag is split along with the secret, so it is as hidden as the secret is: no individual share
reveals anything about it. CRC-32 is used for **accident detection only**. It gives no protection
against deliberate forgery, which is out of scope until v2 (Feldman VSS).

## Open questions

- Base32 (lowercase, case-insensitive) vs hex for `setid`/`payload`. Mnemonic words are a v2 idea.
- Should `n` also be encoded? (It is not needed to combine, but it helps the user.)
