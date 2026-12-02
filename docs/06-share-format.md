# Share format (draft)

Status: **draft** — finalize in Phase 3.

## Requirements

- Copy-pasteable text, safe in email/notes, case-insensitive if possible.
- Self-describing: version, threshold, index.
- Detect typos/corruption before combining.
- Detect shares from different splits.

## Draft layout

```
lsh1-<setid>-<k>-<x>-<payload>-<checksum>
```

| Field | Size | Meaning |
|-------|------|---------|
| `lsh1` | — | Format tag + version |
| `setid` | 4 random bytes, hex | Same for all shares of one split |
| `k` | 1 byte | Threshold |
| `x` | 1 byte | Share index, `1…255`, never `0` |
| `payload` | `len(secret)` bytes, base32 | `f(x)` per secret byte |
| `checksum` | 4 bytes | Detects corruption of this share (not authenticity) |

## Secret integrity

Before splitting, append a short hash tag of the secret (e.g. first 4 bytes of SHA-256).
After combining, recompute and compare → detects a wrong share set that slipped past checks.
Decide: implement SHA-256 ourselves vs depend on an existing Lean package (e.g. on Reservoir).

## Open questions

- Base32 vs hex vs mnemonic words.
- Is the checksum CRC32 or truncated SHA-256?
- Should `n` also be encoded?
