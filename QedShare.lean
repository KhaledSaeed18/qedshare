import QedShare.Version
import QedShare.Field

/-!
# QedShare

Library root of `qedshare`, a formally verified Shamir's Secret Sharing tool over GF(2⁸).

The library is a pure core (no `IO`), layered `Field → Poly → Shamir → Encoding`.
See `docs/02-architecture.md`.
-/
