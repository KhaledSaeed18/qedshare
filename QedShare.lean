import QedShare.Version
import QedShare.Field
import QedShare.Poly
import QedShare.Shamir
import QedShare.Encoding

/-!
# QedShare

Library root of `qedshare`, a formally verified Shamir's Secret Sharing tool over GF(2⁸).

The library is a pure core (no `IO`), layered `Field → Poly → Shamir → Encoding`.
See [README: Design](https://github.com/KhaledSaeed18/qedshare#design).
-/
