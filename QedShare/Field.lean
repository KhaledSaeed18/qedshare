import QedShare.Field.GF256
import QedShare.Field.Mul
import QedShare.Field.Laws
import QedShare.Field.Inv
import QedShare.Field.Tower

/-!
# Field layer

GF(2⁸) with the AES polynomial `0x11B`: elements, constant-time multiplication proven equal to
the textbook definition, field laws, and the inverse. On top of it, GF(2¹²⁸) as a tower of quadratic extensions
(`Tower`), used by the AMD tag.
-/
