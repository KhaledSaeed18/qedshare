/-!
# CRC-32

The standard CRC-32 (IEEE 802.3, reflected polynomial `0xEDB88320`), as used by zip and PNG.

It is used only to **detect accidents** (typos, truncation, mixing up shares), never as a
security check: anyone can recompute it (see [README: Threat model](https://github.com/KhaledSaeed18/qedshare#threat-model)).

The implementation is bitwise and branch-free (the conditional XOR uses a mask). That matters
because the secret's integrity tag is a CRC of secret data. A lookup table indexed by secret bytes
could leak them through cache timing.
-/

namespace QedShare
namespace Crc32

/-- The reflected CRC-32 polynomial. -/
def poly : UInt32 := 0xEDB88320

/-- One bit step: shift right, and XOR in the polynomial if the bit shifted out was 1.
Branch-free: `0 - (crc &&& 1)` is all ones or all zeros. -/
@[inline] def step (crc : UInt32) : UInt32 :=
  (crc >>> 1) ^^^ (poly &&& (0 - (crc &&& 1)))

/-- Feed one byte into the running CRC state (8 bit steps). -/
def updateByte (crc : UInt32) (b : UInt8) : UInt32 :=
  let c := crc ^^^ b.toUInt32
  step (step (step (step (step (step (step (step c)))))))

/-- CRC-32 of a list of bytes. -/
def crc32 (bytes : List UInt8) : UInt32 :=
  (bytes.foldl updateByte 0xFFFFFFFF) ^^^ 0xFFFFFFFF

/-- The four bytes of a `UInt32`, most significant first. -/
def toBytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

end Crc32
end QedShare
