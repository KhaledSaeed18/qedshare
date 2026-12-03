import QedShare.Encoding.Crc32

/-!
# Secret integrity tag

Before splitting, the CLI appends `CRC-32(secret)` (4 bytes) to the secret and splits
`secret ‖ tag` as a whole. After combining, it checks the tag. This catches a wrong set of shares
that got past the per-share checks (`combine` alone cannot tell: any set of points interpolates
to *some* value).

The tag is split together with the secret, so no individual share reveals anything about it.
It detects accidents only, not deliberate forgery ([README: Threat model](https://github.com/KhaledSaeed18/qedshare#threat-model)).
-/

namespace QedShare
namespace Encoding

/-- Append the 4-byte CRC-32 tag of `secret`. -/
def withTag (secret : List UInt8) : List UInt8 :=
  secret ++ Crc32.toBytes (Crc32.crc32 secret)

/-- Remove and check the tag: `some secret` if the last 4 bytes are the CRC-32 of the rest,
`none` otherwise. -/
def stripTag (bytes : List UInt8) : Option (List UInt8) :=
  if bytes.length < 4 then none
  else
    let secret := bytes.take (bytes.length - 4)
    if bytes.drop (bytes.length - 4) = Crc32.toBytes (Crc32.crc32 secret) then some secret
    else none

/-- Checking the tag of a tagged secret succeeds and returns the secret. -/
theorem stripTag_withTag (secret : List UInt8) : stripTag (withTag secret) = some secret := by
  have h4 : (Crc32.toBytes (Crc32.crc32 secret)).length = 4 := rfl
  simp [stripTag, withTag, h4]

end Encoding
end QedShare
