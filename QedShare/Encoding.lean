import QedShare.Encoding.Crc32
import QedShare.Encoding.Hex
import QedShare.Encoding.Tag
import QedShare.Encoding.Format
import QedShare.Encoding.Wordlist
import QedShare.Encoding.Bits
import QedShare.Encoding.Mnemonic
import QedShare.Encoding.Amd

/-!
# Encoding layer

CRC-32, hex, the secret integrity tags (CRC-32 for `qs1`, the AMD tag over GF(2¹²⁸) for `qs2`), the `qs1` share text format
([README: Share format](https://github.com/KhaledSaeed18/qedshare#share-format)), and the word form of shares (BIP-39 English words).
-/
