#!/usr/bin/env python3
"""Forge a qedshare hex share: the attacks from the README's threat model, used by CI.

Mode 1, change the secret:  forge-share.py OTHER_X OFFSET XOR_HEX < share.txt > forged.txt
  The holder of one share changes it so that, combined with the share at index OTHER_X (exactly
  k = 2 shares), the rebuilt secret has byte OFFSET XOR-ed with XOR_HEX. The forger never sees
  the secret: Shamir reconstruction is linear, so the change can be computed blind.
  * qs1 shares: CRC-32 is affine, so the forger also fixes the secret tag, and with exactly k
    shares `qedshare combine` returns the chosen secret (the documented limit of qs1).
  * qs2 shares: the AMD tag depends on a random key the forger does not know, so the tag cannot
    be fixed; `combine` refuses, except with probability at most (D + 2) / 2^128
    (theorem `amd_detect`). With one honest share this holds for every forgery; for the gap
    with two or more honest shares, see cancel-attack.py.

Mode 2, change the index:   forge-share.py --relabel NEW_X < share.txt > forged.txt
  The share keeps its payload but claims index NEW_X. With exactly k shares this turns the
  rebuilt bytes E into a*E + b with a != 1. qs2 refuses this too.

In both modes the per-share CRC-32 is recomputed, so the forged share passes the typo check.
With k + 1 or more shares, every forgery is refused in both formats (`combine_detects_forgery`).
"""
import sys
import zlib


def gmul(a, b):
    """Multiply in GF(2^8) with the AES polynomial 0x11B."""
    r = 0
    for _ in range(8):
        if b & 1:
            r ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return r


def ginv(a):
    return next(b for b in range(1, 256) if gmul(a, b) == 1)


def checksum(tag, sid, k, x, payload):
    """The per-share CRC-32: over setid || k || x || payload, with a version byte 2 for qs2."""
    prefix = b'\x02' if tag == 'qs2' else b''
    return '%08x' % zlib.crc32(prefix + bytes.fromhex(sid) + bytes([k, x]) + payload)


def main():
    tag, sid, kk, xx, payload_hex, _ = sys.stdin.readline().strip().split('-')
    if tag not in ('qs1', 'qs2'):
        sys.exit('not a qs1/qs2 hex share')
    k, x = int(kk, 16), int(xx, 16)
    payload = bytes.fromhex(payload_hex)
    if sys.argv[1] == '--relabel':
        new_x = int(sys.argv[2])
        print('-'.join([tag, sid, kk, '%02x' % new_x, payload.hex(),
                        checksum(tag, sid, k, new_x, payload)]))
        return
    other_x, offset, xor = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3], 16)
    tag_len = 4 if tag == 'qs1' else 32          # the payload is secret || tag
    length = len(payload) - tag_len
    ds = bytearray(length)
    ds[offset] = xor
    if tag == 'qs1':
        dt = (zlib.crc32(bytes(ds)) ^ zlib.crc32(bytes(length))).to_bytes(4, 'big')
    else:
        dt = bytes(32)                           # the AMD tag cannot be fixed up blind
    delta = bytes(ds) + dt
    lam = gmul(other_x, ginv(x ^ other_x))       # Lagrange coefficient of x at 0
    w = ginv(lam)
    forged = bytes(p ^ gmul(d, w) for p, d in zip(payload, delta))
    print('-'.join([tag, sid, kk, xx, forged.hex(), checksum(tag, sid, k, x, forged)]))


if __name__ == '__main__':
    main()
