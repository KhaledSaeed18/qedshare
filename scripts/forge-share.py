#!/usr/bin/env python3
"""Forge a qedshare hex share: the attack from the README's threat model, used by CI.

The holder of one share changes it so that, combined with the share at index OTHER_X (exactly
k = 2 shares), `qedshare combine` returns the secret with byte OFFSET XOR-ed with XOR_HEX, and
every CRC-32 check still passes. The forger never sees the secret: Shamir reconstruction is linear
and CRC-32 is affine, so the change and its matching tag change can be computed blind.

qedshare refuses this forgery as soon as k + 1 or more shares are combined
(theorem `combine_detects_forgery`). With exactly k shares it cannot be detected.

Usage: forge-share.py OTHER_X OFFSET XOR_HEX < share.txt > forged.txt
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


def main():
    other_x, offset, xor = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3], 16)
    tag, sid, kk, xx, payload_hex, _ = sys.stdin.readline().strip().split('-')
    x = int(xx, 16)
    payload = bytes.fromhex(payload_hex)
    length = len(payload) - 4                    # the payload is secret ‖ CRC-32(secret)
    ds = bytearray(length)
    ds[offset] = xor
    dt = (zlib.crc32(bytes(ds)) ^ zlib.crc32(bytes(length))).to_bytes(4, 'big')
    delta = bytes(ds) + dt
    lam = gmul(other_x, ginv(x ^ other_x))       # Lagrange coefficient of x at 0
    w = ginv(lam)
    forged = bytes(p ^ gmul(d, w) for p, d in zip(payload, delta))
    body = bytes.fromhex(sid) + bytes([int(kk, 16), x]) + forged
    print('-'.join([tag, sid, kk, xx, forged.hex(), '%08x' % zlib.crc32(body)]))


if __name__ == '__main__':
    main()
