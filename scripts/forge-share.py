#!/usr/bin/env python3
"""Forge a qedshare hex share: the attacks from the README's threat model, used by CI.

Mode 1, change the secret:  forge-share.py OTHER_X OFFSET XOR_HEX < share.txt > forged.txt
  The holder of one share changes it so that, combined with the share at index OTHER_X (exactly
  k = 2 shares), the rebuilt secret has byte OFFSET XOR-ed with XOR_HEX. The forger never sees
  the secret: Shamir reconstruction is linear, so the change can be computed blind.
  * qs1 shares: CRC-32 is affine, so the forger also fixes the secret tag, and with exactly k
    shares `qedshare combine` returns the chosen secret (the documented limit of qs1).
  * qs2 and qs3 shares: the AMD tag depends on a random key the forger does not know, so the
    tag cannot be fixed; `combine` refuses, except with probability at most (D + 2) / 2^128
    (theorem `amd_detect`). A qs3 share keeps its token. For the cancel attack, which beats
    qs2 with two or more honest shares and is refused by the qs3 tokens, see cancel-attack.py.

Mode 2, change the index:   forge-share.py --relabel NEW_X < share.txt > forged.txt
  The share keeps its payload but claims index NEW_X. With exactly k shares this turns the
  rebuilt bytes E into a*E + b with a != 1. qs2 and qs3 refuse this too.

In both modes the per-share CRC-32 is recomputed, so the forged share passes the typo check.
With k + 1 or more shares, every forgery is refused in every format (`combine_detects_forgery`).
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


VERSION = {'qs1': b'', 'qs2': b'\x02', 'qs3': b'\x03'}


def checksum(tag, sid, k, x, payload, token):
    """The per-share CRC-32: over a version byte (2 for qs2, 3 for qs3, none for qs1), then
    setid || k || x || payload || token (the token only in qs3)."""
    return '%08x' % zlib.crc32(VERSION[tag] + bytes.fromhex(sid) + bytes([k, x]) + payload + token)


def fields(tag, sid, kk, x, payload, token):
    """The fields of a hex share, with a fresh checksum."""
    out = [tag, sid, kk, '%02x' % x, payload.hex()]
    if tag == 'qs3':
        out.append(token.hex())
    return '-'.join(out + [checksum(tag, sid, int(kk, 16), x, payload, token)])


USAGE = ('usage: forge-share.py OTHER_X OFFSET XOR_HEX < share   (change the rebuilt secret)\n'
         '       forge-share.py --relabel NEW_X < share           (hand it in under another index)')


def main():
    args = sys.argv[1:]
    if not (len(args) == 2 and args[0] == '--relabel') and len(args) != 3:
        sys.exit(USAGE)
    parts = sys.stdin.readline().strip().split('-')
    tag = parts[0]
    if tag not in VERSION or len(parts) != (7 if tag == 'qs3' else 6):
        sys.exit('not a qs1/qs2/qs3 hex share')
    sid, kk, xx, payload_hex = parts[1:5]
    token = bytes.fromhex(parts[5]) if tag == 'qs3' else b''
    k, x = int(kk, 16), int(xx, 16)
    payload = bytes.fromhex(payload_hex)
    if args[0] == '--relabel':
        if not 1 <= int(args[1]) <= 255:
            sys.exit('NEW_X must be between 1 and 255')
        print(fields(tag, sid, kk, int(args[1]), payload, token))
        return
    other_x, offset, xor = int(args[0]), int(args[1]), int(args[2], 16)
    secret_len = len(payload) - 4 if tag == 'qs1' else len(payload)
    if not 1 <= other_x <= 255 or other_x == x:
        sys.exit("OTHER_X must be between 1 and 255 and differ from the share's own index")
    if not 0 <= offset < secret_len or not 0 <= xor <= 255:
        sys.exit(f'OFFSET must be below {secret_len} and XOR_HEX one byte')
    if tag == 'qs1':                             # the payload is secret || CRC-32 tag
        length = len(payload) - 4
        ds = bytearray(length)
        ds[offset] = xor
        delta = bytes(ds) + (zlib.crc32(bytes(ds)) ^ zlib.crc32(bytes(length))).to_bytes(4, 'big')
    else:                                        # the AMD tag cannot be fixed up blind
        ds = bytearray(len(payload))
        ds[offset] = xor
        delta = bytes(ds)
    lam = gmul(other_x, ginv(x ^ other_x))       # Lagrange coefficient of x at 0
    w = ginv(lam)
    forged = bytes(p ^ gmul(d, w) for p, d in zip(payload, delta))
    print(fields(tag, sid, kk, x, forged, token))


if __name__ == '__main__':
    main()
