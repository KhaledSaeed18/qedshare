#!/usr/bin/env python3
"""The cancel attack on the AMD tag with exactly k shares (README, "Forged shares"), used by CI.
It beats qs2 shares (the gap of v0.6.0); qs3 shares refuse it with their tokens.

  cancel-attack.py MINE OWN HONEST > forged.txt

MINE    file with the forgers' k - 1 genuine shares of the target split (one per line; qs2 or qs3)
OWN     file with k shares of a split the forgers made themselves, of the secret they want
        (same length as the target secret)
HONEST  comma-separated indices of the honest shares that will be combined, e.g. 3,4

The forgers know f at their k - 1 indices C, so every other value is f(z) = E*l0(z) + known(z),
where E is the unknown tagged secret and l0, l_c are the Lagrange basis on {0} + C. Combining the
honest shares H with one forged share at index z rebuilds

    E' = (sum over h in H of w_h * l0(h)) * E + known + w_z * y,

with w the Lagrange weights at 0 of the indices H + [z]. With two or more honest shares, z can
be picked so that the first sum is 0: E' no longer depends on E. The forged payload y is then
chosen so that E' is the forgers' own valid encoding E* (rebuilt from OWN), and `combine` returns
their secret. One honest share cannot be cancelled this way (README).

On qs3 shares the forged share also needs a token: the forgers give it G*(z), the value at z of
the token polynomial in their own E*. But every honest share's token is G(h) for the dealer's G,
which E* does not contain, so `combine` refuses (`combine_detects_forgery_tok` in proofs/). A token is a
polynomial over GF(2^128) evaluated at an index from GF(2^8); multiplying by a GF(2^8) element
acts on each of the 16 bytes separately, so it is computed byte by byte here.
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


def basis(xs, i, z):
    """The Lagrange basis polynomial of node i among xs, at z."""
    r = 1
    for j, xj in enumerate(xs):
        if j != i:
            r = gmul(r, gmul(z ^ xj, ginv(xs[i] ^ xj)))
    return r


VERSION = {'qs2': b'\x02', 'qs3': b'\x03'}


def parse(line):
    parts = line.strip().split('-')
    if parts[0] not in VERSION or len(parts) != (7 if parts[0] == 'qs3' else 6):
        sys.exit('not a qs2/qs3 hex share')
    tag, sid, kk, xx, payload = parts[:5]
    return sid, int(kk, 16), int(xx, 16), bytes.fromhex(payload), tag


def main():
    if len(sys.argv) != 4:
        sys.exit('usage: cancel-attack.py MINE OWN HONEST_INDICES   (e.g. mine.txt own.txt 3,4)')
    mine = [parse(l) for l in open(sys.argv[1]) if l.strip()]
    own = [parse(l) for l in open(sys.argv[2]) if l.strip()]
    honest = [int(h) for h in sys.argv[3].split(',')]
    sid, k, tag = mine[0][0], mine[0][1], mine[0][4]
    C = [m[2] for m in mine]
    nodes = [0] + C
    n = len(mine[0][3])
    if len(C) != k - 1 or len(honest) < 2 or any(len(o[3]) != n for o in own):
        sys.exit('need k - 1 own shares, two or more honest indices, equal lengths')
    if len(own) != k or any(s[4] != tag for s in mine + own):
        sys.exit('OWN must hold k shares, and all shares must have one format')
    # E*: the forgers' own tagged secret, rebuilt from their own split.
    ox = [o[2] for o in own]
    target = [0] * n
    for i, o in enumerate(own):
        w = basis(ox, i, 0)
        for b in range(n):
            target[b] ^= gmul(w, o[3][b])
    # An index z that cancels the honest shares' dependence on E.
    for z in range(1, 256):
        if z in honest or z in C:
            continue
        Z = honest + [z]
        a = 0
        for i, h in enumerate(honest):
            a ^= gmul(basis(Z, i, 0), basis(nodes, 0, h))
        if a == 0:
            break
    else:
        sys.exit('no cancelling index')
    wz = basis(Z, len(honest), 0)
    y = []
    for b in range(n):
        known = 0
        for i, h in enumerate(honest):
            fh = 0
            for j in range(len(C)):
                fh ^= gmul(mine[j][3][b], basis(nodes, j + 1, h))
            known ^= gmul(basis(Z, i, 0), fh)
        y.append(gmul(target[b] ^ known, ginv(wz)))
    payload = bytes(y)
    token = b''
    if tag == 'qs3':
        # E* = s* || G* || x* || t*: the k coefficients of G* (16 bytes each) end 32 bytes from
        # the end. Token byte b is sum over j of G*_j[b] * z^j in GF(2^8).
        coeffs = target[n - 32 - 16 * k:n - 32]
        tok = [0] * 16
        zj = 1
        for j in range(k):
            for b in range(16):
                tok[b] ^= gmul(coeffs[16 * j + b], zj)
            zj = gmul(zj, z)
        token = bytes(tok)
    check = '%08x' % zlib.crc32(VERSION[tag] + bytes.fromhex(sid) + bytes([k, z]) + payload + token)
    out = [tag, sid, '%02x' % k, '%02x' % z, payload.hex()] + ([token.hex()] if token else [])
    print('-'.join(out + [check]))


if __name__ == '__main__':
    main()
