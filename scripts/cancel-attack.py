#!/usr/bin/env python3
"""The gap in the AMD tag with exactly k shares (README, "Forged shares"), used by CI.

  cancel-attack.py MINE OWN HONEST > forged.txt

MINE    file with the forgers' k - 1 genuine qs2 shares of the target split (one per line)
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


def parse(line):
    tag, sid, kk, xx, payload, _ = line.strip().split('-')
    if tag != 'qs2':
        sys.exit('not a qs2 hex share')
    return sid, int(kk, 16), int(xx, 16), bytes.fromhex(payload)


def main():
    mine = [parse(l) for l in open(sys.argv[1]) if l.strip()]
    own = [parse(l) for l in open(sys.argv[2]) if l.strip()]
    honest = [int(h) for h in sys.argv[3].split(',')]
    sid, k = mine[0][0], mine[0][1]
    C = [m[2] for m in mine]
    nodes = [0] + C
    n = len(mine[0][3])
    if len(C) != k - 1 or len(honest) < 2 or any(len(o[3]) != n for o in own):
        sys.exit('need k - 1 own shares, two or more honest indices, equal lengths')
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
    check = '%08x' % zlib.crc32(b'\x02' + bytes.fromhex(sid) + bytes([k, z]) + payload)
    print('-'.join(['qs2', sid, '%02x' % k, '%02x' % z, payload.hex(), check]))


if __name__ == '__main__':
    main()
