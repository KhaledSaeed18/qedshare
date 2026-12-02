# Background (simple version)

## Shamir's Secret Sharing in one picture

- Two points define exactly one line. One point fits infinitely many lines.
- Hide the secret where the line crosses the vertical axis (`x = 0`).
- Hand out points on the line as shares.
- One share: every secret is still possible. Two shares: the line — and the secret — is fixed.

For a threshold `k`, use a polynomial of degree `k − 1` instead of a line:

```
f(x) = s + a₁·x + a₂·x² + … + a_{k−1}·x^{k−1}
```

- `s` is the secret, `a₁ … a_{k−1}` are random.
- Share `i` is the pair `(xᵢ, f(xᵢ))` with `xᵢ ≠ 0` and all `xᵢ` distinct.
- Any `k` shares determine `f`, hence `f(0) = s` (Lagrange interpolation).
- Any `k − 1` shares are consistent with **every** possible `s` equally — information-theoretic security,
  unlike RSA/AES which rely on problems being hard to compute.

## Why GF(2⁸)?

We split the secret **byte by byte**; every byte gets its own polynomial with the same `xᵢ` values.
So arithmetic must happen in a field with exactly 256 elements: **GF(2⁸)**, the same field AES uses.

| Operation | In GF(2⁸) |
|-----------|-----------|
| Add / subtract | XOR (they are the same) |
| Multiply | Polynomial multiply over bits, reduce mod `x⁸ + x⁴ + x³ + x + 1` (`0x11B`) |
| Inverse | Every nonzero byte has one (`a²⁵⁴` works) |

Benefits vs a prime field: no big integers, no overflow, any-length secret, share size = secret size.

## Algorithms used

| Step | Algorithm |
|------|-----------|
| Evaluate polynomial | Horner's method |
| Reconstruct `f(0)` | Lagrange interpolation at 0 |
| Multiply | Constant-time shift-and-add (`xtime` with masks, no branches/tables) |
| Inverse | Exponentiation `a²⁵⁴` (only used on public share indices) |
| Randomness | OS CSPRNG (trusted, outside proofs) |

## Lagrange at zero (the formula we will implement)

```
s = Σᵢ yᵢ · Πⱼ≠ᵢ  xⱼ / (xⱼ − xᵢ)        (all arithmetic in GF(2⁸); − is XOR)
```

## Why `k − 1` shares reveal nothing (the idea behind the proof)

Say an attacker sees shares at a set of positions `T`, with `|T| ≤ k − 1`. Pick any other secret
`s'`. There is a polynomial `g` of degree `|T|` with `g(0) = 1` and `g(t) = 0` at every `t ∈ T`:
`g(x) = Π (1 + x/t)`. Then `f + (s + s')·g` has secret `s'` and **exactly the same shares on `T`**.
This swap pairs up the random choices one to one, so every secret explains the observed shares in
the same number of ways. That is the `perfect_secrecy` theorem (`03-theorems.md`).
