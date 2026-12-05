<div align="center">

# qedshare

**Shamir's Secret Sharing, with the important parts proven in Lean 4.**

*Pronounced "Q-E-D share". Q.E.D. is how a proof ends.*

[![CI](https://github.com/KhaledSaeed18/qedshare/actions/workflows/ci.yml/badge.svg)](https://github.com/KhaledSaeed18/qedshare/actions/workflows/ci.yml)
[![API docs](https://github.com/KhaledSaeed18/qedshare/actions/workflows/docs.yml/badge.svg)](https://khaledsaeed18.github.io/qedshare/)
[![Release](https://img.shields.io/github/v/release/KhaledSaeed18/qedshare?label=release&color=blue)](https://github.com/KhaledSaeed18/qedshare/releases)
[![Lean](https://img.shields.io/badge/Lean-v4.36.0-0b3d91)](lean-toolchain)
[![sorry](https://img.shields.io/badge/sorry-0-brightgreen)](#guarantees)
[![Axiom audit](https://img.shields.io/badge/axiom%20audit-in%20CI-brightgreen)](proofs/QedShareProofs/Axioms.lean)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

[Quick start](#quick-start) ·
[How it works](#how-it-works) ·
[Guarantees](#guarantees) ·
[Word shares](#word-shares) ·
[Threat model](#threat-model) ·
[API docs](https://khaledsaeed18.github.io/qedshare/)

</div>

Split a secret (a password-manager master key, an SSH key, a wallet seed) into `n` shares so that
**any `k` shares rebuild it** and **any `k − 1` shares reveal nothing at all**. qedshare is a
small command-line tool whose key properties are **theorems checked by Lean's kernel**, about the
exact code the executable runs, not just tests.

> [!WARNING]
> **Early development, not audited.** The CLI works and every guarantee below is proven (zero
> `sorry`; CI fails on any). Do not use it for real secrets yet.

## Contents

- [Highlights](#highlights)
- [Quick start](#quick-start)
- [How it works](#how-it-works)
- [Usage](#usage)
- [Word shares](#word-shares)
- [Guarantees](#guarantees)
- [What you have to trust](#what-you-have-to-trust)
- [Threat model](#threat-model)
- [Share format](#share-format)
- [Design](#design)
- [Building](#building)
- [Prior work](#prior-work)
- [Contributing, security, changelog](#contributing-security-changelog)
- [License](#license)

## Highlights

- **Proven correct.** Any `k` distinct shares of one split rebuild exactly the secret
  (`combine_split`).
- **Proven secret.** Any `k − 1` shares are equally consistent with every possible secret of
  the same length (`perfect_secrecy`), stated over *all* randomness, so the classic "nonzero top coefficient" bug
  cannot hide.
- **Proven careful.** No share at `x = 0`, distinct indices, and rejection of duplicates, too few
  shares and `x = 0`.
- **Catches forged shares.** Give `combine` one share more than needed and every forgery is
  refused, with no probability at all (`combine_detects_forgery`); with two or more extra shares
  it also names the share that does not fit. With exactly `k` shares, a 32-byte AMD tag over
  GF(2¹²⁸) and a 16-byte token in every `qs3` share refuse **every** forgery except with
  probability at most about 2⁻¹¹², whatever the forgers do (`combine_detects_forgery_tok`; see
  [Forged shares](#forged-shares)).
- **Constant-time-style arithmetic.** GF(2⁸) multiply with no branches and no table lookups on
  secret data, proven equal to the textbook multiply on all 65,536 inputs.
- **Two share forms.** Compact hex (`qs3-…`) for copy-paste, or **words** for writing on paper,
  with a proven round trip for both. Hex and word shares mix freely in `combine`.
- **Fails loudly.** Per-share CRC-32 against typos, a random set id against mixing splits, and the
  AMD tag over the rebuilt secret. Error messages never contain secret bytes.
- **Audited axioms.** Every headline theorem's axioms are printed and checked in CI; anything
  outside the trusted base (a `sorry`, `native_decide`, a stray `axiom`) fails the build.
- **A frozen share format.** Every later version reads the `qs3` shares written today; a change
  to the format gets a new tag ([Format stability](#format-stability)).
- **Ready-made binaries.** Each release has `qedshare` for Linux and macOS, built by CI from
  the tag, with a SHA-256 file and a build provenance attestation.

## Quick start

Download a binary (Linux x86_64 or aarch64, macOS on Apple Silicon) from the
[latest release](https://github.com/KhaledSaeed18/qedshare/releases/latest), from v0.16.0 on:

```sh
# Pick your system: x86_64-linux, aarch64-linux or aarch64-macos.
gh release download --repo KhaledSaeed18/qedshare --pattern '*aarch64-macos*'
shasum -a 256 -c qedshare-*.tar.gz.sha256                 # the download is intact
gh attestation verify qedshare-*.tar.gz --repo KhaledSaeed18/qedshare   # built by this repo's CI
tar -xzf qedshare-*.tar.gz && ./qedshare-*/qedshare --version
```

Or build it from source:

```sh
# 1. Install elan (the Lean version manager); the pinned toolchain is fetched automatically.
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none

# 2. Build (no Mathlib needed for the CLI).
git clone https://github.com/KhaledSaeed18/qedshare && cd qedshare
lake build
alias qedshare="$PWD/.lake/build/bin/qedshare"
```

Split a secret into 3 shares, any 2 of which rebuild it:

```console
$ printf 'correct horse battery staple' | qedshare split -k 2 -n 3
qs3-d6ad9f5e-02-01-eb0508c000584bf713c089a95a8756acd5ba10913966f4588956ec28765487d8a229f125d10ffc98d50c3c40e1a01a5ac0fbdfc9df49a9f4cc375eb14e864659db2f34a54a368a2eeb71c63715e55d83a1208a9b859f2b62775ee91d-aefa6c9fcd4c7435a4b960b1683a5195-734c4904
qs3-d6ad9f5e-02-02-68bb860daf150a959e2a9fdc1b750ae02df38faff9ac662caa3c77ff553c27f8d77a21b48b835562f53a72f289dab25d5f11e12860df5f727f0245afdd42221c9e898c6bf194f949e2f109816b752827d9cfed6b6bd6089c90f9ebfa-fe7bea7609b0309461f476309456a843-d465b1ad
qs3-d6ad9f5e-02-03-e0d1fcbfca2e3542e585640624d23e2d8c3dfa4cb9eae100421af7b2bded47110d4b9832bd0e32341c28489c580523a92abe0277fcad0df9e7114ca5acf7f7d654ebe4d89803219de5784c1a4105f2b2f163393b3118e03fcd6d1ca7-ce0461d8bce40c0222cf8d4fc072fff8-4d4871f3
```

The same, as words:

```console
$ printf 'correct horse battery staple' | qedshare split -k 2 -n 3 --words > shares.txt
$ cat shares.txt
adult cup enforce sure cactus purpose gown junk retire chronic gadget praise strike curtain …
adult cup enforce sure cage come correct tobacco toddler vote surface please never poet …
adult cup enforce sure cage purity submit injury cheap walk flower execute shaft choice …

$ head -n 2 shares.txt | qedshare combine
correct horse battery staple
```

## How it works

Each byte of the secret is the constant term of its own random polynomial of degree `k − 1` over
the finite field GF(2⁸). A share is the value of every polynomial at one point `x ∈ {1, …, n}`.
Any `k` points pin down a degree-`(k − 1)` polynomial (Lagrange interpolation), so `k` shares give
back the constant term, the secret; `k − 1` points are consistent with every constant term
equally often.

```mermaid
flowchart LR
    subgraph SPLIT["split -k K -n N"]
        direction TB
        sec["secret bytes s"] --> tag["append random token coefficients G,<br/>key x and AMD tag<br/>t = x^(D+2) + Σ mᵢ·xⁱ over m = s ‖ G<br/>(GF(2¹²⁸))"]
        tag --> poly["one random polynomial per byte<br/>f(x) = byte + r₁x + … + r₍ₖ₋₁₎xᵏ⁻¹"]
        rng[("OS random<br/>bytes")] -.-> poly
        poly --> eval["evaluate at x = 1 … N<br/>(Horner, GF(2⁸))"]
    end
    eval --> s1["share 1<br/>+ token G(1)"]
    eval --> s2["share 2<br/>+ token G(2)"]
    eval --> sd["…"]
    eval --> sn["share N<br/>+ token G(N)"]
    subgraph COMBINE["combine (any K shares)"]
        direction TB
        chk["decode and check<br/>each share"] --> lag["Lagrange interpolation<br/>at x = 0, per byte"]
        lag --> tagchk["check the AMD tag,<br/>then every share's token"]
    end
    s1 --> chk
    sn --> chk
    tagchk --> out["secret bytes"]
```

Arithmetic is byte-wise in GF(2⁸) with the AES polynomial `x⁸ + x⁴ + x³ + x + 1` (`0x11B`):
addition is XOR, and multiplication is a branch-free shift-and-add loop with no lookup tables.
The AMD tag and the share tokens (see [Forged shares](#forged-shares)) are computed in GF(2¹²⁸),
built from GF(2⁸) by four quadratic extensions, so they use the same branch-free multiply.

## Usage

| Command | What it does |
|---------|--------------|
| `qedshare split -k <k> -n <n> [--words] [--in <file>] [--out-dir <dir>]` | Read the secret from stdin (or `--in`), print `n` shares, one per line; with `--out-dir`, write `share-<i>.txt` files (owner read/write only) |
| `qedshare combine [-o <file>] [<share-file>…]` | Rebuild the secret from shares (files, or one per line on stdin) and write it to stdout; hex and word shares can be mixed. With `-o`/`--out`, write it to a new file (owner read/write only) instead |
| `qedshare verify [<share-file>…]` | Run every check `combine` runs and report whether the shares rebuild a secret, without writing the secret anywhere: a way to test stored shares |
| `qedshare info [<share-file>…]` | Describe each share (format, set id, index, threshold, secret length) and say whether there are enough of them; nothing is combined |
| `qedshare convert --words\|--hex [<share-file>…]` | Rewrite shares in the other form; every share is fully checked, the secret is never rebuilt |
| `qedshare --help`, `split --help`, `combine --help`, … | Full usage, with examples |

```sh
qedshare split --threshold 3 --shares 5 < secret.txt > shares.txt     # 3-of-5, hex, to stdout
qedshare split -k 2 -n 3 --words --in key.bin --out-dir shares/        # 2-of-3, words, to files
qedshare combine -o key.bin shares/share-1.txt shares/share-3.txt      # any 2 of them, to a new file
head -n 3 shares.txt | qedshare combine > secret.txt                    # shares on stdin
qedshare combine shares.txt > secret.txt                                # a file with one share per line
qedshare verify shares/share-*.txt                                      # do they still rebuild a secret?
qedshare info shares/share-2.txt                                        # which split, which index, how many needed
qedshare convert --hex shares/share-2.txt                               # words → hex
```

```console
$ qedshare info shares/share-2.txt
shares/share-2.txt: qs3 word share, set ca850a38, index 2, threshold 2, secret of 32 bytes
1 share of set ca850a38: 1 more needed to rebuild the secret (threshold 2)

$ qedshare verify shares/share-1.txt shares/share-2.txt shares/share-3.txt
ok: the 3 shares fit together and rebuild a secret of 32 bytes
```

**Share files.** A file holds one share (a word share may be wrapped over several lines), or
several shares, one per line, as `split` prints them. Blank lines, Windows line ends and a
byte-order mark are ignored. Without files, shares are read from stdin, one per line. An argument
that starts with `-` is an option; put `--` before file names that start with `-`.

**Files that are written.** `split --out-dir` and `combine -o` create their files for the owner
only (`rw-------`), set before any content is written, and never overwrite: if a file exists,
nothing is written. A directory that `--out-dir` has to create is also for the owner only. If
writing a set of shares fails halfway, the files already written are removed.

| Limit | Value |
|-------|-------|
| Threshold and share count | `2 ≤ k ≤ n ≤ 255` |
| Secret size | up to **1 MiB** (a 1 MiB split, or combine from `k` shares, takes well under a second for small `k`; each extra share adds about a third of a second) |
| Memory for a 1 MiB secret | `split`: about 200 MB, plus 2 MB per share written (300 MB for `k = 20`, `n = 30`). `combine` and `verify`: about 12 MB, plus 1.4 MB per share given (14 MB for 2 shares, 41 MB for 20, 52 MB for 30), the same for separate files, one file with a share per line, and stdin. `info`: 14 MB for 30 shares. `convert` of shares in files: 14 MB for any number of shares (it reads the files twice: once to check every share, once to print them); of shares on stdin: about 12 MB, plus 1.4 MB per share (it keeps the shares it read until the last one is checked, so that nothing is printed if one is refused). Text that is not a good share (damaged, cut short, upper case, several long fields, characters outside ASCII) is read from its bytes like a good one (under 30 MB). Small secrets (keys, passwords) need a few MB |
| Secret size for word shares | up to **223 − 16k bytes** for threshold `k` (191 for `k = 2`, 175 for `k = 3`, 15 for `k = 13`); none for `k ≥ 14`, use hex. Old `qs2` word shares: 223, `qs1`: 251 |
| Exit codes | `0` success · `1` error (unreadable input, rejected shares) · `2` bad usage (unknown command or option, an option given twice, `k` or `n` missing, not a number or out of range) |

> [!TIP]
> **Bring one share more than you need.** With `k + 1` or more shares, `combine` checks that the
> shares all fit together, which refuses every forged or wrong share with certainty. With exactly
> `k`, the AMD tag and the share tokens refuse forgeries with probability at least
> `1 − (D + 2) / 2¹²⁸`, which is overwhelming but not certain (see [Forged shares](#forged-shares)).

> [!TIP]
> Shamir sharing is meant for keys and passwords. To protect a large file, encrypt it with a
> normal tool and split the key.

The secret is never a command-line argument (it would land in shell history and the process
list): it is read from stdin or a file only.

## Word shares

`split --words` writes each share as a line of words from the
[BIP-39 English word list](https://github.com/bitcoin/bips/blob/master/bip-0039/english.txt)
(2048 words, 11 bits each). Words are easier than hex to write on paper, read aloud, and check.

```mermaid
flowchart LR
    rec["share record<br/>(same as qs3)"] --> bytes["bytes<br/>3 ‖ setid ‖ k ‖ x ‖ len ‖ payload ‖ token ‖ crc32"]
    bytes --> bits["bits<br/>most significant first"]
    bits --> groups["groups of 11 bits<br/>last one padded with 0"]
    groups --> words["one word per group<br/>words[0 … 2047]"]
```

- **Forgiving input.** Upper or lower case, any spacing, and the first **4 letters** of a word are
  enough (`aban` → `abandon`). Lean proves that 4 letters never fit two words (`prefix_unique`).
- **Helpful errors.** A typo is reported by position (`word 4 is not in the word list`); the word
  itself is never echoed.
- **Same record as hex.** A word share carries exactly the data of its hex form (set id, `k`,
  `x`, payload, token, checksum), so `convert` is lossless both ways and every check still applies.
- **Length.** With threshold `k`, a secret of `L` bytes becomes `⌈8·(L + 60 + 16k) / 11⌉` words
  (12 bytes of header and checksum, 32 bytes of AMD key and tag, `16k` bytes of token
  coefficients, 16 bytes of token). For `k = 2`:

  | Secret | 16 bytes | 28 bytes | 32 bytes | 64 bytes | 191 bytes (max) |
  |--------|---------:|---------:|---------:|---------:|----------------:|
  | Words per share | 79 | 88 | 91 | 114 | 206 |

> [!NOTE]
> **All shares of one split start with the same 4 words.** The first 44 bits are the format
> version, the random set id and half of `k`, which are public and identical for every share of a
> split (the set id is in hex shares too). Nothing secret is in them; they let `combine` tell
> shares of different splits apart.

> [!CAUTION]
> **Word shares are not BIP-39 mnemonics.** qedshare only borrows the word list. A word share is
> not a wallet seed phrase, and a wallet will not accept it (or worse, will derive an unrelated
> wallet from it). qedshare is not compatible with SLIP-39 either: SLIP-39 requires PBKDF2,
> HMAC-SHA256 and its own checksum, which are out of scope here.

> [!TIP]
> **Splitting a wallet seed still works**, because qedshare splits any bytes. Put the seed
> phrase in a file, split it, and store the shares:
>
> ```sh
> qedshare split -k 2 -n 3 --words < seed.txt > shares.txt
> ```
>
> To recover, run `qedshare combine` on any `k` shares and enter the phrase it prints into the
> wallet. Two things differ from a wallet's own backup (SLIP-39): the shares only work with
> qedshare, and `combine` shows the whole seed on the computer that runs it, so use a machine
> you trust, ideally offline. qedshare is not audited yet; see the warning at the top before
> using it for a real seed.

## Guarantees

| # | Guarantee | Theorems | Status |
|---|-----------|----------|--------|
| 1 | GF(2⁸) arithmetic satisfies the field laws | `GF256.add_comm`, `add_assoc`, `mul_comm`, `mul_assoc`, `mul_add`, `mul_inv`, … | ✅ proven |
| 2 | Constant-time multiply ≡ textbook multiply, for every input | `GF256.mul_eq_mulSpec` | ✅ proven |
| 3 | `split` never emits a share at `x = 0`, and all indices are distinct | `Shamir.split_no_zero_index`, `split_distinct_indices`, `split_length` | ✅ proven |
| 4 | Any `k` or more distinct shares from one split reconstruct the exact secret | `Shamir.combine_split` (from `Poly.interpolate_correct`, with Mathlib's Lagrange interpolation) | ✅ proven |
| 5 | Any `k − 1` shares are equally consistent with every possible secret of the same length (perfect secrecy; the length itself is not hidden, see [Threat model](#threat-model)) | `Shamir.perfect_secrecy` (bijection form), `perfect_secrecy_card` + `validRand_finite` (counting form) | ✅ proven |
| 6 | Invalid parameters, duplicate shares, too few shares and `x = 0` are rejected | `Shamir.Params.mk?_isSome_iff`, `combine_rejects_duplicates`, `combine_rejects_too_few`, `combine_rejects_zero_index` | ✅ proven |
| 7 | Hex share encoding round-trips (`decode ∘ encode = id`), for every share whose token has the length its format needs (16 bytes for `qs3`, none before) | `Encoding.decode_encode`, `stripTag_withTag` | ✅ proven |
| 8 | Word share encoding round-trips, for every share with a payload of at most 255 bytes and a token of the length its format needs | `Mnemonic.decode_encode` (with `Bits.unpack_pack`) | ✅ proven |
| 9 | The word list has 2048 distinct words, none empty or containing whitespace; `lookup` maps each word back to its position, and no two words share their first 4 letters | `Wordlist.size_words`, `words_injective`, `words_wellFormed`, `lookup_getElem`, `prefix_unique` | ✅ proven |
| 10 | Given `k` genuine shares of a split (distinct indices) plus **any** share that is not the split's share at its own index (changed, forged or foreign), `combine` refuses; genuine shares always pass this check | `Shamir.combine_detects_forgery`, `combine_consistent_split`, `combine_rejects_inconsistent` (from `Poly.interpolateAt_correct`) | ✅ proven |
| 11 | The tower GF(2⁸) ⊂ GF(2¹⁶) ⊂ … ⊂ GF(2¹²⁸) used by the AMD tag is a field with 2¹²⁸ elements, and scaling by a byte is multiplication by that byte | `GF2_128.isField`, `GF2_128.card`, `Quad.instField`, `trace_eq_zero_of_root`, `scale_eq_embed_mul` | ✅ proven |
| 12 | AMD tag: decoding a correctly tagged secret gives it back; and for every secret and every change `E ↦ a·E + Δ` (`a ≠ 0`) other than the identity, at most `D + 2` of the 2¹²⁸ keys let the changed bytes pass the tag check | `Amd.decode_encode`, `Amd.amd_detect` (with `Amd.chooseD_spec`) | ✅ proven |
| 13 | End to end, for `qs2`, over all randomness: with forgers holding the shares at `T` (at most `k − 1`) and handing in any shares built from them, next to honest shares in **any order**, `combine` accepts changed bytes for at most a `(D + 2) / 2¹²⁸` fraction of random choices, **if** only one honest share is given **or** every forged share uses an index in `T` | `Shamir.combine_detects_forgery_whp` (with `rebuild_eq`: the rebuilt bytes are `a·E + Δ`), `combine_detects_forgery_whp_any_order` | ✅ proven |
| 14 | `qs3` share tokens: decoding a correctly tagged secret with the tokens of its own token polynomial gives the secret back | `Token.decode_encode` | ✅ proven |
| 15 | End to end, for `qs3`, over all randomness: with forgers holding the shares and tokens at `T` (at most `k − 1`) and handing in **any** shares with **any** tokens, next to **any** number of honest shares (at least one) in **any order**, `combine` accepts changed bytes for at most a `(D + 2) / 2¹²⁸` fraction of random choices. No case condition | `Shamir.combine_detects_forgery_tok` (with `Token.tokens_of_decode_forge`: the rebuilt tokens are `a·G(i) + D(i)`), `combine_detects_forgery_tok_any_order` | ✅ proven |
| 16 | Perfect secrecy with tokens: any `k − 1` shares **with their tokens** are equally consistent with every possible secret of the same length | `Shamir.perfect_secrecy_tok` | ✅ proven |
| 17 | CLI: every share string `split` writes (hex or words) reads back to the record it encodes, through the CLI's own text handling (whitespace trimming, word splitting, case, checksum) | `Cli.decodeShare_encodeRecord` | ✅ proven |
| 18 | CLI round trip: whatever `qedshare split` writes, `qedshare combine` on any `k` or more distinct of those strings, in any order, with any labels, returns exactly the secret. The executable calls memory-light versions of the pure functions, each proven to return exactly what the list-based one returns, for every input: `makeSharesBytes` for `makeShares`, `recoverSecretBytes` for `recoverSecret` (the secret as a byte array, or the same error), and the same for `verify`, `info` and `convert` | `Cli.recoverSecret_makeShares` (with `Cli.makeShares_eq`), `Cli.makeSharesBytes_eq`, `Cli.recoverSecretBytes_eq`, `Cli.verifyPacked_decodeAll`, `Cli.describeSharesBytes_eq`, `Cli.convertSharesBytes_eq` | ✅ proven |
| 19 | CLI acceptance: when `qedshare combine` returns a secret, every input was read as a share, the shares agree on set id, threshold and format, at least `k` were given, and the secret is exactly `combine` followed by the format's check (for `qs3`, `Token.decode`), so rows 13 and 15 apply to the CLI as it runs, in whatever order the shares are given | `Cli.recoverSecret_ok` | ✅ proven |
| 20 | `combine` does not depend on the order of the shares: if it returns a result for a list of shares, it returns the same result for every reordering of that list (although it checks the shares after the first `k` against the first `k`) | `Shamir.combine_perm` (with `Poly.interpolateAt_of_degree_lt`) | ✅ proven |
| 21 | The odd-share-out hint is right for one bad share: among `k + 2` or more shares of one split with distinct indices, of which exactly one was changed (the index of a share of the split, another payload), leaving out one share makes `combine` accept exactly when that share is the changed one, so the CLI names it. With two or more bad shares nothing is proven: it stays a hint | `Shamir.combine_eraseIdx_ok_iff`, `Cli.oddOneOut_names_bad` | ✅ proven |

All names are in the `QedShare` namespace. Each one is in the
[API docs](https://khaledsaeed18.github.io/qedshare/) with its exact statement, a plain-English
doc comment and a link to its source. (`combine_split`, `combine_detects_forgery`,
`combine_consistent_split`, the interpolation theorems and `perfect_secrecy_card` need Mathlib, so
they live in [`proofs/`](proofs/), which the API docs do not cover; so do the GF(2¹²⁸) field
facts, `amd_detect`, `combine_detects_forgery_whp`, `combine_detects_forgery_tok`,
`perfect_secrecy_tok`, `recoverSecret_makeShares` and `oddOneOut_names_bad`.) CI also checks that the word list is byte-for-byte the official BIP-39 English list
(SHA-256 `2f5eed53…3b24dbda`).

How the headline theorems build on each other:

```mermaid
flowchart BT
    mulspec["mul_eq_mulSpec<br/>fast multiply = textbook"] --> laws["field laws<br/>add/mul comm, assoc, distrib, inverse"]
    laws --> field["GF256 is a Mathlib Field<br/>(proofs/)"]
    field --> bridge["toPoly: our Horner eval =<br/>Mathlib polynomial eval"]
    bridge --> interp["interpolate_correct, interpolateAt_correct<br/>Mathlib's Lagrange"]
    interp --> cons["combine_consistent_split<br/>genuine shares fit"]
    cons --> cs["combine_split<br/>correctness"]
    interp --> cs
    split["split_no_zero_index<br/>split_distinct_indices"] --> cs
    interp --> forge["combine_detects_forgery<br/>forged share refused"]
    uniq["Mathlib: two polynomials of degree < k<br/>agreeing on k points are equal"] --> forge
    laws --> van["eval_vanishing<br/>g(0) = 1, g(t) = 0 on T"]
    van --> ps["perfect_secrecy<br/>bijection on randomness"]
    ps --> psc["perfect_secrecy_card<br/>equal counts"]
    fin["validRand_finite"] --> psc
    up["Bits.unpack_pack"] --> mn["Mnemonic.decode_encode"]
    wl["word list facts<br/>(decide)"] --> mn
    hexrt["Hex.decode_encode"] --> enc["Encoding.decode_encode"]
    tower["GF2_128.isField<br/>tower of quadratic extensions"] --> amd["amd_detect<br/>forgery passes for ≤ D + 2 keys"]
    poly["Mathlib: a nonzero polynomial<br/>has ≤ degree roots"] --> amd
    amd --> whp["combine_detects_forgery_whp<br/>qs2, end to end, two cases"]
    ps --> whp
    interp --> whp
    whp --> tok["combine_detects_forgery_tok<br/>qs3, end to end, every strategy"]
    van --> tok
    ps --> pst["perfect_secrecy_tok<br/>k − 1 shares with tokens"]
    cs --> cli["recoverSecret_makeShares<br/>CLI: split output reads back"]
    enc --> cli
    mn --> cli
    tokrt["Token.decode_encode"] --> cli
```

<details>
<summary><b>Perfect secrecy, in one paragraph</b></summary>

For a set `T` of at most `k − 1` share indices and two secrets `s`, `s'`, take
`g(x) = Πₜ∈T (1 + x·t⁻¹)`: `g(0) = 1` and `g(t) = 0` on `T`. Mapping each byte's random
polynomial `f` to `f + (s + s')·g` turns a split of `s` into a split of `s'` with the same shares
on `T`, and doing it twice gives back the original (characteristic 2). So it is a bijection on the
randomness, and every view of `k − 1` shares is produced equally often from `s` and from `s'`.
The theorem quantifies over **all** randomness, so a `split` that forced a nonzero top coefficient
would not satisfy it.

</details>

<details>
<summary><b>Forgery detection, in one paragraph</b></summary>

Suppose `combine` accepted. Then every given share lies on the polynomial `Q` rebuilt from the
first `k` of them: the first `k` trivially, the rest because the consistency check passed. The `k`
genuine shares also lie on the split's polynomial `P`. Both have degree `< k` and agree on `k`
distinct points, so `P = Q`. Hence every given share, including the forged one, is exactly the
genuine share at its index, which contradicts it being forged. No probability and no hardness
assumption is involved. The condition is that `k` genuine shares are present; with exactly `k`
shares this argument says nothing, and only the AMD tag (below) is left.

</details>

**Not proven:** the IO part of the CLI (argument parsing, reading files and stdin, deciding
which lines of a file are shares, writing stdout and files, the OS random bytes, naming the odd
share out when more than one share is bad, `verify` and `info`), which is covered by 501 tests and an end-to-end run in CI; the pure steps between them, from secret and random bytes to share strings
and back, are proven (rows 17 to 19); and timing side channels (the arithmetic is branch-free and
table-free, but constant time is not proven).

## What you have to trust

"Proven" means checked by Lean's kernel, relative to this trusted base:

- The Lean kernel and compiler, and the C toolchain.
- The OS random number generator: `IO.getRandomBytes`, which reads `/dev/urandom` on macOS and
  Linux (`BCryptGenRandom` on Windows). The theorems assume the randomness is uniform.
- One auxiliary axiom per `bv_decide` call (`<theorem>._native.bv_decide.ax_…`). `bv_decide` gets
  an LRAT certificate from a SAT solver and checks it with compiled code; the axiom records that
  the checker accepted it. So we trust the compiled checker, not the SAT solver.
- Lean's standard axioms `propext`, `Classical.choice`, `Quot.sound`.
- The compiler's `@[csimp]` substitution: it swaps a definition for a version that a checked
  theorem proves equal (part of trusting the compiler, listed for transparency).
- Mathlib's definitions of `Polynomial` and `Lagrange` (we trust that they mean what they say).

[`proofs/QedShareProofs/Axioms.lean`](proofs/QedShareProofs/Axioms.lean) prints the axioms of every
headline theorem and **fails the build** on anything outside this list (`sorry`, `native_decide`,
or a user `axiom`). CI runs it on every push. The word-list checks over all 2048 words use `decide +kernel`, which
the kernel checks itself and which adds no axiom.

## Threat model

| Attacker | Defence |
|----------|---------|
| Holds up to `k − 1` shares | Perfect secrecy (`perfect_secrecy`, `perfect_secrecy_card`; with the `qs3` tokens, `perfect_secrecy_tok`) |
| Supplies a corrupted or mistyped share | Per-share CRC-32 rejects it before combining (catches accidents, not attacks) |
| Forges or changes their own share on purpose | With `k + 1` or more shares: refused, for every forgery (`combine_detects_forgery`), and named when `k + 2` or more are given. With exactly `k` `qs3` shares: refused by the AMD tag and the share tokens except with probability at most `(D + 2) / 2¹²⁸`, for every forging strategy (`combine_detects_forgery_tok`). With exactly `k` old `qs2` shares: refused by the AMD tag except with probability at most `(D + 2) / 2¹²⁸`, in the cases below; **not detected** when forgers holding `k − 1` shares hand in a share under a new index next to two or more honest shares. With exactly `k` old `qs1` shares: **not detected** |
| Mixes shares from two different splits | Random set id in every share; a mismatch is rejected |
| Supplies duplicate shares, too few shares, or `x = 0` | `combine_rejects_duplicates`, `combine_rejects_too_few`, `combine_rejects_zero_index` |
| A wrong share set gets past the checks above | The AMD tag (`qs2`, `qs3`; CRC-32 for `qs1`), split together with the secret, is checked after combining, then (`qs3`) every share's token |
| Measures timing of `split` / `combine` | Branch-free, table-free GF(2⁸) `add`/`mul` on secret data (best effort, not proven) |
| Reads shell history or the process list | The secret is never a command-line argument: stdin or a file only |

What `combine` checks, in order, before it writes a single byte:

```mermaid
flowchart TD
    in["each input line or file"] --> form{"starts with qs3-, qs2- or qs1-?"}
    form -- yes --> hex["decode hex"]
    form -- no --> wd["look up words<br/>(case, 4-letter prefixes)"]
    hex --> crc{"share CRC-32 ok?"}
    wd --> crc
    crc -- no --> rej(["reject: exit 1"])
    crc -- yes --> set{"same set id and k<br/>as the others?"}
    set -- no --> rej
    set -- yes --> cnt{"at least k shares, distinct x,<br/>no x = 0, equal lengths,<br/>one format?"}
    cnt -- no --> rej
    cnt -- yes --> fit{"shares after the first k<br/>fit the first k?"}
    fit -- no --> odd(["reject, and name the odd share out<br/>if k + 2 or more were given: exit 1"])
    fit -- yes --> lag["Lagrange interpolation at x = 0"]
    lag --> tag{"AMD tag ok?<br/>(qs1: CRC-32 tag)"}
    tag -- no --> rej
    tag -- yes --> tok{"qs3: every share's token<br/>equals G(x)?"}
    tok -- no --> rej
    tok -- yes --> ok(["write the secret: exit 0"])
```

**The length of the secret is not hidden.** Every share is as long as the secret plus a fixed
overhead, and `qedshare info` prints the length. Perfect secrecy is about secrets of one length:
`k − 1` shares say nothing about *which* secret of that length was split. If the length itself is
sensitive (a short password, say), pad the secret to a fixed size before splitting.

Only the secret bytes, the random coefficients and the share payloads are secret. Share indices,
`k`, `n`, the set id and the checksums are public (a share's token is as secret as its payload), so `inv` (applied only to share indices) does not
need to be constant-time (it is anyway).

### Forged shares

A shareholder can change their own share without ever seeing the secret: reconstruction is
linear, so they can compute what their change does to the rebuilt bytes. With the old `qs1`
format, whose tag is CRC-32 (affine), they can also fix up every checksum and make `combine`
return a secret of their choice. They can also hand in a share under a different index.
[`scripts/forge-share.py`](scripts/forge-share.py) and
[`scripts/cancel-attack.py`](scripts/cancel-attack.py) do this, and CI runs them against the
real binary on every push:

| Shares given to `combine` | `qs3` (current) | `qs2` (v0.6.0) | `qs1` (old) |
|---------------------------|-----------------|----------------|-------------|
| `k + 1`, at least `k` of them genuine | refused: "at least one of them is wrong or forged" | same | same |
| `k + 2` or more, at least `k` genuine | refused, and the forged share is named as the odd one out | same | same |
| exactly `k`, only one of them honest | refused: "integrity check failed", except with probability ≤ `(D + 2) / 2¹²⁸`¹ | refused, except with probability ≤ `(D + 2) / 2¹²⁸` | the forged secret is returned |
| exactly `k`, the forgers' shares and the indices they hand in cover at most `k − 1` indices | refused, except with probability ≤ `(D + 2) / 2¹²⁸`¹ | refused, except with probability ≤ `(D + 2) / 2¹²⁸` | the forged secret is returned |
| exactly `k`, two or more honest, forgers hold `k − 1` shares and use a new index (the cancel attack) | refused, except with probability ≤ `(D + 2) / 2¹²⁸`¹ | **the forgers' chosen secret is returned** | same |

¹ One theorem covers every row with exactly `k` `qs3` shares, and every other forging strategy:
`combine_detects_forgery_tok` (theorem 15 in [Guarantees](#guarantees)). For `qs3`, `D` counts
the blocks of the secret and the `k` token coefficients together.

So **bring at least one share more than the threshold** whenever you combine. The refusal with
`k + 1` is certain, not probabilistic, and holds whenever at least `k` of the given shares are
genuine. Naming the share is a hint: it is always right when exactly one share is bad, but
cheaters working together, with few genuine shares present, can make it name nothing or the wrong
share.

**How the AMD tag works.** `split` appends a random 16-byte key `x` and a tag
`t = x^(D+2) + Σ sᵢ·xⁱ` to the secret (`sᵢ` are its 16-byte blocks, read in GF(2¹²⁸)), and splits
`E = s ‖ x ‖ t`. Whatever shares are given, the rebuilt bytes are `a·E + Δ`: every byte times the
same `a`, plus an offset. Here `a` is a sum with one term per honest share, and `a` and `Δ` do not
depend on `x`. `amd_detect` proves that, when `a ≠ 0` and the change is not the identity, at most
`D + 2` of the 2¹²⁸ keys make the changed bytes pass the check. `D` is the number of blocks
rounded up to an odd number with `gcd(D + 1, 255) = 1`; the gcd condition handles `a ≠ 1`. For a
1 MiB secret the bound is about 2⁻¹¹²; for a 32-byte secret about 2⁻¹²⁶. This is the construction
of Cramer, Dodis, Fehr, Padró and Wichs (EUROCRYPT 2008), adapted to the `a ≠ 1` case.

- With one honest share, `a` is that share's single term, which is never `0`.
- When the forgers know or use at most `k − 1` indices, `a = 1` (the textbook case).
- `combine_detects_forgery_whp` proves both cases end to end, counting over every key and every
  choice of split randomness, for every forging strategy, with any number of shares given in any
  order (`combine_perm`: the order of the shares never changes what `combine` returns).
- **The gap in `qs2`.** Forgers who hold `k − 1` shares know everything about the split except
  the secret itself. With two honest shares in the set, they can pick a new index for their own
  share so that the honest terms cancel: `a = 0`. The rebuilt bytes then no longer depend on the
  secret at all, and the forgers make them a valid tagged encoding of a secret of their choice. No
  tag inside the secret can catch this. [`scripts/cancel-attack.py`](scripts/cancel-attack.py)
  does it; the tests check that it still beats `qs2`.
- **Share tokens (`qs3`) close it, proven.** `split` also draws a random polynomial `G` of degree `k − 1`
  over GF(2¹²⁸), shares its `k` coefficients with the secret (inside the AMD tag), and gives share
  `i` the token `G(i)` (16 bytes, not interpolated). `combine` rebuilds `G` and checks every given
  share's token. Forgers with `k − 1` shares see `k − 1` values of `G`, so its value at any other
  index is uniform to them: when the honest terms cancel, the honest shares' tokens do not fit the
  forgers' `G`, and a share under a new index needs a token they cannot predict.
  `combine_detects_forgery_tok` proves the `(D + 2) / 2¹²⁸` bound for **every** forging strategy,
  with no case condition, and `perfect_secrecy_tok` proves that the tokens of `k − 1` shares
  reveal nothing about the secret. CI also runs the cancel attack against `qs3` and checks that it
  is refused.

<details>
<summary><b>Why not Feldman verifiable secret sharing?</b></summary>

Feldman VSS publishes `g^{aⱼ}` for every polynomial coefficient in a prime-order group, so each
shareholder can check their share. It was the original plan, and it was dropped:

- It needs a new cryptographic primitive (a prime-order group: big modular exponentiation or an
  elliptic curve), which is out of scope here and would be the riskiest code in the project.
- Its coefficients live in `ℤ_q`, not GF(2⁸), so the core and most proofs would be redone.
- `g^s` is public, so anyone with one share can brute-force a low-entropy secret such as a
  password. Perfect secrecy would no longer hold.
- It protects shareholders from a cheating *dealer*. In qedshare, the dealer is you, running
  `split` on your own machine.

The consistency check above handles cheating shareholders with only GF(2⁸) arithmetic, and keeps
perfect secrecy. With exactly `k` shares, the AMD tag and the share tokens above refuse every
forgery with overwhelming probability, again with only binary field arithmetic and without
weakening perfect secrecy (the key `x` and the token polynomial are split with the secret).

</details>

**Out of scope:** with exactly `k` shares, the gap above in old `qs2` shares and forged old `qs1`
shares; a compromised OS, RNG,
compiler or machine; the secret staying in memory or swap after exit; physical side channels.

## Share format

### Hex (`qs3`, and the older `qs2` and `qs1`)

```
qs3-<setid>-<k>-<x>-<payload>-<token>-<checksum>   e.g. qs3-7447effe-02-01-e89bd773…-217f6fd2…-01df83ab
```

| Field | Meaning |
|-------|---------|
| `qs3` | Format tag and version |
| `setid` | 4 random bytes, the same for all shares of one split |
| `k` | Threshold (1 byte) |
| `x` | Share index, `1…255`, never `0` (1 byte) |
| `payload` | `f(x)` for each byte of `secret ‖ G ‖ key ‖ tag` (`G`: the `k` token coefficients, 16 bytes each; the AMD key and tag, 16 bytes each) |
| `token` | `G(x)`, 16 bytes |
| `checksum` | CRC-32 over `0x03 ‖ setid ‖ k ‖ x ‖ payload ‖ token`; detects corruption of this share |

Every field is lowercase hex; decoding also accepts uppercase. `n` is not stored (combining does
not need it). `split` always writes `qs3`. `combine` still reads `qs2` shares (no token field;
payload `secret ‖ key ‖ tag`, checksum over `0x02 ‖ setid ‖ k ‖ x ‖ payload`) and `qs1` shares
(payload `secret ‖ CRC-32(secret)`, checksum with no version byte), and refuses a set that mixes
formats.

### Words (version 3, and the older versions 2 and 1)

```
bytes = version(1) ‖ setid(4) ‖ k(1) ‖ x(1) ‖ len(1) ‖ payload(len) ‖ token(16) ‖ crc32(4)
words = bytes as 11-bit groups (most significant bit first, last group padded with zero bits),
        each group written as words[group], separated by single spaces
```

| Field | Meaning |
|-------|---------|
| `version` | `0x03` for `qs3` shares, `0x02` for `qs2`, `0x01` for `qs1` |
| `setid`, `k`, `x`, `payload`, `token` | As in the hex form (`token` only in version 3) |
| `len` | Payload length in bytes (`≤ 255`, hence secrets `≤ 223 − 16k` bytes, `≤ 223` for version 2, `≤ 251` for version 1); needed because two byte lengths can fill the same number of words |
| `crc32` | CRC-32 over all bytes before it |

Decoding accepts any whitespace, any case and 4-letter abbreviations, then checks, in order: every
word is known, the version, the length, that the words are exactly the canonical encoding (right
word count, zero padding bits), and the checksum.

### Format stability

The `qs3` format is frozen. From v0.18.0 on, the project promises:

1. **Every later version of qedshare reads `qs3` shares**, hex and words (version 3), written
   by any release since v0.7.0, the first one that wrote `qs3`.
2. **A `qs3` share keeps its meaning.** The fields, the checksum, the arithmetic (GF(2⁸) with
   `0x11B`, the GF(2¹²⁸) tower, the AMD tag, the share tokens) and the BIP-39 word list stay as
   described above, so the same shares always rebuild the same secret.
3. **A change to what `split` writes gets a new format tag** (`qs4`, word version 4). `qs3`
   shares are still read after that, and a set that mixes formats is still refused.

Three fixed sets of shares in [`Tests/Cli.lean`](Tests/Cli.lean) ("Frozen `qs3` vectors") hold
the project to this: `split` must write exactly those strings from fixed inputs, and `combine`
must rebuild the secret from them, in CI on every push. v0.7.0 itself was checked both ways
against v0.17.0.

What the promise does not cover:

- It is a promise by the project, not a theorem, and qedshare is still not audited.
- `qs1` and `qs2` shares are read today, but they are weaker against forged shares
  ([Forged shares](#forged-shares)). If you hold any, combine them and split the secret again.
- The command line (options, messages, exit codes) and the Lean API can still change before 1.0.

Every release keeps its binaries on the
[releases page](https://github.com/KhaledSaeed18/qedshare/releases), so you can also keep the
version that wrote your shares next to them.

## Design

```mermaid
flowchart LR
    subgraph CORE["QedShare/: pure core (no IO, no Mathlib)"]
        direction TB
        F["Field<br/>GF(2⁸), GF(2¹²⁸) tower"] --> P["Poly<br/>Horner, Lagrange"] --> S["Shamir<br/>split, combine, secrecy"] --> E["Encoding<br/>CRC-32, AMD tag, hex, words"]
    end
    subgraph SHELL["QedShareCli/: IO shell"]
        direction TB
        C["args, files,<br/>stdin/stdout, RNG"] --> X(["qedshare<br/>executable"])
    end
    subgraph SIDE["separate packages"]
        direction TB
        PR["proofs/ (Mathlib)<br/>combine_split,<br/>perfect_secrecy_card,<br/>amd_detect, end to end,<br/>axiom audit"]
        D["docbuild/ (doc-gen4)<br/>API docs → GitHub Pages"]
    end
    CORE --> SHELL
    OS[("OS: stdin, files,<br/>/dev/urandom")] <--> SHELL
    CORE -. "imported by" .-> SIDE
    T["Tests/<br/>lake test"] -.-> CORE
```

- **Pure core, thin IO shell.** `QedShare/` has no `IO`. Randomness is an *argument* to `split`,
  so theorems can quantify over every possible random choice. Only `QedShareCli/` reads files,
  stdin and the OS RNG. Layers import one way only: `Field → Poly → Shamir → Encoding → QedShareCli`.
- **Consistency instead of commitments.** Extra shares are checked against the polynomial
  rebuilt from the first `k`, with Lagrange interpolation at each extra share's index
  (`interpolateAt`), and compared without stopping at the first difference (`sameBytes`).
- **AMD tag over a tower field.** GF(2¹²⁸) is built as four quadratic extensions
  `K[y]/(y² + y + c)` over GF(2⁸), with a Karatsuba multiply, so it reuses the constant-time byte
  multiply and needs no new primitive. That each step is a field follows from `y² + y + c` having
  no root, which is proved from `trace(c) = 1` (checked by `decide`). `D` is chosen odd with
  `gcd(D + 1, 255) = 1` so that the textbook AMD argument also covers relabelled shares.
- **Spec next to implementation.** The constant-time multiply sits next to a readable textbook
  version (`mulSpec`), with a theorem that they agree on all 65,536 inputs.
- **Fast paths proved equal to the spec (`@[csimp]`).** The definitions the proofs talk about are
  written for clarity (lists, plain recursion), which would make large inputs slow or overflow the
  stack. Where that matters (`interpolateShares`, hex `encode`/`decode`, the share parser's
  `splitDash`, the AMD tag's `blocks`), a loop or array version sits next to it with a theorem `spec = fast` marked
  `@[csimp]`, so the compiler runs the fast version and every theorem still holds for it.
- **A memory-light `split`, proved equal to the spec.** `makeShares` takes the random bytes as a
  list and builds every share before encoding any, which needed over 1 GB for a 1 MiB secret
  with threshold 20. The executable calls `makeSharesBytes`, which reads each coefficient straight
  from the byte array while evaluating and encodes one share at a time. `makeSharesBytes_eq`
  proves it returns exactly what `makeShares` returns, for every input.
- **A memory-light `combine`, proved equal to the spec.** `recoverSecret` works on lists (24
  bytes of memory per byte): the text of each share becomes lists of characters, each payload
  and the rebuilt bytes are `List GF256`. For a 1 MiB secret that was about 35 MB per share.
  The executable calls `recoverSecretBytes`, which never holds anything as long as the secret in
  a list:
  - `decodePacked` reads a hex share from its UTF-8 bytes. It does not repeat the reader step by
    step. It reads a candidate record and a checksum from the positions the format gives,
    writes them back as bytes, and uses the candidate only if the input is exactly those bytes,
    with whitespace before and after. Then the input is the share text of that record with that
    checksum, and a theorem about the proven reader says what it does with such text: it
    returns the record if the checksum is the record's, and the checksum error otherwise.
  - `decodeAscii` reads any other ASCII text (a share that is cut short, has a character that
    is not a hex digit, or is in upper case; text that is no share at all). It follows the
    proven reader step by step: trim, hex or words, length, count the `-`, cut at them, decode
    the fields. Every field is hex-decoded from the bytes; a field other than the payload that
    is too long to be valid is not decoded at all. The proof (`decodeAscii_eq`) is about one
    loop that reads hex digits and a few facts about cutting lists.
  - `decodeUtf8` reads text with characters outside ASCII. No share has one, so in hex text
    each is replaced by `~` on the bytes and the result goes to `decodeAscii`: the proven
    reader returns the same for both texts (`decodeChars_map`), because `~` is not a hex
    digit, not `-`, not whitespace and not in a tag. Text that is not hex is too long for a
    word share unless it is short once trimmed, and then the proven reader itself reads the
    trimmed part (`decodeUtf8_eq`). So only short text ever becomes a list.
  - `combineBytes` interpolates into a byte array and compares byte arrays without stopping at
    the first difference; `untagBytes` checks the tag of every format on the array (for `qs3`
    and `qs2` the AMD tag, block by block).

  `recoverSecretBytes_eq` proves the result is exactly `recoverSecret`'s, for every input: the
  same secret, as a byte array, or the same error (with `decodePacked_eq`, `combineBytes_eq`,
  `untagBytes_eq`, `oddOneOutPacked_eq`). `verify`, `info` and `convert` read shares the same
  way (`verifyPacked_decodeAll`, `describeSharesBytes_eq`, `convertSharesBytes_eq`). The proven
  core still works on lists, so no core theorem changed.

  The executable reads one file at a time and keeps only the share read from it, not its text.
  Stdin and regular files are cut into lines as they are read, so the input is never held as a
  whole; shares are decoded from their bytes (`decodeBytes_eq`), without building a string. A
  file is looked at line by line first, to see whether it is one share or one share per line,
  and then read line by line again. Only a word share wrapped over several lines, and input
  that can be read just once (a pipe given as a file), are read as a whole. The cutter is
  proven to return the numbered non-blank lines of the whole text for any way the input
  arrives in chunks (`cutLines_eq`), and the ranges used on a file held as a whole are proven
  to be cut at the same line feeds (`lineRanges_eq`). Whether a line looks like a hex share is
  read from its bytes by a function proven to say what the specification says
  (`looksHexFast_eq`). The loop that reads the chunks, and the code that puts these pieces
  together to choose between "one share per file" and "one share per line", are part of the IO
  shell and are tested.
- **`GF256` is its own type** wrapping `UInt8`, so byte arithmetic (`+` mod 256) can never be used
  by mistake where field arithmetic (XOR) was meant.
- **Mathlib only in `proofs/`.** Building or using the CLI never downloads Mathlib. `proofs/`
  states theorems about the root package's definitions and never redefines them.
- **`mul_assoc`.** A direct `bv_decide` (24 input bits) timed out. The proof splits `a` into its 8
  bits, uses linearity of multiplication over XOR, and proves the single-bit case with `bv_decide`.
- **Word list facts by sorting.** "All 2048 words distinct" and "all 4-letter prefixes distinct"
  are checked as "the list is strictly increasing" under a numeric code, which is linear instead
  of quadratic, and then turned into the general statements by a short proof.

<details>
<summary><b>Repository layout</b></summary>

```
QedShare/            pure core (no IO, no Mathlib)
  Field/             GF256 type, constant-time multiply, inverse, field laws, GF(2¹²⁸) tower
  Poly/              polynomials as coefficient lists, Horner eval, Lagrange, vanishing polynomial
  Shamir/            parameters, split, combine, perfect secrecy
  Encoding/          CRC-32, secret tag, AMD tag, share tokens, hex, qs1/qs2/qs3 format, word list, bit packing, word shares
QedShareCli/         IO shell: argument parsing, files, stdin/stdout, OS randomness
Tests/               known-answer, round-trip and negative tests (`lake test`)
proofs/              separate package with Mathlib: combine_split, perfect_secrecy_card, amd_detect,
                     combine_detects_forgery_whp, combine_perm, axiom audit
docbuild/            separate package that runs doc-gen4 for the API docs
scripts/             forge-share.py, cancel-attack.py: the forged-share attacks from the threat model (used by CI)
.github/workflows/   CI (build, tests, end-to-end, proofs) and API docs deployment
```

</details>

## Building

| Command | What it does |
|---------|--------------|
| `lake build --wfail` | Library and CLI; every warning (including `sorry`) is an error |
| `lake exe qedshare --help` | Run the CLI |
| `lake test` | 501 known-answer, round-trip, negative and forgery tests |
| `cd proofs && lake exe cache get && lake build --wfail` | Mathlib proofs and the axiom audit (slow the first time) |
| `cd docbuild && lake build QedShare:docs QedShareCli:docs` | API docs into `docbuild/.lake/build/doc` |

The Lean version is pinned in [`lean-toolchain`](lean-toolchain) (the same in the root, `proofs/`
and `docbuild/`). On every push and pull request, CI:

1. checks that the version is the same in `lakefile.toml`, `Version.lean` and `CHANGELOG.md`;
2. builds the root package with `--wfail` and runs the tests, on Linux and on macOS;
3. checks the word list against the official BIP-39 SHA-256;
4. runs an end-to-end script against the real binary, on both systems: hex and word round
   trips, mixed forms, files with several shares, `convert` both ways, `verify`, `info`,
   `combine -o`, owner-only files that are never overwritten, the 1 MiB limit, rejection of too
   few, damaged, mistyped and binary input, and the forged share (a forged or relabelled `qs3`
   share refused with exactly `k`, refused with `k + 1`, named with `k + 2`), and the cancel
   attack refused by the share tokens. Every refusal must exit with code 1 and write nothing to
   stdout, and bad usage must exit with code 2;
5. builds `proofs/`, including the axiom audit.

A push to `main` that changes the sources or `docbuild/` also rebuilds the API docs and publishes
them to GitHub Pages.

Publishing a release starts [`release.yml`](.github/workflows/release.yml): it builds the tag
with `--wfail`, runs the tests and a round trip with the new binary, and attaches one archive
each for `x86_64-linux`, `aarch64-linux` and `aarch64-macos` to the release, with its SHA-256
file and a build provenance attestation (`gh attestation verify`).

## Prior work

Shamir's scheme has already been formalized in Lean + Mathlib, as math about an abstract field
(for example [wkshum/SecretSharingScheme](https://github.com/wkshum/SecretSharingScheme) and
[vocdoni/masked-shamir-shares-lean](https://github.com/vocdoni/masked-shamir-shares-lean)).
qedshare is not another formalization of the math. It is a **verified implementation you can
actually run**: byte-level GF(2⁸) arithmetic with a constant-time multiply proven equal to the
textbook one, concrete share formats, and a CLI. The theorems are about the exact code that the
executable runs.

## Contributing, security, changelog

- [CONTRIBUTING.md](CONTRIBUTING.md): how to build, the proof rules, and commit style.
- [SECURITY.md](SECURITY.md): report vulnerabilities privately through GitHub's
  **Report a vulnerability** button, not in a public issue.
- [CHANGELOG.md](CHANGELOG.md): what changed in each release.
- [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md): how we treat each other in issues and pull requests.
- [ACCESSIBILITY.md](ACCESSIBILITY.md): what works with assistive technology, known limits, and
  how to report a barrier.
- Issues use templates (bug, proof or claim problem, feature, accessibility); pull requests have a
  checklist.

## License

[Apache License 2.0](LICENSE), the same license as Lean core and Mathlib.

The word list is the [BIP-39 English word list](https://github.com/bitcoin/bips/blob/master/bip-0039/english.txt)
by Marek Palatinus, Pavol Rusnak, Aaron Voisine and Sean Bowe, used under the MIT License; the
full notice is in [`QedShare/Encoding/Wordlist.lean`](QedShare/Encoding/Wordlist.lean).
