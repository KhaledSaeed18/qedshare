# Changelog

All notable changes to qedshare. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) (before 1.0, a minor bump may break things).

## [Unreleased]

## [0.4.0] - 2026-12-03

### Added
- **Word shares.** `qedshare split --words` writes each share as words from the BIP-39 English
  word list (11 bits per word), which are easier to write on paper and read aloud. Secrets up to
  251 bytes. Word shares are **not** BIP-39 mnemonics and must not be used as a wallet seed.
- `qedshare combine` detects each share's form, so hex and word shares can be mixed. Typed words
  can use any case and spacing, and the first 4 letters of a word are enough. A typo is reported by
  its position, never by echoing the word.
- `qedshare convert --words | --hex` rewrites shares in the other form, losslessly. Every share is
  fully checked, and the secret is never rebuilt.
- Proven: `Mnemonic.decode_encode` (word shares round-trip), `Bits.unpack_pack` (11-bit packing
  round-trips), and word-list facts (`size_words`, `words_injective`, `words_wellFormed`,
  `lookup_getElem`, `prefix_unique`: no two words share their first 4 letters). All are in the
  axiom audit.
- CI checks that the word list matches the official BIP-39 English list (SHA-256). The end-to-end
  test also covers word shares, mixed forms and `convert`.
- README: diagrams (how it works, theorem map, `combine`'s checks, architecture), a quick start
  with real output, and a word-share section with the format and the MIT notice of the word list.

## [0.3.0] - 2026-12-03

### Added
- API docs for the root package (doc-gen4), published to GitHub Pages:
  <https://khaledsaeed18.github.io/qedshare/>.
- `qedshare split --help` and `qedshare combine --help`; `--help` now lists short flags, examples,
  limits and exit codes.
- A 1 MiB limit on secrets (and on share length in `combine`), with a clear error message.
- README sections on the trusted base, the threat model, the share format and the design.
- `SECURITY.md` (private vulnerability reporting), `CONTRIBUTING.md`, this changelog.

### Changed
- The IO-shell library is now `QedShareCli` instead of `Cli`, so it no longer clashes with the
  `Cli` module of lean4-cli (used by doc-gen4 and Mathlib). The `qedshare` command is unchanged.
- `split` and `combine` run in linear time, with no recursion as deep as the secret. The fast versions are proved
  equal to the readable definitions and swapped in with `@[csimp]`, so every theorem still applies.
  A 1 MiB secret now splits and combines in well under a second (before: many minutes).
- Bad usage prints a one-line hint instead of the full help text.

### Fixed
- `combine` panicked on non-UTF-8 input on stdin; it now reports a clean error.
- Large secrets could overflow the stack.

## [0.2.0] - 2026-12-03

First release.

- Shamir's Secret Sharing over GF(2⁸) with a constant-time, table-free multiply.
- `qedshare split` / `qedshare combine` CLI with the `qs1` share format (CRC-32 per share, set id,
  CRC-32 tag over the secret).
- Proven: field laws, `mul_eq_mulSpec`, `split` index properties, `combine_split` (correctness),
  `perfect_secrecy` and `perfect_secrecy_card` (perfect secrecy), rejection of bad input, and the
  share encoding round trip. Axiom audit in CI.

[Unreleased]: https://github.com/KhaledSaeed18/qedshare/compare/v0.4.0...HEAD
[0.4.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/KhaledSaeed18/qedshare/releases/tag/v0.2.0
