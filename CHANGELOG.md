# Changelog

All notable changes to qedshare. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions follow
[Semantic Versioning](https://semver.org/) (before 1.0, a minor bump may break things).

## [Unreleased]

### Changed
- README, "Word shares": a note on splitting a wallet seed (split the phrase, rebuild it with
  `combine`, enter it in the wallet), and how that differs from a SLIP-39 backup.

## [0.18.1] - 2026-12-05

Documentation and audit only: no change to the tool, the format or the proofs.

### Changed
- README: the format stability promise starts with v0.18.0, the first release with the frozen
  vectors (it said v0.17.0). "Highlights" names the frozen format and the release binaries;
  "Building" describes the release workflow. The API docs home page links to the promise.
- Axiom audit: `Poly.interpolateAt_of_degree_lt`, named in README row 20, has its own line.

## [0.18.0] - 2026-12-04

### Added
- Format stability promise (README, "Format stability"): the `qs3` format is frozen. Every
  later version reads `qs3` shares, hex and words, written by any release since v0.7.0, and a
  change to what `split` writes gets a new format tag.
- Frozen `qs3` vectors in `Tests/Cli.lean` (17 tests): `split` must write exactly these shares
  from fixed inputs and `combine` must rebuild the secret from them.

## [0.17.0] - 2026-12-04

### Added
- `Shamir.combine_eraseIdx_ok_iff` and `Cli.oddOneOut_names_bad` (in `proofs/`, in the axiom
  audit): with exactly one bad share among `k + 2` or more shares of one split, leaving out one
  share makes `combine` accept exactly when that share is the bad one, so the share that
  `qedshare combine` names as the odd one out is the bad one. Until now this was only tested.
  With two or more bad shares it stays a hint.
- Release binaries: a workflow builds `qedshare` from the release tag for Linux (x86_64,
  aarch64) and macOS (Apple Silicon) and attaches the archives to the GitHub release, each
  with a SHA-256 file and a build provenance attestation.

## [0.16.0] - 2026-12-04

### Added
- `Cli.looksHexFast_eq`: the function that says from the bytes of a line whether it looks like
  a hex share returns what `looksHex` returns on the trimmed text. It replaces `looksHexBytes`,
  which was only tested. `fileShares` now states that test with `looksHex` itself.

### Changed
- `convert` of shares on stdin, or in something that can be read only once, keeps the shares it
  read as packed records and prints them one by one at the end, not the text to print: 41 MB
  for 20 shares of a 1 MiB secret, down from 56 MB.

### Known limits
These come with the design and are not planned to change:
- Input that can be read only once has to be kept until every share is checked. For shares on
  stdin that is about 1.4 MB per share of a 1 MiB secret for `convert`, as for `combine`. A
  pipe given as a file name is held as a whole, because whether it is one share or one share
  per line is only known at its end: 103 MB for 20 such shares, against 41 MB on stdin.
- If a file changes between the two passes of `convert` and a share in it no longer converts,
  the shares before it have already been printed when the error is reported.
- The loop that reads the input in chunks, and the code that chooses between one share per
  file and one share per line, are IO code: tested, not proven.

## [0.15.0] - 2026-12-04

### Changed
- **`convert` no longer holds its output for shares in files.** It reads the files twice: once
  to check that every share converts, once to print each converted share as it is made. For 20
  shares of a 1 MiB secret it went from 56 MB to 14 MB (and takes twice as long). Nothing is
  printed if a share is refused, as before.
- **Every regular file is read line by line**, whatever is in it. A file with lines that are
  not shares among megabyte shares went from 94 MB to 18 MB; a file of a million blank lines
  from 82 MB to 10 MB.
- The bytes kept for a long line get room for a whole share at once. `combine` of 20 shares of
  a 1 MiB secret on stdin or in one file went from 51 MB to 41 MB.

### Known limits
- `convert` of shares on stdin, or in something that can be read only once, holds its output
  until every share is read: about 2.3 MB per share of a 1 MiB secret.
- If a file changes between the two passes of `convert` and a share in it no longer converts,
  the shares before it have already been printed when the error is reported.
- A word share wrapped over several lines, and a file that is not a regular file, are read as a
  whole. That costs memory only for a file with a very large number of lines.
- The loop that reads the input in chunks, and the choice between one share per file and one
  share per line, are tested, not proven.

## [0.14.0] - 2026-12-04

### Added
- `Cli.decodeUtf8_eq`: a reader for share text with characters outside ASCII that works on the
  bytes returns exactly what `decodeShare` returns. In hex text each such character is replaced
  by `~`, which `decodeShare` does not see (`Cli.decodeChars_map`).
- `Cli.cutLines_eq`: the cutter that turns a stream of chunks into lines returns the numbered
  non-blank lines of the whole text, wherever the chunks end. `Cli.lineRanges_eq`: the ranges
  used on a file held as a whole are cut at the same line feeds.

### Changed
- **Every share text is read from its bytes.** Text with several long fields, or with a
  character outside ASCII, went to the list-based reader (about 100 MB for 2 MB of text, up to
  170 MB). It now takes 10 to 30 MB. `decodeAscii` counts the `-`, checks where they are, and
  hex-decodes every field from the bytes.
- The text of a hex share is made once, at its final size. `convert` of one share of a 1 MiB
  secret went from 19 MB to 12 MB, of 20 shares from 71 MB to 56 MB; `combine` of 20 such
  shares from 54 MB to 40 MB, `info` of 30 from 24 MB to 15 MB.

### Known limits
- `convert` holds its output until every share is read, so that nothing is printed if one of
  them is refused: about 2.3 MB per share of a 1 MiB secret.
- A large file that is not one share per line (lines that are not hex shares among them, or a
  million blank lines) is held as a whole and cut with a list of its lines: 94 MB for a 38 MB
  file.
- The loop that reads the input in chunks, and the choice between one share per file and one
  share per line, are tested, not proven.

## [0.13.0] - 2026-12-04

### Added
- `Cli.decodeAscii_eq`: a reader for any ASCII share text that works on the bytes returns
  exactly what `decodeShare` returns (the record, or the same error), and `looksHex`'s answer.
  `Cli.decodeBytes_eq`: the reader the executable calls, on UTF-8 bytes, is `decodePackedForm`
  on the text with those bytes. Both are in the axiom audit.

### Changed
- **A share that is cut short, has a character that is not a hex digit, or is written in upper
  case is read from its bytes**, like a well-formed one: about 100 MB → 9 to 19 MB for a share
  of a 1 MiB secret. So is megabytes of text that is no share at all.
- **Stdin and large files with one share per line are read line by line**, so the input is never
  held as a whole. 20 shares of a 1 MiB secret: on stdin 101 MB → 53 MB, in one file 88 MB →
  53 MB (as separate files: 54 MB).
- Shares are decoded from their bytes without building a string: `combine` with 2 shares of a
  1 MiB secret 33 MB → 24 MB, 30 shares 65 MB → 55 MB; `info` on 30 shares 33 MB → 24 MB.
- `convert` keeps only its output per share, not the share it read.
- A large file that mixes hex shares with other lines no longer needs over 1 GB to be cut into
  shares (115 MB for 19 shares of a 1 MiB secret and one other line).

### Known limits
- Share text with a character outside ASCII, or with two fields longer than 16 kB, is read by
  the list-based reader (about 100 MB for 2 MB of such text). `split` never writes either.
- `convert` holds its output until every share is read, so that nothing is printed if one of
  them is refused: about 3.5 MB per share of a 1 MiB secret.
- How stdin or a file is cut into shares is tested, not proven.

## [0.12.0] - 2026-12-04

### Added
- `Cli.describeSharesBytes_eq`, `Cli.convertSharesBytes_eq`, `Cli.verifyPacked_decodeAll`:
  `info`, `convert` and `verify` on byte arrays return exactly what the list-based functions
  return. `Cli.decodePackedForm_eq` extends `Cli.decodePacked_eq` with whether the share is in
  the hex form. All are in the axiom audit.
- `Cli.decodeShare_encodeCharsCrc`: share text with any checksum field is read as its record if
  the checksum is the record's, and refused with the checksum error otherwise.

### Changed
- **`info` and `convert` no longer build lists as long as the secret.** For 30 shares of a 1 MiB
  secret `info` went from 887 MB to 33 MB; `convert` of one such share from 106 MB to 23 MB.
- **A share with a wrong checksum is reported from its bytes**, not through the list-based
  reader: 168 MB → 20 MB for a 1 MiB secret. Whitespace before a hex share is handled the same
  way.
- **`combine`, `verify` and `info` read one file at a time** and keep only the share read from
  it. For a 1 MiB secret: 20 shares 86 MB → 49 MB, 30 shares 107 MB → 65 MB (2 shares: 33 MB).
- Several shares in one file, or on stdin, are cut into lines by byte positions instead of being
  copied out line by line, and the input is no longer turned into a string and back. 20 shares
  of a 1 MiB secret: one file 101 MB → 88 MB, stdin 157 MB → 101 MB.
- The tag checks of the old `qs1` and `qs2` formats run on the byte array (`Cli.untagBytes_eq`
  covers all three formats).

### Known limits
- A hex share that is cut short, contains a character that is not a hex digit, or is written in
  upper case is still read by the list-based reader: about 100 MB for a share of a 1 MiB
  secret.
- Shares in one file or on stdin: the whole input is held while it is read (about 4.5 MB per
  share of a 1 MiB secret, against 1.2 MB with one file per share). `convert` holds the input
  and the output of every share.
- Cutting a file or stdin into lines is tested against the plain version, not proven.

## [0.11.0] - 2026-12-04

### Added
- `Cli.decodePacked_eq`, `Cli.combineBytes_eq`, `Cli.untagBytes_eq`, `Cli.oddOneOutPacked_eq`:
  the byte-array steps of `combine` below each return exactly what the list-based step returns.
  `Cli.recoverSecretBytes_eq` now covers a path with no list as long as the secret: its result
  is `recoverSecret`'s, as a byte array, or the same error. All are in the axiom audit.
- `Cli.isBlank_eq`: the blank-line test used when a share file is cut into lines says what the
  list-based one said.

### Changed
- **`combine` and `verify` need far less memory again.** A hex share is read from its bytes
  instead of lists of characters, the secret is rebuilt into a byte array, and the `qs3` tag is
  checked on that array. For a 1 MiB secret: 2 shares 21 MB, 20 shares 86 MB (v0.10.0: 217 MB,
  v0.9.0: 714 MB), 30 shares 107 MB (267 MB, 1047 MB). It is also about twice as fast with
  exactly `k` shares.
- Naming the odd share out no longer falls back to the list-based path (64 MB → 10 MB for a
  200 kB secret with 5 shares).

### Known limits
- A damaged or unusual hex share (checksum mismatch, upper-case hex, leading whitespace) and
  word shares are still read by the list-based reader. For a damaged share of a 1 MiB secret
  that takes about 170 MB before the error is reported.

## [0.10.0] - 2026-12-04

### Added
- `Cli.recoverSecretBytes_eq`: the memory-light `combine` path below returns exactly what the
  proven `recoverSecret` returns, for every input (the same secret, or the same error).
  `Cli.verifySharesBytes_eq` says the same for `verify`. Both are in the axiom audit.

### Changed
- **`combine` and `verify` need far less memory.** Each share's payload is packed into a byte
  array as soon as the share is read, instead of staying a list, and the interpolation reads the
  bytes from the arrays. A 1 MiB secret with 20 shares went from 714 MB to 217 MB, and with 30
  shares from 1047 MB to 267 MB, at the same speed. The proven core is unchanged.

## [0.9.0] - 2026-12-03

### Added
- `qedshare verify`: runs every check `combine` runs and reports whether the shares rebuild a
  secret, without writing the secret anywhere. For testing stored shares.
- `qedshare info`: describes each share (format, hex or words, set id, index, threshold, secret
  length) and says whether there are enough of them. Nothing is combined; a share that cannot be
  read is reported and the rest are still described.
- `combine -o <file>` / `--out <file>`: writes the secret to a new file for the owner only,
  instead of stdout. Never overwrites, and a rejected set of shares leaves no file behind.
- A share file may hold several shares, one per line (what `split` prints), so
  `qedshare combine shares.txt` works. A word share wrapped over several lines in its own file is
  still one share. Errors name the line (`shares.txt line 2: checksum mismatch`).
- `--` ends the options, for file names that start with `-`.
- `combine_perm` (proofs/): `combine` does not depend on the order of the shares. If it returns
  a result for a list of shares, it returns the same result for every reordering, although its
  definition checks the shares after the first `k` against the first `k`.
- `combine_detects_forgery_tok_any_order` and `combine_detects_forgery_whp_any_order` (proofs/):
  the forgery bounds for exactly `k` shares (and more) hold wherever the forged shares stand among
  the honest ones. Before, both theorems were stated with the honest shares first.
- `Cli.makeSharesBytes_eq`: the memory-light `split` path below returns exactly what the proven
  `makeShares` returns, for every input.
- CI runs the build, the tests and the end-to-end script on macOS as well as Linux, and checks
  that the version is the same in `lakefile.toml`, `Version.lean` and `CHANGELOG.md`.
- The axiom audit also covers the remaining theorems the README names (`GF256.add_comm`,
  `add_assoc`, `Wordlist.size_words`, `words_injective`, `words_wellFormed`, …) and the six
  `@[csimp]` theorems that put the fast paths into the compiled code.

### Changed
- **Bad usage is now exit code 2 in more cases** (it was exit code 1, or silently accepted):
  a threshold or share count out of range, an unknown option for `combine` or `convert` (it used
  to be read as a file name), an option given twice (the last one used to win), and a count that
  is not plain decimal digits (`1_0` used to be read as 10).
- `split --out-dir` creates a missing directory for the owner only (`rwx------`). An existing
  directory is left as it is.
- **`split` needs far less memory.** The random bytes stay in a byte array instead of lists, and
  shares are built and encoded one at a time. A 1 MiB secret with `k = 20`, `n = 30` went from
  1.3 GB to 300 MB at the same speed; large thresholds that needed many GB now fit in about 1 GB.
  `combine` is unchanged (about 35 MB per share for a 1 MiB secret).
- The secret is read with a limit: `split` stops reading just past 1 MiB instead of loading a
  file of any size into memory before refusing it.

### Fixed
- Files written by `split --out-dir` were created with the default access rights and narrowed to
  the owner only after the share had been written, so the share was briefly readable by others.
  The rights are now set while the file is still empty, and the file is created so that an
  existing one is never overwritten, also if it appears after the check.
- If writing a set of share files failed halfway (disk full, no permission), the files already
  written were left behind. They are now removed.
- A byte-order mark at the start of stdin or of a share file made the first share unreadable.
- A share file that is not text, or a directory given as a file, gave an error that did not name
  the file.
- README: perfect secrecy is about secrets of one length (the length is not hidden). This is now
  said in the Guarantees table and the threat model. The README also did not say that the forgery theorems
  for exactly `k` shares had the honest shares first; the new `_any_order` theorems remove that
  condition.
- The end-to-end script in CI accepted any failure as a refusal. It now requires exit code 1 and
  an empty stdout, and exit code 2 for bad usage.
- `docbuild/postprocess.py`: with an empty base path, fixing the 404 page turned `https://` into
  `https:/`.
- `scripts/forge-share.py` and `scripts/cancel-attack.py` print a usage line instead of a
  traceback when called with wrong arguments.

## [0.8.0] - 2026-12-03

### Added
- `recoverSecret_makeShares` (proofs/): the CLI round trip. Whatever `qedshare split` writes,
  `qedshare combine` on any `k` or more distinct of those strings, in any order, with any labels,
  returns exactly the secret. It covers the pure functions the executable runs
  (`makeShares`, `recoverSecret`), including share text, word splitting and the qs3 checks.
- `Cli.decodeShare_encodeRecord`: every share string `split` writes, hex or words, reads back to
  its record. `Cli.makeShares_eq` describes what `makeShares` writes.
- `Cli.recoverSecret_ok`: when `combine` returns a secret, it is exactly `combine` followed by
  the format's check on the given shares, so the forgery bounds apply to the CLI as it runs.

## [0.7.0] - 2026-12-03

### Added
- **`qs3` shares with share tokens**, which close the cancel-attack gap of `qs2`. `split` draws a random polynomial `G` of degree `k − 1` over GF(2¹²⁸), shares
  its `k` coefficients with the secret (the AMD tag covers `s ‖ G`), and gives every share a
  16-byte token `G(x)`. `combine` rebuilds `G` and checks every given share's token. The hex form
  gains a token field (`qs3-<setid>-<k>-<x>-<payload>-<token>-<checksum>`); word shares version 3
  carry the token before the CRC. Overhead: `16k + 16` bytes per share.
- `combine_detects_forgery_tok` (proofs/): with exactly `k` `qs3` shares (or any number), a
  changed result is accepted with probability at most `(D + 2) / 2¹²⁸`, for **every** forging
  strategy, with no case condition: any number of honest shares, any forged indices and tokens.
- `perfect_secrecy_tok` (proofs/): `k − 1` shares with their tokens reveal nothing about the
  secret.
- `Token.decode_encode`: a correctly tagged secret with the tokens of its own polynomial decodes.
- `scripts/cancel-attack.py` handles `qs3`; CI checks that the cancel attack is now refused, and
  the tests check that it still beats `qs2`.

### Changed
- `split` writes `qs3`. `combine` reads `qs1`, `qs2` and `qs3`, and refuses a set that mixes them.
- Word shares hold secrets of at most `223 − 16k` bytes for threshold `k`; there are no word
  shares for `k ≥ 14` (`split --words` says so and suggests hex).

## [0.6.0] - 2026-12-03

### Added
- **`qs2` shares with an AMD tag** (algebraic manipulation detection, Cramer et al. 2008). `split`
  now extends the secret `s` to `s ‖ x ‖ t` before splitting, where `x` is a random 16-byte key and
  `t = x^(D+2) + Σ sᵢ·xⁱ` over GF(2¹²⁸) (`sᵢ` the 16-byte blocks of `s`); `combine` recomputes and
  checks it. This catches forged shares even with exactly `k` shares in the cases below. Overhead:
  32 bytes per share (the CRC-32 tag was 4).
- GF(2¹²⁸) as four quadratic extensions of GF(2⁸) (`QedShare.Field.Tower`), using only the
  constant-time GF(2⁸) multiply. Proven a field with 2¹²⁸ elements (`GF2_128.isField`, via
  `trace(c) = 1` for each step), with byte scaling equal to field multiplication.
- `D` is the smallest odd number `≥ ⌈|s|/16⌉` with `gcd(D + 1, 255) = 1`: the second condition
  handles forgers who change a share's index, which multiplies the rebuilt bytes by `a ≠ 1`
  (the textbook choice of `D` fails there; a test shows it).
- Proven: `amd_detect` (a change `a·E + Δ`, `a ≠ 0`, other than the identity passes for at most
  `D + 2` of the 2¹²⁸ keys), and end to end `combine_detects_forgery_whp`: over all randomness,
  a changed result is accepted with probability at most `(D + 2) / 2¹²⁸` when only one honest
  share is given, or when the forgers' shares and the indices they hand in stay within `k − 1`
  indices. Both are in the axiom audit.
- `scripts/forge-share.py --relabel` (hand in a share under another index) and
  `scripts/cancel-attack.py` (the gap below). CI checks that forged and relabelled `qs2` shares are
  refused with exactly `k`, and that the gap still exists (so the README stays true).

### Changed
- `split` writes `qs2` hex shares and version-2 word shares. The per-share CRC-32 of `qs2` covers a
  version byte too. `combine` and `convert` still read `qs1` and version-1 word shares, and
  `combine` refuses a set that mixes the two formats.
- Word shares now hold secrets of at most **223 bytes** (was 251), because the tag is 28 bytes
  longer; a share has `⌈8·(L + 44) / 11⌉` words.
- README, `--help`, SECURITY: the guarantees with exactly `k` shares are stated precisely, and
  `k + 1` shares remain the main advice.

### Known limitation
- With exactly `k` shares, forgers who hold `k − 1` shares and hand in a share under a *new* index
  next to two or more honest shares can make the rebuilt bytes independent of the secret, and
  choose the result. No tag inside the secret can catch this. Give `combine` `k + 1` shares: that
  refusal (`combine_detects_forgery`) is certain.

## [0.5.1] - 2026-12-03

Documentation only: no change to the code, the share format or any theorem.

### Changed
- API docs site: a qedshare home page (version, commit, the main modules, and the headline
  theorems with links; the Mathlib-based ones link to their source on GitHub) replaces
  doc-gen4's default page. The build fails if a linked theorem is renamed or removed.
- Every public lemma now has a doc comment, and README references in doc comments are links.

### Fixed
- The API docs 404 page lost its styling and search for missing pages below the top level.

## [0.5.0] - 2026-12-03

### Added
- **Forged-share detection.** When `combine` gets more than `k` shares, it checks that every share
  after the first `k` lies on the polynomial rebuilt from the first `k`, and refuses otherwise.
  Proven: with `k` genuine shares present, any changed, forged or foreign share is refused
  (`combine_detects_forgery`), and genuine shares always pass (`combine_consistent_split`, so
  `combine_split` is unchanged). The comparison does not stop at the first differing byte.
- With `k + 2` or more shares, the error names the share that does not fit ("share-3.txt is the
  odd one out"). This is a hint: always right when exactly one share is bad.
- `scripts/forge-share.py`: the forged-share attack (linear reconstruction plus affine CRC-32), run
  by CI against the real binary: it passes with exactly `k` shares, is refused with `k + 1`, and
  named with `k + 2`.
- Lagrange interpolation at any point (`interpolateAt`), proven correct
  (`interpolateAt_correct`, `interpolateAt_node`).
- README: a "Forged shares" section with the `k + 1` rule and why Feldman VSS was not used.

### Changed
- The roadmap no longer plans Feldman verifiable secret sharing: it needs a new primitive (a
  prime-order group), would replace GF(2⁸), and its public `g^s` breaks perfect secrecy for
  low-entropy secrets. The threat it addresses (a cheating dealer) does not apply here.
- `combine` with extra shares does a little more work: about a third of a second per extra share
  for a 1 MiB secret.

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

[Unreleased]: https://github.com/KhaledSaeed18/qedshare/compare/v0.18.1...HEAD
[0.18.1]: https://github.com/KhaledSaeed18/qedshare/compare/v0.18.0...v0.18.1
[0.18.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.17.0...v0.18.0
[0.17.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.16.0...v0.17.0
[0.16.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.15.0...v0.16.0
[0.15.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.14.0...v0.15.0
[0.14.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.13.0...v0.14.0
[0.13.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.12.0...v0.13.0
[0.12.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.11.0...v0.12.0
[0.11.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.10.0...v0.11.0
[0.10.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.9.0...v0.10.0
[0.9.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.8.0...v0.9.0
[0.8.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.7.0...v0.8.0
[0.7.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.6.0...v0.7.0
[0.6.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.5.1...v0.6.0
[0.5.1]: https://github.com/KhaledSaeed18/qedshare/compare/v0.5.0...v0.5.1
[0.5.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.4.0...v0.5.0
[0.4.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.3.0...v0.4.0
[0.3.0]: https://github.com/KhaledSaeed18/qedshare/compare/v0.2.0...v0.3.0
[0.2.0]: https://github.com/KhaledSaeed18/qedshare/releases/tag/v0.2.0
