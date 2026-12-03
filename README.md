# qedshare

[![CI](https://github.com/KhaledSaeed18/qedshare/actions/workflows/ci.yml/badge.svg)](https://github.com/KhaledSaeed18/qedshare/actions/workflows/ci.yml)
[![API docs](https://github.com/KhaledSaeed18/qedshare/actions/workflows/docs.yml/badge.svg)](https://khaledsaeed18.github.io/qedshare/)

*Pronounced "Q-E-D share". Q.E.D. is how a proof ends.*

A **formally verified Shamir's Secret Sharing tool**, written in [Lean 4](https://lean-lang.org).

Split a secret (a password-manager master key, an SSH key, a wallet seed) into `n` shares so that
**any `k` shares rebuild it** and **any `k − 1` shares reveal nothing at all** — and have the
important guarantees checked by Lean's kernel as theorems, not just by tests.

> **Status:** 🚧 Early development. The CLI works and all the guarantees below are proven (no
> `sorry`; CI fails on any). It has not been audited. Do not use for real secrets yet.

---

## Why

Shamir's Secret Sharing is simple math, but implementations break in small, dangerous ways:
handing out the share at `x = 0` (which *is* the secret), forcing the top random coefficient to be
nonzero, accepting duplicate shares, mixing shares from different splits, or leaking secret bytes
through timing in table-based field arithmetic.

This project's goal is a small, usable CLI where the logical failure modes are **proven
impossible**. Timing is handled with branch-free, table-free arithmetic: best effort, not proven.

### How this differs from existing Lean work

Shamir's scheme has already been formalized in Lean + Mathlib, as math about an abstract field
(see [`docs/references.md`](docs/references.md)). `qedshare` is not another formalization of the
math. It is a **verified implementation you can actually run**: byte-level GF(2⁸) arithmetic with
a constant-time multiply proven equal to the textbook one, a concrete share format, and a CLI.
The theorems are about the exact code that the executable runs.

## Guarantees

| # | Guarantee | Status |
|---|-----------|--------|
| 1 | GF(2⁸) arithmetic satisfies the field laws | ✅ proven |
| 2 | Constant-time multiply ≡ textbook multiply, for every input | ✅ proven |
| 3 | `split` never emits a share at `x = 0`, and all indices are distinct | ✅ proven |
| 4 | Any `k` or more distinct shares from one split reconstruct the exact secret | ✅ proven (with Mathlib's Lagrange interpolation) |
| 5 | Any `k − 1` shares are equally consistent with every possible secret (perfect secrecy) | ✅ proven (bijection and counting forms) |
| 6 | Invalid parameters, duplicate shares, too few shares and `x = 0` are rejected | ✅ proven |
| 7 | Share encoding round-trips (`decode ∘ encode = id`) | ✅ proven |

Full list and proof strategy: [`docs/03-theorems.md`](docs/03-theorems.md). Every headline theorem
is checked by an axiom audit ([`proofs/QedShareProofs/Axioms.lean`](proofs/QedShareProofs/Axioms.lean))
that fails the build on `sorry` or any axiom outside the trusted base.

What "proven" does **not** cover: the CLI glue (argument parsing, files, stdin/stdout; tested, not
proven), the OS random number generator, the Lean compiler and runtime, and timing side channels (the arithmetic is branch-free and table-free, but constant time is not
proven). See [`docs/04-threat-model.md`](docs/04-threat-model.md).

## Usage

```sh
# Split a secret into 5 shares; any 3 rebuild it. Shares are printed one per line.
qedshare split --threshold 3 --shares 5 < secret.txt > shares.txt

# ...or write share-1.txt … share-5.txt (owner read/write only) into a directory.
qedshare split -k 3 -n 5 --in secret.txt --out-dir shares/

# Rebuild from any 3 shares (files, or one share per line on stdin).
qedshare combine shares/share-1.txt shares/share-3.txt shares/share-5.txt > secret.txt
```

A share looks like `qs1-6385dd25-03-01-c94e2656…-1a2b3c4d`
([format](docs/06-share-format.md)). The secret is never accepted as a command-line argument.
`combine` refuses too few shares, duplicates, shares from different splits and damaged shares,
and checks a CRC-32 tag over the secret after rebuilding it.

## Documentation

| Doc | Contents |
|-----|----------|
| [`docs/00-overview.md`](docs/00-overview.md) | Goals, non-goals, scope |
| [`docs/01-background.md`](docs/01-background.md) | Shamir + GF(2⁸) explained simply |
| [`docs/02-architecture.md`](docs/02-architecture.md) | Module layout and layering |
| [`docs/03-theorems.md`](docs/03-theorems.md) | What gets proven and how |
| [API docs](https://khaledsaeed18.github.io/qedshare/) | Every definition and theorem in the root package, with doc comments and source links (doc-gen4) |
| [`docs/04-threat-model.md`](docs/04-threat-model.md) | Trusted base, assumptions, out-of-scope attacks |
| [`docs/05-roadmap.md`](docs/05-roadmap.md) | Phased plan with checklists |
| [`docs/06-share-format.md`](docs/06-share-format.md) | Share text format `qs1` (implemented, round trip proven) |
| [`docs/07-development.md`](docs/07-development.md) | Toolchain install, build, CI, proofs and release commands |
| [`docs/decisions/`](docs/decisions/) | Architecture decision records |
| [`docs/references.md`](docs/references.md) | Papers, specs, prior art |

## Building

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y --default-toolchain none   # installs elan
lake build
lake exe qedshare --help
lake test                                          # unit tests
cd proofs && lake exe cache get && lake build      # Mathlib proofs + axiom audit (slow first time)
```

Details: [`docs/07-development.md`](docs/07-development.md).

## License

[Apache License 2.0](LICENSE), the same license as Lean core and Mathlib.
