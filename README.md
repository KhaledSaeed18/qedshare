# lean-shamir

> Working name — final name to be decided (see `docs/05-roadmap.md`, Phase 0).

A **formally verified Shamir's Secret Sharing tool**, written in [Lean 4](https://lean-lang.org).

Split a secret (a password-manager master key, an SSH key, a wallet seed) into `n` shares so that
**any `k` shares rebuild it** and **any `k − 1` shares reveal nothing at all** — and have the
important guarantees checked by Lean's kernel as theorems, not just by tests.

> **Status:** 🚧 Planning. Nothing here is usable yet. Do not use for real secrets.

---

## Why

Shamir's Secret Sharing is simple math, but implementations break in small, dangerous ways:
handing out the share at `x = 0` (which *is* the secret), accepting duplicate shares, mixing shares
from different splits, or leaking secret bytes through timing in table-based field arithmetic.

This project's goal is a small, usable CLI where those failure modes are **proven impossible**.

## Planned guarantees

| # | Guarantee | Status |
|---|-----------|--------|
| 1 | GF(2⁸) arithmetic satisfies the field laws | ⏳ planned |
| 2 | Constant-time multiply ≡ textbook multiply, for every input | ⏳ planned |
| 3 | `split` never emits a share at `x = 0` | ⏳ planned |
| 4 | Any `k` distinct shares from one split reconstruct the exact secret | ⏳ planned |
| 5 | Any `k − 1` shares are equally consistent with every possible secret (perfect secrecy) | ⏳ planned |
| 6 | Share encoding round-trips (`decode ∘ encode = id`) | ⏳ planned |

Full list and proof strategy: [`docs/03-theorems.md`](docs/03-theorems.md).

## Planned usage

```sh
# split a secret into 5 shares, any 3 can rebuild it
lean-shamir split --threshold 3 --shares 5 < secret.txt

# rebuild from any 3 shares
lean-shamir combine share-1.txt share-3.txt share-5.txt > secret.txt
```

## Documentation

| Doc | Contents |
|-----|----------|
| [`docs/00-overview.md`](docs/00-overview.md) | Goals, non-goals, scope |
| [`docs/01-background.md`](docs/01-background.md) | Shamir + GF(2⁸) explained simply |
| [`docs/02-architecture.md`](docs/02-architecture.md) | Module layout and layering |
| [`docs/03-theorems.md`](docs/03-theorems.md) | What gets proven and how |
| [`docs/04-threat-model.md`](docs/04-threat-model.md) | Trusted base, assumptions, out-of-scope attacks |
| [`docs/05-roadmap.md`](docs/05-roadmap.md) | Phased plan with checklists |
| [`docs/06-share-format.md`](docs/06-share-format.md) | Draft on-disk/text share format |
| [`docs/decisions/`](docs/decisions/) | Architecture decision records |
| [`docs/references.md`](docs/references.md) | Papers, specs, prior art |

## Building (once scaffolded)

```sh
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh   # installs elan
lake build
lake exe lean-shamir --help
```

## License

To be decided (MIT or Apache-2.0) — see roadmap Phase 0.
