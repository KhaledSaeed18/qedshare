# Name check: qedshare, qedsplit, kofn, verishare, sunder, cleave, quorum, vshare, sharq

**Recommendation:** `qedshare`: free on every surface checked, and the name says what the project is
(Q.E.D. = "proven" + share). Main risk: people may not know how to say it ("Q-E-D share").
**Checked:** 2026-12-03 · formally verified Shamir Secret Sharing CLI in Lean 4. It ships as a GitHub
repo (`KhaledSaeed18/<name>`), a CLI command, a Reservoir package, and possibly a Homebrew formula later.

## Verdict at a glance

| Candidate | GitHub user/org | GitHub repos w/ name | npm | PyPI | crates | brew | .com / .dev | Verdict |
|-----------|-----------------|----------------------|-----|------|--------|------|-------------|---------|
| **qedshare** | free | 0 | free | free | free | free | free / free | **clear** |
| qedsplit | free | 0 | free | free | free | free | not checked | clear (fallback) |
| kofn | taken (empty user) | 45, none in this space | free | free | free | free | – / free | usable, reads poorly |
| verishare | taken (empty org `VeriShare`) | 12, unrelated | free | free | free | free | not checked | weak |
| sunder | taken | 1507 | taken | taken | taken | free | – | **blocked: `freedomofpress/sunder` is a Shamir secret-sharing tool** |
| cleave | taken | 730 (`cleave.js` ★17.8k) | taken | taken | taken | free | – | blocked |
| quorum | taken | 3242 (ConsenSys Quorum ★4.7k) | taken | taken | taken | free | – | blocked |
| vshare | free | 211 | taken | taken | free | free | – | blocked |
| sharq | taken | 521 (`plivo/sharq`) | free | taken | free | free | – | blocked |
| shamirqed | free | 0 | free | free | free | free | not checked | clear but clunky |

## qedshare

| Surface | Checked via | Result | Verdict |
|---------|-------------|--------|---------|
| GitHub user/org | `gh api users/qedshare` | 404 | free |
| GitHub repos | `gh api search/repositories?q=qedshare+in:name` | 0 results | free |
| GitHub Lean repos | `q=qedshare+language:Lean` | 0 | free |
| npm | `registry.npmjs.org/qedshare` | 404 | free |
| PyPI | `pypi.org/pypi/qedshare/json` | 404 | free |
| crates.io | `crates.io/api/v1/crates/qedshare` | 404 | free |
| Homebrew | `formulae.brew.sh/api/formula/qedshare.json` | 404 | free |
| qedshare.com | RDAP Verisign | 404 | free |
| qedshare.dev | RDAP Google Registry | 404 | free |
| qedshare.org | RDAP PIR | 404 | free |
| Reservoir | `reservoir.lean-lang.org/@KhaledSaeed18/qedshare` | 404 (site is a JS app; no search API found) | unverified, but low risk because names are scoped by owner |

**Collisions:** none found. Similar but unrelated names: `qedserver` and `qedsvm` on GitHub.
**Findability:** "qedshare" is a made-up word, so it should rank first in search quickly.
**Trademark signals:** not checked (USPTO/EUIPO). This is not legal advice.
**Risks:** pronunciation. At 8 characters the CLI command is fine, but a little long.

## Not checked

- Trademark registers (USPTO, EUIPO, WIPO): a human needs to check these if it matters.
- Reservoir search: the site is a JS app with no public search endpoint. Names there are owner-scoped
  (`@owner/pkg`), so a clash there would not block us.
- App stores, VS Code marketplace: these don't apply to this project.

## Related finding: Lean prior art on Shamir

These were found while searching. They matter for how the README describes the project:

- `wkshum/SecretSharingScheme` (Apache-2.0): Lean + Mathlib formalization of perfect secret sharing.
  It shows Shamir is an instance of the general scheme (Shum & Sung paper).
- `vocdoni/masked-shamir-shares-lean`: Lean + Mathlib proofs of Shamir correctness and privacy.
  Privacy is proved with a shift bijection (`Shamir.privacyEquiv`).
- `kingroryg/low-random-sss`: Mathlib proofs about low-randomness Shamir variants.

All three work at the level of the **math** (an abstract field, no executable tool). None of them
verifies a **usable, byte-level, constant-time implementation with an encoding and a CLI**. That
difference is what makes this project new, and the README should say it that way.

## If you take qedshare

1. Create the GitHub repo `KhaledSaeed18/qedshare` (this is the surface that matters).
2. Optional: register `qedshare.dev` if you want a docs domain later.
3. Reservoir listing happens automatically once the repo is public; no claim is needed.
