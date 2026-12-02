# ADR 0003 — Project name: `qedshare`

- Status: Accepted
- Date: 2026-12-03

## Context
`lean-shamir` was only a working name. We need one short, memorable name to use as the GitHub repo,
the CLI command, the Lake package and the share-format tag. It must not clash with existing tools,
especially with other secret-sharing tools.

## Decision
The project is called **`qedshare`**. *Q.E.D.* ("which was to be demonstrated") is the traditional
ending of a proof, and *share* is what the tool makes. Together they say "secret shares with proofs".

| Thing | Value |
|-------|-------|
| GitHub repo | `github.com/KhaledSaeed18/qedshare` |
| Lake package | `qedshare` |
| Library root module / namespace | `QedShare` (`QedShare.lean`, `QedShare/…`) |
| Executable | `qedshare` |
| Share-format tag | `qs1` (format version 1) |
| Pronunciation | "Q-E-D share" |

Candidates considered: `qedsplit` (free; the fallback), `kofn` (free, but reads poorly), `verishare`
(an empty GitHub org holds it, and the name is generic), `sunder` (blocked: `freedomofpress/sunder`
is already a Shamir secret-sharing tool), `cleave`, `quorum`, `vshare` and `sharq` (taken on package
registries or crowded on GitHub).

The evidence is in [`../research/2026-12-03-name-check.md`](../research/2026-12-03-name-check.md).
`qedshare` was free on GitHub (user/org and repo search), npm, PyPI, crates.io, Homebrew, and
`.com`/`.dev`/`.org` (RDAP). Not checked: trademark registers, and Reservoir search (it is owner-scoped).

## Consequences
- ✅ A made-up word, so it is easy to find in search and has no namespace clashes.
- ✅ The name itself points to the project's selling point (proofs).
- ⚠️ Pronunciation is not obvious, so the README states it.
- ⚠️ The local folder is still called `lean-shamir/` until it is renamed by hand (see roadmap Phase 0).
