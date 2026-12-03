# ADR 0006 — Name the IO-shell library `QedShareCli`, not `Cli`

- Status: Accepted
- Date: 2026-12-03

## Context
The IO shell was a Lake library called `Cli` (folder `Cli/`, modules `Cli.Args`, `Cli.Main`, …).
Lean module names are global within a Lake workspace, and `Cli` is already the module name of
[lean4-cli](https://github.com/leanprover/lean4-cli), which both doc-gen4 and Mathlib depend on.
When building the API docs, doc-gen4's own `import Cli` resolved to our `Cli/` folder, and the
build failed with `bad import 'Cli.Basic'`. Any project that used `qedshare` together with
lean4-cli (including anything on Mathlib) would hit the same clash.

## Decision
Rename the library and its module prefix to `QedShareCli` (folder `QedShareCli/`, root
`QedShareCli.Main`). The executable is still `qedshare`, so the command line does not change.
The Lean namespace stays `QedShare.Cli`: namespaces are already prefixed with `QedShare` and do
not clash with module names.

## Consequences
- doc-gen4 can build our docs, and `qedshare` can be used next to lean4-cli and Mathlib.
- All module names in the root package now start with `QedShare` (`QedShare`, `QedShareCli`) or
  are `Tests`, so every one of them is easy to recognize as ours.
- Older notes (e.g. the Phase 0 roadmap entries) mention `Cli`; that was the name at the time.
