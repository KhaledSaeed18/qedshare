# Contributing

Thanks for your interest! qedshare is small on purpose. Its value is that the important
properties are **theorems checked by Lean**, so changes are held to that standard.

## Before you start

- Please follow the [code of conduct](CODE_OF_CONDUCT.md).

- For anything beyond a small fix, please open an issue first to agree on the approach.
- Security problems: do **not** open a public issue; see [`SECURITY.md`](SECURITY.md).

## Build and check

```sh
lake build --wfail                     # library + CLI; every warning (including sorry) is an error
lake test                              # unit, round-trip and negative tests
cd proofs && lake exe cache get && lake build --wfail   # Mathlib proofs + axiom audit
```

CI runs all of this, plus an end-to-end split/combine test, on every pull request. The pull
request template has a checklist with the rules below.

## Rules

- **No `sorry` on `main`.** `--wfail` makes it a build error.
- **Pure core, thin IO shell.** `QedShare/` has no `IO`; randomness is passed in as an argument.
  Only `QedShareCli/` touches files, stdin/stdout and the OS RNG. Layers depend one way:
  `Field → Poly → Shamir → Encoding → QedShareCli`.
- **Mathlib only in `proofs/`.** The root package never requires or imports Mathlib. `proofs/`
  states theorems about root-package definitions and never redefines them.
- **Spec next to implementation.** A fast or constant-time function sits next to a simple,
  obviously correct version, with a theorem that they agree (`@[csimp]` when the compiler should
  use the fast one).
- **No secret-dependent branches or table lookups** in arithmetic that touches secret data.
- **No secrets in error messages or logs.**
- **Headline theorems** go in the README "Guarantees" table and get an `#audit_axioms` line in
  `proofs/QedShareProofs/Axioms.lean`. Never claim a guarantee that is not proven.
- Prefer `decide` / `bv_decide` for GF(2⁸) facts; avoid `native_decide`.
- Doc-comment every public definition and theorem in plain English.

## Commits

[Conventional commits](https://www.conventionalcommits.org/): `feat:`, `fix:`, `perf:`, `proof:`,
`test:`, `docs:`, `ci:`, `chore:`, `refactor:`. Keep them small; a proof and the README update it
needs go in the same commit.

## License

By contributing you agree that your contributions are licensed under the
[Apache License 2.0](LICENSE).
