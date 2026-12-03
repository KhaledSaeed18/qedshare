# Security policy

qedshare is in early development and **has not been audited**. Please do not use it for real
secrets yet.

## Reporting a vulnerability

Please report security problems **privately**, not in a public issue:

1. Go to the repository's **Security** tab.
2. Click **Report a vulnerability** (GitHub private vulnerability reporting).

Useful details: the version or commit, what you did (commands, inputs; never a real secret), what
happened, and what you expected. You will get a reply as soon as possible; fixes are released as a
new version and credited unless you prefer otherwise.

## Supported versions

Only the latest release and `main` get security fixes.

## What counts

The intended guarantees and their limits are in the README: see
[Guarantees](README.md#guarantees), [What you have to trust](README.md#what-you-have-to-trust)
and [Threat model](README.md#threat-model). Especially relevant:

- a way for `k − 1` shares to reveal anything about the secret, or for `k` valid shares to rebuild
  a wrong secret without an error;
- a forged or changed share that `combine` accepts when it is given `k + 1` or more shares, at
  least `k` of them genuine;
- a forged `qs3` share (or several) accepted with exactly `k` shares more often than the proven
  `(D + 2) / 2¹²⁸` (`combine_detects_forgery_tok`), or a `qs3` token that reveals anything about
  the secret;
- a forged `qs2` share accepted with exactly `k` shares in a case the README says the AMD tag
  covers (only one honest share, or forgers using only indices they hold), more often than the
  proven `(D + 2) / 2¹²⁸`;
- a mismatch between a proven theorem and what the compiled `qedshare` binary actually does;
- secret bytes appearing in error messages, logs or files other than the requested output;
- a flaw in the axiom audit that would let an unproven claim pass the build.

Known limits that are **not** vulnerabilities (they are documented): with *exactly* `k` old
`qs2` shares, forgers who hold `k − 1` shares and hand in a share under a new index next to two
or more honest shares (`qs3` closes this), and any forgery of old `qs1` shares (with `k + 1` or
more shares, `combine` refuses both;
see [Forged shares](README.md#forged-shares)); timing side channels beyond the branch-free,
table-free arithmetic; a compromised OS or RNG; and the secret staying in memory after the process
exits.
