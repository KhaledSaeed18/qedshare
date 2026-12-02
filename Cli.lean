import Cli.Args
import Cli.Pipeline
import Cli.Main

/-!
# Cli

The IO shell of `qedshare`: argument parsing, files, stdin/stdout and OS randomness.
Only this library may perform `IO` (see `docs/02-architecture.md`).
-/
