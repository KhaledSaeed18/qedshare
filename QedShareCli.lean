import QedShareCli.Args
import QedShareCli.Pipeline
import QedShareCli.Main

/-!
# QedShareCli

The IO shell of `qedshare`: argument parsing, files, stdin/stdout and OS randomness.
Only this library may perform `IO` (see the README, section "Design").
-/
