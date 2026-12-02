import QedShare

/-!
# Command-line entry point

Phase 0 stub: only `--help` and `--version` work. `split` and `combine` arrive in Phase 4.
-/

open QedShare

/-- Usage text printed by `qedshare --help`. -/
def usage : String :=
  "qedshare — formally verified Shamir's Secret Sharing (GF(2⁸))

USAGE:
  qedshare split --threshold <k> --shares <n> < secret     (not implemented yet)
  qedshare combine <share-file>...                         (not implemented yet)
  qedshare --help | -h
  qedshare --version | -V

Status: early development. Do not use for real secrets."

/-- Entry point of the `qedshare` command-line tool. Returns the process exit code. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | ["--help"] | ["-h"] =>
    IO.println usage
    return 0
  | ["--version"] | ["-V"] =>
    IO.println s!"qedshare {version}"
    return 0
  | _ =>
    IO.eprintln usage
    return 1
