/-!
# Command-line arguments

Parsing is pure and total. There is deliberately **no** option that takes the secret itself:
the secret comes from stdin or a file, never from `argv`, which would leak into shell history and
the process list ([README: Threat model](https://github.com/KhaledSaeed18/qedshare#threat-model)).
-/

namespace QedShare.Cli

/-- How shares are written: `qs1-…` hex, or BIP-39 words. -/
inductive ShareForm where
  | hex
  | words
  deriving Repr, BEq, DecidableEq

/-- What the user asked for. -/
inductive Command where
  /-- Split a secret: threshold, share count, optional input file, optional output directory,
  and the form of the shares. -/
  | split (k n : Nat) (input : Option String) (outDir : Option String) (form : ShareForm)
  /-- Combine shares from files (or from stdin when the list is empty). -/
  | combine (files : List String)
  /-- Rewrite shares (from files, or stdin when the list is empty) in the given form. -/
  | convert (form : ShareForm) (files : List String)
  | help
  | version
  deriving Repr, BEq

/-- Options collected while parsing `split`. -/
structure SplitOpts where
  k : Option Nat := none
  n : Option Nat := none
  input : Option String := none
  outDir : Option String := none
  words : Bool := false

/-- Parse the options of `split`. -/
def parseSplitOpts (opts : SplitOpts) : List String → Except String SplitOpts
  | [] => .ok opts
  | flag :: rest =>
    match flag, rest with
    | "--threshold", v :: rest' | "-k", v :: rest' =>
      match v.toNat? with
      | some k => parseSplitOpts { opts with k := some k } rest'
      | none => .error s!"--threshold expects a number, got '{v}'"
    | "--shares", v :: rest' | "-n", v :: rest' =>
      match v.toNat? with
      | some n => parseSplitOpts { opts with n := some n } rest'
      | none => .error s!"--shares expects a number, got '{v}'"
    | "--in", v :: rest' => parseSplitOpts { opts with input := some v } rest'
    | "--out-dir", v :: rest' => parseSplitOpts { opts with outDir := some v } rest'
    | "--words", rest' => parseSplitOpts { opts with words := true } rest'
    | f, _ => .error s!"unknown or incomplete option '{f}' for split"

/-- Parse the full argument list. -/
def parseArgs : List String → Except String Command
  | [] => .ok .help
  | ["--help"] | ["-h"] | ["help"] => .ok .help
  | ["--version"] | ["-V"] => .ok .version
  | "split" :: rest => do
    if rest.contains "--help" || rest.contains "-h" then return .help
    let o ← parseSplitOpts {} rest
    match o.k, o.n with
    | some k, some n => .ok (.split k n o.input o.outDir (if o.words then .words else .hex))
    | _, _ => .error "split needs --threshold <k> and --shares <n>"
  | "combine" :: files =>
    if files.contains "--help" || files.contains "-h" then .ok .help else .ok (.combine files)
  | "convert" :: rest =>
    if rest.contains "--help" || rest.contains "-h" then .ok .help
    else
      let files := rest.filter (fun a => a != "--words" && a != "--hex")
      match rest.contains "--words", rest.contains "--hex" with
      | true, false => .ok (.convert .words files)
      | false, true => .ok (.convert .hex files)
      | _, _ => .error "convert needs exactly one of --words or --hex"
  | cmd :: _ => .error s!"unknown command '{cmd}'"

end QedShare.Cli
