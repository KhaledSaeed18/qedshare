/-!
# Command-line arguments

Parsing is pure and total. There is deliberately **no** option that takes the secret itself:
the secret comes from stdin or a file, never from `argv`, which would leak into shell history and
the process list ([README: Threat model](https://github.com/KhaledSaeed18/qedshare#threat-model)).
-/

namespace QedShare.Cli

/-- How shares are written: `qs3-…` hex, or BIP-39 words. -/
inductive ShareForm where
  | hex
  | words
  deriving Repr, BEq, DecidableEq

/-- What the user asked for. -/
inductive Command where
  /-- Split a secret: threshold, share count, optional input file, optional output directory,
  and the form of the shares. -/
  | split (k n : Nat) (input : Option String) (outDir : Option String) (form : ShareForm)
  /-- Combine shares from files (or from stdin when the list is empty), writing the secret to
  `out` (or to stdout when there is none). -/
  | combine (files : List String) (out : Option String)
  /-- Rewrite shares (from files, or stdin when the list is empty) in the given form. -/
  | convert (form : ShareForm) (files : List String)
  /-- Check that shares rebuild a secret, without writing the secret anywhere. -/
  | verify (files : List String)
  /-- Describe shares (format, set id, index, threshold, secret length) without combining them. -/
  | info (files : List String)
  | help
  | version
  deriving Repr, BEq

/-- Read a count such as `3`: decimal digits only. (`String.toNat?` alone also accepts `1_0`,
which is more likely a typo than a number when it sets a threshold.) -/
def parseCount (v : String) : Option Nat :=
  if !v.isEmpty && v.all Char.isDigit then v.toNat? else none

/-- `true` for an argument that is an option rather than a file name: it starts with `-`.
(A lone `-` is left alone, as a file name.) -/
def isOption (a : String) : Bool := a.startsWith "-" && a != "-"

/-- Options collected while parsing `split`. -/
structure SplitOpts where
  k : Option Nat := none
  n : Option Nat := none
  input : Option String := none
  outDir : Option String := none
  words : Bool := false

/-- Parse the options of `split`. A repeated option is an error: silently keeping the last
`--threshold` could split a secret with a threshold the user did not mean. -/
def parseSplitOpts (opts : SplitOpts) : List String → Except String SplitOpts
  | [] => .ok opts
  | flag :: rest =>
    match flag, rest with
    | "--threshold", v :: rest' | "-k", v :: rest' =>
      match parseCount v, opts.k with
      | _, some _ => .error "--threshold was given twice"
      | some k, none => parseSplitOpts { opts with k := some k } rest'
      | none, none => .error s!"--threshold expects a number, got '{v}'"
    | "--shares", v :: rest' | "-n", v :: rest' =>
      match parseCount v, opts.n with
      | _, some _ => .error "--shares was given twice"
      | some n, none => parseSplitOpts { opts with n := some n } rest'
      | none, none => .error s!"--shares expects a number, got '{v}'"
    | "--in", v :: rest' =>
      if opts.input.isSome then .error "--in was given twice"
      else parseSplitOpts { opts with input := some v } rest'
    | "--out-dir", v :: rest' =>
      if opts.outDir.isSome then .error "--out-dir was given twice"
      else parseSplitOpts { opts with outDir := some v } rest'
    | "--words", rest' => parseSplitOpts { opts with words := true } rest'
    | f, _ => .error s!"unknown or incomplete option '{f}' for split"

/-- Options collected while parsing a command that reads share files. -/
structure FileOpts where
  /-- The share files, in the order given. -/
  files : List String := []
  out : Option String := none
  words : Bool := false
  hex : Bool := false

/-- Parse the arguments of a command that reads share files (`cmd` names it in errors).
`--out`/`-o` is accepted when `allowOut`, `--words`/`--hex` when `allowForm`. Any other argument
starting with `-` is an error rather than a file name, so a mistyped option is reported as one;
after `--` every argument is a file name. -/
def parseFileOpts (cmd : String) (allowOut allowForm : Bool) (o : FileOpts) :
    List String → Except String FileOpts
  | [] => .ok o
  | "--" :: rest => .ok { o with files := o.files ++ rest }
  | a :: rest =>
    if allowOut && (a == "--out" || a == "-o") then
      match rest with
      | [] => .error "--out expects a file name"
      | v :: rest' =>
        if o.out.isSome then .error "--out was given twice"
        else parseFileOpts cmd allowOut allowForm { o with out := some v } rest'
    else if allowForm && a == "--words" then
      parseFileOpts cmd allowOut allowForm { o with words := true } rest
    else if allowForm && a == "--hex" then
      parseFileOpts cmd allowOut allowForm { o with hex := true } rest
    else if isOption a then .error s!"unknown option '{a}' for {cmd}"
    else parseFileOpts cmd allowOut allowForm { o with files := o.files ++ [a] } rest

/-- `true` if the arguments ask for help. -/
def wantsHelp (args : List String) : Bool := args.contains "--help" || args.contains "-h"

/-- Parse the full argument list. -/
def parseArgs : List String → Except String Command
  | [] => .ok .help
  | ["--help"] | ["-h"] | ["help"] => .ok .help
  | ["--version"] | ["-V"] => .ok .version
  | "split" :: rest => do
    if wantsHelp rest then return .help
    let o ← parseSplitOpts {} rest
    match o.k, o.n with
    | some k, some n =>
      -- The same range as `Shamir.Params.mk?`, checked here so it is reported as bad usage.
      if 2 ≤ k ∧ k ≤ n ∧ n ≤ 255 then
        .ok (.split k n o.input o.outDir (if o.words then .words else .hex))
      else .error s!"need 2 ≤ threshold ≤ shares ≤ 255 (got threshold {k}, shares {n})"
    | _, _ => .error "split needs --threshold <k> and --shares <n>"
  | "combine" :: rest => do
    if wantsHelp rest then return .help
    let o ← parseFileOpts "combine" true false {} rest
    return .combine o.files o.out
  | "convert" :: rest => do
    if wantsHelp rest then return .help
    let o ← parseFileOpts "convert" false true {} rest
    match o.words, o.hex with
    | true, false => .ok (.convert .words o.files)
    | false, true => .ok (.convert .hex o.files)
    | _, _ => .error "convert needs exactly one of --words or --hex"
  | "verify" :: rest => do
    if wantsHelp rest then return .help
    return .verify (← parseFileOpts "verify" false false {} rest).files
  | "info" :: rest => do
    if wantsHelp rest then return .help
    return .info (← parseFileOpts "info" false false {} rest).files
  | cmd :: _ => .error s!"unknown command '{cmd}'"

end QedShare.Cli
