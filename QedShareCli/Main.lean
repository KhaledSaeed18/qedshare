import QedShare
import QedShareCli.Args
import QedShareCli.Pipeline

/-!
# Command-line entry point

The IO shell: read the secret or the shares, fetch OS randomness for `split`, and write output.
All the logic lives in the pure `QedShareCli.Pipeline` and the verified core.
-/

open QedShare QedShare.Cli

/-- Usage text printed by `qedshare --help`. -/
def usage : String :=
  "qedshare — formally verified Shamir's Secret Sharing (GF(2⁸))

USAGE:
  qedshare split -k <k> -n <n> [--words] [--in <file>] [--out-dir <dir>]
      Read the secret from stdin (or --in <file>) and print n shares, one per line.
      With --out-dir, write share-<i>.txt files (owner read/write only) instead.
      Any k shares rebuild the secret; k − 1 shares reveal nothing about it.
      -k, --threshold <k>   shares needed to rebuild the secret
      -n, --shares <n>      shares to create
      --words               write shares as words (easier to copy by hand) instead of hex

  qedshare combine [<share-file>...]
      Rebuild the secret from shares (from the files, or one per line on stdin) and
      write it to stdout. Hex and word shares can be mixed. Rejects too few, duplicate,
      damaged or mixed-up shares, and forged ones (see FORGED SHARES).

  qedshare convert --words|--hex [<share-file>...]
      Rewrite shares in the other form, one per line. Each share is fully checked;
      the secret is never rebuilt.

  qedshare --help | -h
  qedshare --version | -V

FORGED SHARES: give combine k + 1 or more shares. Every given share is then checked
against the others, so a forged one is refused whenever k of them are genuine, and
with k + 2 or more the share that does not fit is named. With exactly k shares, the
32-byte tag in every qs2 share catches most forgeries but not all: shareholders who
hold k - 1 shares can beat it when two or more honest shares are present. Old qs1
shares are still read, but with exactly k of them a forgery is not detected.

WORD SHARES use the BIP-39 English word list, but they are NOT a BIP-39 wallet
mnemonic. When typing them in, case does not matter and the first 4 letters of a
word are enough.

EXAMPLES:
  qedshare split -k 3 -n 5 < secret.txt > shares.txt
  head -n 3 shares.txt | qedshare combine > secret.txt
  qedshare split -k 2 -n 3 --words --in key.bin --out-dir shares/
  qedshare combine shares/share-1.txt shares/share-3.txt > key.bin
  qedshare convert --hex shares/share-2.txt

LIMITS: 2 ≤ k ≤ n ≤ 255; secrets up to 1 MiB (for larger files, encrypt them and split the key);
        word shares up to 223-byte secrets.
EXIT CODES: 0 success · 1 error (unreadable input, rejected shares) · 2 bad usage.

Status: early development, not audited. Do not use for real secrets yet.
Proofs and threat model: https://github.com/KhaledSaeed18/qedshare"

/-- Read all of stdin as bytes. -/
partial def readStdinBytes : IO ByteArray := do
  let stdin ← IO.getStdin
  let rec loop (acc : ByteArray) : IO ByteArray := do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then return acc else loop (acc ++ chunk)
  loop .empty

/-- Run `split`. -/
def runSplit (k n : Nat) (input : Option String) (outDir : Option String) (form : ShareForm) :
    IO Unit := do
  let secret ← match input with
    | some path => IO.FS.readBinFile path
    | none => readStdinBytes
  let random ← IO.getRandomBytes (randomBytesNeeded k secret.size).toUSize
  let setIdBytes ← IO.getRandomBytes 4
  match makeShares k n secret.toList random.toList setIdBytes.toList form with
  | .error msg => throw (IO.userError msg)
  | .ok shares =>
    match outDir with
    | none => for s in shares do IO.println s
    | some dir =>
      IO.FS.createDirAll dir
      let files := shares.zipIdx.map fun (s, i) => (System.FilePath.mk dir / s!"share-{i + 1}.txt", s)
      -- Check every path first, so we never leave a partial set of shares behind.
      for (path, _) in files do
        if ← path.pathExists then
          throw (IO.userError s!"{path} already exists; refusing to overwrite")
      for (path, s) in files do
        IO.FS.writeFile path (s ++ "\n")
        IO.setAccessRights path { user := { read := true, write := true } }
      IO.eprintln s!"wrote {shares.length} shares to {dir}"

/-- Read labelled share strings: from the files, or one per non-blank line of stdin. -/
def readShares (files : List String) : IO (List (String × String)) :=
  if files.isEmpty then do
    let some text := String.fromUTF8? (← readStdinBytes)
      | throw (IO.userError "stdin is not text: give the shares as lines of text, one per line")
    let lines := (text.splitOn "\n").zipIdx.filter (fun (l, _) => !(trimWs l).isEmpty)
    pure (lines.map fun (l, i) => (s!"stdin line {i + 1}", l))
  else
    files.mapM fun f => do return (f, ← IO.FS.readFile (System.FilePath.mk f))

/-- Run `combine`. -/
def runCombine (files : List String) : IO Unit := do
  match recoverSecret (← readShares files) with
  | .error msg => throw (IO.userError msg)
  | .ok secret =>
    let out ← IO.getStdout
    out.write (ByteArray.mk secret.toArray)
    out.flush

/-- Run `convert`. -/
def runConvert (form : ShareForm) (files : List String) : IO Unit := do
  match convertShares form (← readShares files) with
  | .error msg => throw (IO.userError msg)
  | .ok shares => for s in shares do IO.println s

/-- Entry point of the `qedshare` command-line tool. Returns the process exit code:
`0` success, `1` runtime error, `2` bad usage. -/
def main (args : List String) : IO UInt32 := do
  match parseArgs args with
  | .error msg =>
    IO.eprintln s!"qedshare: {msg}\nRun 'qedshare --help' for usage."
    return 2
  | .ok .help =>
    IO.println usage
    return 0
  | .ok .version =>
    IO.println s!"qedshare {version}"
    return 0
  | .ok cmd =>
    try
      match cmd with
      | .split k n input outDir form => runSplit k n input outDir form
      | .combine files => runCombine files
      | .convert form files => runConvert form files
      | _ => pure ()
      return 0
    catch e =>
      IO.eprintln s!"qedshare: error: {e}"
      return 1
