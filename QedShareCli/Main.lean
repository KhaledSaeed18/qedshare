import QedShare
import QedShareCli.Args
import QedShareCli.Pipeline
import QedShareCli.LineCut
import QedShareCli.Fast
import QedShareCli.FastCombine
import QedShareCli.FastInfo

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
      With --out-dir, write share-<i>.txt files (owner read/write only) instead; a
      directory that does not exist yet is created for the owner only.
      Any k shares rebuild the secret; k − 1 shares reveal nothing about it.
      -k, --threshold <k>   shares needed to rebuild the secret
      -n, --shares <n>      shares to create
      --words               write shares as words (easier to copy by hand) instead of hex

  qedshare combine [-o <file>] [<share-file>...]
      Rebuild the secret from shares (from the files, or one per line on stdin) and
      write it to stdout. Hex and word shares can be mixed. Rejects too few, duplicate,
      damaged or mixed-up shares, and forged ones (see FORGED SHARES).
      -o, --out <file>      write the secret to a new file (owner read/write only)
                            instead of stdout; never overwrites

  qedshare verify [<share-file>...]
      Run every check combine runs and report whether the shares rebuild a secret,
      without writing the secret anywhere. Use it to test stored shares.

  qedshare info [<share-file>...]
      Describe each share (format, set id, index, threshold, secret length) and say
      whether there are enough of them. Nothing is combined.

  qedshare convert --words|--hex [<share-file>...]
      Rewrite shares in the other form, one per line. Each share is fully checked;
      the secret is never rebuilt.

  qedshare --help | -h
  qedshare --version | -V

SHARE FILES hold one share each (a word share may be wrapped over several lines),
or several shares, one per line. Without files, shares are read from stdin, one per
line. An argument starting with - is an option; put -- before file names like that.

FORGED SHARES: give combine k + 1 or more shares. Every given share is then checked
against the others, so a forged one is refused whenever k of them are genuine, and
with k + 2 or more the share that does not fit is named. With exactly k shares, qs3
shares are protected by a 32-byte tag on the secret and a 16-byte token in every
share (see the README for what is proven). Older qs2 and qs1 shares are still read,
with weaker protection with exactly k shares.

WORD SHARES use the BIP-39 English word list, but they are NOT a BIP-39 wallet
mnemonic. When typing them in, case does not matter and the first 4 letters of a
word are enough.

EXAMPLES:
  qedshare split -k 3 -n 5 < secret.txt > shares.txt
  head -n 3 shares.txt | qedshare combine > secret.txt
  qedshare split -k 2 -n 3 --words --in key.bin --out-dir shares/
  qedshare combine -o key.bin shares/share-1.txt shares/share-3.txt
  qedshare verify shares/share-1.txt shares/share-2.txt shares/share-3.txt
  qedshare info shares/share-2.txt
  qedshare convert --hex shares/share-2.txt

LIMITS: 2 ≤ k ≤ n ≤ 255; secrets up to 1 MiB (for larger files, encrypt them and split the key);
        word shares up to 223 - 16k bytes (threshold k at most 13).
EXIT CODES: 0 success · 1 error (unreadable input, rejected shares) · 2 bad usage.

Status: early development, not audited. Do not use for real secrets yet.
Proofs and threat model: https://github.com/KhaledSaeed18/qedshare"

/-- Read `stream` to its end, or until more than `limit` bytes were read. In that case the
result is longer than `limit` and the rest is left unread, so an oversized input is refused
without first being loaded into memory. -/
partial def readUpTo (stream : IO.FS.Stream) (limit : Nat) : IO ByteArray := do
  let rec loop (acc : ByteArray) : IO ByteArray := do
    if acc.size > limit then return acc
    let chunk ← stream.read 65536
    if chunk.isEmpty then return acc else loop (acc ++ chunk)
  loop .empty

/-- Loop for `streamLines`. -/
partial def streamLinesLoop (stream : IO.FS.Stream) (onLine : Nat → ByteArray → IO Unit)
    (st : LineCut) : IO LineCut := do
  let chunk ← stream.read (1024 * 1024)
  if chunk.isEmpty then return st
  let (st, lines) := st.feed chunk
  for (n, l) in lines do onLine n l
  streamLinesLoop stream onLine st

/-- Read the stream to its end and call `onLine` with each line (its number, counting from 1,
and its bytes without the line feed), one at a time: the stream is never held as a whole. -/
def streamLines (stream : IO.FS.Stream) (onLine : Nat → ByteArray → IO Unit) : IO Unit := do
  let st ← streamLinesLoop stream onLine {}
  let (n, l) := st.finish
  onLine n l

/-- Run `act`; if it fails, say which file it was working on. (Some OS errors, such as "is a
directory", do not name the file.) -/
def withFile {α : Type} (what : String) (path : String) (act : IO α) : IO α :=
  try act catch e => throw (IO.userError s!"cannot {what} '{path}': {e}")

/-- Read the secret from the file, or from stdin, refusing one over `maxSecretBytes` before
reading the rest of it. -/
def readSecret (input : Option String) : IO ByteArray := do
  let secret ← match input with
    | some path => withFile "read" path do
        readUpTo (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read)) maxSecretBytes
    | none => readUpTo (← IO.getStdin) maxSecretBytes
  if secret.size > maxSecretBytes then
    throw (IO.userError "the secret is too large (the limit is 1 MiB). Shamir sharing is meant \
      for keys and passwords: encrypt the file and split its key instead")
  return secret

/-- Create the new file `path` for its owner only and write `content` to it.

`writeNew` fails if `path` already exists, so nothing is ever overwritten, even if the file
appears between an earlier check and this call. The access rights are narrowed while the file is
still empty, before any content is written. If writing fails, the unfinished file is removed. -/
def writePrivate (path : System.FilePath) (content : ByteArray) : IO Unit := do
  let h ← IO.FS.Handle.mk path .writeNew
  try
    IO.setAccessRights path { user := { read := true, write := true } }
    h.write content
    h.flush
  catch e =>
    try IO.FS.removeFile path catch _ => pure ()
    throw e

/-- Fail if `path` exists: `split` and `combine` never overwrite a file. -/
def refuseExisting (path : System.FilePath) : IO Unit := do
  if ← path.pathExists then
    throw (IO.userError s!"{path} already exists; refusing to overwrite")

/-- Run `split`. -/
def runSplit (k n : Nat) (input : Option String) (outDir : Option String) (form : ShareForm) :
    IO Unit := do
  let secret ← readSecret input
  let random ← IO.getRandomBytes (randomBytesNeeded k secret.size).toUSize
  let setIdBytes ← IO.getRandomBytes 4
  -- `makeSharesBytes` is `makeShares` on the same bytes (`makeSharesBytes_eq`), without turning
  -- the random bytes into lists.
  match makeSharesBytes k n secret.toList random setIdBytes.toList form with
  | .error msg => throw (IO.userError msg)
  | .ok shares =>
    match outDir with
    | none => for s in shares do IO.println s
    | some dir =>
      let dirPath := System.FilePath.mk dir
      let files := shares.zipIdx.map fun (s, i) => (dirPath / s!"share-{i + 1}.txt", s)
      -- Check every path first, so we do not start a set of shares we cannot finish.
      for (path, _) in files do refuseExisting path
      if !(← dirPath.pathExists) then
        withFile "create" dir do
          IO.FS.createDirAll dirPath
          -- A directory we create is for the owner only; one that exists is left as it is.
          IO.setAccessRights dirPath { user := { read := true, write := true, execution := true } }
      let written ← IO.mkRef (#[] : Array System.FilePath)
      try
        for (path, s) in files do
          writePrivate path (s ++ "\n").toUTF8
          written.modify (·.push path)
      catch e =>
        -- Never leave part of a set behind: remove the shares already written.
        for path in ← written.get do
          try IO.FS.removeFile path catch _ => pure ()
        throw e
      IO.eprintln s!"wrote {shares.length} shares to {dir}"

/-- A file larger than this holds more than one share (the longest share has `maxShareChars`
characters), so it is read line by line instead of as a whole. -/
def streamFileBytes : Nat := maxShareChars + 65536

/-- Read the shares from the files (one share each, or one per line), or one per non-blank line
of stdin, and read each of them with `read` (given its label and the UTF-8 bytes of its text).
Only what `read` returns is kept, not the text: each file is read before the next one is opened,
and stdin, or a large file with one hex share per line, is read one line at a time.

The result is `read` applied to every labelled share, in the order and with the labels of
`stdinShares` and `fileShares`: what the `…Bytes` functions of `FastCombine` and `FastInfo` take
apart the same way. -/
def readSharesWith {α : Type} (files : List String)
    (read : String → (bs : ByteArray) → bs.IsValidUTF8 → α) : IO (List (String × α)) := do
  let out ← IO.mkRef (#[] : Array (String × α))
  -- Read each non-blank line of the stream as one share.
  let perLine (stream : IO.FS.Stream) (label : Nat → String) (notText : IO.Error) : IO Unit :=
    streamLines stream fun n line => do
      if !isBlankBytes line then
        if h : line.IsValidUTF8 then
          out.modify (·.push (label n, read (label n) line h))
        else throw notText
  if files.isEmpty then
    perLine (← IO.getStdin) (fun n => s!"stdin line {n}")
      (IO.userError "stdin is not text: give the shares as lines of text, one per line")
  else
    for f in files do
      let path := System.FilePath.mk f
      let notText := IO.userError s!"{f} is not a text file, so it does not hold a share"
      -- A large regular file is looked at line by line first: if it has several lines and all
      -- look like hex shares, each line is a share (as in `fileShareRanges`).
      let large ← try
          let md ← path.metadata
          pure (md.type == .file && md.byteSize.toNat > streamFileBytes)
        catch _ => pure false
      let mut lines := 0
      let mut allHex := true
      let mut isText := true
      if large then
        let seen ← IO.mkRef (0, true, true)
        withFile "read" f do
          streamLines (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read)) fun _ line => do
            if !isBlankBytes line then
              seen.modify fun (count, hex, text) =>
                (count + 1, hex && looksHexBytes line, text && line.validateUTF8)
        (lines, allHex, isText) := (← seen.get)
        if !isText then throw notText
      if large && lines ≥ 2 && allHex then
        withFile "read" f do
          perLine (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read))
            (fun n => s!"{f} line {n}") notText
      else
        let bs ← withFile "read" f (IO.FS.readBinFile path)
        if !bs.validateUTF8 then throw notText
        -- `decodeBytes` succeeds exactly when `decodeShare` does (`decodeBytes_eq`).
        let isShare (label : String) (a b : Nat) : Bool :=
          let slice := bs.extract a b
          if h : slice.IsValidUTF8 then (decodeBytes label slice h).2.toBool else false
        for (label, a, b) in fileShareRanges isShare f bs do
          let slice := if a == 0 && b == bs.size then bs else bs.extract a b
          if h : slice.IsValidUTF8 then
            out.modify (·.push (label, read label slice h))
          else throw notText
  return (← out.get).toList

/-- Run `combine`. -/
def runCombine (files : List String) (out : Option String) : IO Unit := do
  -- Before reading anything: an output file that exists is a mistake in the command.
  if let some path := out then refuseExisting (System.FilePath.mk path)
  -- `decodeBytes` is `decodePacked` on the text with those bytes (`decodeBytes_eq`), and
  -- `recoverPacked` on the shares read by `decodePacked` is `recoverSecretBytes`, which is
  -- `recoverSecret` (`recoverSecretBytes_eq`), computed on byte arrays instead of lists.
  match recoverPacked (← readSharesWith files fun l bs h => (decodeBytes l bs h).2) with
  | .error msg => throw (IO.userError msg)
  | .ok bytes =>
    match out with
    | none =>
      let stdout ← IO.getStdout
      stdout.write bytes
      stdout.flush
    | some path =>
      withFile "write" path (writePrivate (System.FilePath.mk path) bytes)
      IO.eprintln s!"wrote the secret ({bytes.size} bytes) to {path}"

/-- Run `convert`. -/
def runConvert (form : ShareForm) (files : List String) : IO Unit := do
  -- `convertDecoded` on the shares converted one by one is `convertSharesBytes`, which is
  -- `convertShares` (`convertSharesBytes_eq`), with each share as its UTF-8 bytes.
  let converted ← readSharesWith files fun l bs h => convertPacked form l (decodeBytes l bs h).2
  match convertDecoded (converted.map (·.2)) with
  | .error msg => throw (IO.userError msg)
  | .ok shares =>
    let stdout ← IO.getStdout
    for s in shares do
      stdout.write s
      stdout.putStr "\n"
    stdout.flush

/-- Run `verify`. -/
def runVerify (files : List String) : IO Unit := do
  -- `verifyPacked` on the shares read by `decodePacked` is `verifyShares`
  -- (`verifyPacked_decodeAll`).
  match verifyPacked (← readSharesWith files fun l bs h => (decodeBytes l bs h).2) with
  | .error msg => throw (IO.userError msg)
  | .ok msg => IO.println msg

/-- Run `info`. Every share is described, also when some cannot be read; that case is still an
error (exit code 1). -/
def runInfo (files : List String) : IO Unit := do
  -- `describeDecoded` on the shares read by `infoOfText` is `describeSharesBytes`, which is
  -- `describeShares` (`describeSharesBytes_eq`).
  match describeDecoded (← readSharesWith files infoOfBytes) with
  | .error msg => throw (IO.userError msg)
  | .ok (lines, allRead) =>
    for l in lines do IO.println l
    if !allRead then throw (IO.userError "not every share could be read")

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
      | .combine files out => runCombine files out
      | .convert form files => runConvert form files
      | .verify files => runVerify files
      | .info files => runInfo files
      | _ => pure ()
      return 0
    catch e =>
      IO.eprintln s!"qedshare: error: {e}"
      return 1
