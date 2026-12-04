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

/-- Loop for `streamLines`. `reserved` says that the bytes kept for the current line already
have room for a whole share. -/
partial def streamLinesLoop (stream : IO.FS.Stream) (onLine : Nat → ByteArray → IO Unit)
    (st : LineCut) (reserved : Bool) : IO LineCut := do
  -- Small chunks: a chunk full of line feeds gives one line for each of them.
  let chunk ← stream.read 65536
  if chunk.isEmpty then return st
  let (st, lines) := st.feed chunk
  for (n, l) in lines do onLine n l
  let reserved := reserved && lines.isEmpty
  if !reserved && st.buf.size ≥ 32768 then
    -- A long line: move what is kept of it into an array with room for the longest share, so
    -- that the chunks that follow are added in place. The bytes kept are the same.
    let room := ByteArray.emptyWithCapacity (maxShareChars + 2 * 65536)
    streamLinesLoop stream onLine { st with buf := room ++ st.buf } true
  else streamLinesLoop stream onLine st reserved

/-- Read the stream to its end and call `onLine` with each line (its number, counting from 1,
and its bytes without the line feed), one at a time: the stream is never held as a whole. -/
def streamLines (stream : IO.FS.Stream) (onLine : Nat → ByteArray → IO Unit) : IO Unit := do
  let st ← streamLinesLoop stream onLine {} false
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

/-- Go through the shares in the files (one share each, or one per line), or one per non-blank
line of stdin, and call `emit` with each of them (its label and the UTF-8 bytes of its text), in
the order and with the labels of `stdinShares` and `fileShares`.

The input is never held as a whole where that can be avoided: each file is read before the next
one is opened, and stdin is read one line at a time. A regular file is looked at line by line
first, and then read line by line too if that pass shows how `fileShareRanges` would cut it:

* no line that is not blank: the file reads like empty text;
* one such line: that line is the file's share;
* several, all looking like hex shares: each line is a share;
* several, not all looking like hex shares, and more text than a word share can have: the file
  as a whole is not a share (it is not hex text, because it has a line feed inside, and it is
  too long for words). So each line is a share if at least one of them reads as a share, and
  otherwise the file is one share, which is read as a whole to say what is wrong with it.

Any other file (a word share wrapped over several lines, or something that is not a regular
file) is read as a whole and cut by `fileShareRanges`. -/
def forShares (files : List String)
    (emit : String → (bs : ByteArray) → bs.IsValidUTF8 → IO Unit) : IO Unit := do
  -- Call `emit` on each non-blank line of the stream.
  let perLine (stream : IO.FS.Stream) (label : Nat → String) (notText : IO.Error) : IO Unit :=
    streamLines stream fun n line => do
      if !isBlankBytes line then
        if h : line.IsValidUTF8 then emit (label n) line h
        else throw notText
  if files.isEmpty then
    perLine (← IO.getStdin) (fun n => s!"stdin line {n}")
      (IO.userError "stdin is not text: give the shares as lines of text, one per line")
  else
    for f in files do
      let path := System.FilePath.mk f
      let notText := IO.userError s!"{f} is not a text file, so it does not hold a share"
      let lineLabel := fun (n : Nat) => s!"{f} line {n}"
      let regular ← try pure ((← path.metadata).type == .file) catch _ => pure false
      let eachLine (act : Nat → ByteArray → IO Unit) : IO Unit :=
        withFile "read" f do
          streamLines (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read)) act
      let reread (label : Nat → String) : IO Unit :=
        withFile "read" f do
          perLine (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk path .read)) label notText
      let readWhole : IO ByteArray := do
        let bs ← withFile "read" f (IO.FS.readBinFile path)
        if !bs.validateUTF8 then throw notText
        pure bs
      -- The file as `fileShareRanges` cuts it.
      let whole : IO Unit := do
        let bs ← readWhole
        -- `decodeBytes` succeeds exactly when `decodeShare` does (`decodeBytes_eq`).
        let isShare (label : String) (a b : Nat) : Bool :=
          let slice := bs.extract a b
          if h : slice.IsValidUTF8 then (decodeBytes label slice h).2.toBool else false
        -- `looksHexFast` is `looksHex` on the trimmed text (`looksHexFast_eq`).
        let isHex (a b : Nat) : Bool :=
          let slice := bs.extract a b
          if h : slice.IsValidUTF8 then looksHexFast slice h else false
        for (label, a, b) in fileShareRanges isHex isShare f bs do
          let slice := if a == 0 && b == bs.size then bs else bs.extract a b
          if h : slice.IsValidUTF8 then emit label slice h
          else throw notText
      if !regular then whole
      else
        -- First pass: the number of non-blank lines, whether all of them look like hex
        -- shares, whether all are text, and how many bytes they have without the whitespace
        -- around each.
        let seen ← IO.mkRef (0, true, true, 0)
        eachLine fun _ line => do
          if !isBlankBytes line then
            seen.modify fun (count, hex, text, bytes) =>
              (count + 1,
                hex && (if h : line.IsValidUTF8 then looksHexFast line h else false),
                text && line.validateUTF8,
                bytes + (skipWsEnd line line.size line.size - skipWs line line.size 0))
        let (lines, allHex, isText, textBytes) ← seen.get
        if !isText then throw notText
        if lines == 0 then
          if h : ByteArray.empty.IsValidUTF8 then emit f ByteArray.empty h else throw notText
        else if lines == 1 then reread fun _ => f
        else if allHex then reread lineLabel
        else if textBytes > 4 * maxWordShareChars then
          -- Does a line read as a share? (`decodeBytes` succeeds exactly when `decodeShare`
          -- does, `decodeBytes_eq`.)
          let found ← IO.mkRef false
          eachLine fun n line => do
            if !(← found.get) && !isBlankBytes line then
              if h : line.IsValidUTF8 then
                if (decodeBytes (lineLabel n) line h).2.toBool then found.set true
          if ← found.get then reread lineLabel
          else
            let bs ← readWhole
            let slice := if bomSize bs == 0 then bs else bs.extract (bomSize bs) bs.size
            if h : slice.IsValidUTF8 then emit f slice h else throw notText
        else whole

/-- Read the shares (see `forShares`) and read each of them with `read`. Only what `read`
returns is kept, not the text.

The result is `read` applied to every labelled share, in the order and with the labels of
`stdinShares` and `fileShares`: what the `…Bytes` functions of `FastCombine` and `FastInfo` take
apart the same way. -/
def readSharesWith {α : Type} (files : List String)
    (read : String → (bs : ByteArray) → bs.IsValidUTF8 → α) : IO (List (String × α)) := do
  let out ← IO.mkRef (#[] : Array (String × α))
  forShares files fun label bs h => out.modify (·.push (label, read label bs h))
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

/-- Whether every path is a regular file, which can be read a second time. -/
def allRegularFiles (files : List String) : IO Bool :=
  files.allM fun f => do
    try pure ((← (System.FilePath.mk f).metadata).type == .file) catch _ => pure false

/-- Run `convert`. Nothing is printed unless every share can be converted.

Shares in regular files are read twice: once to check that every one converts, and once more to
print each converted share as soon as it is made, so that no output is held. (If a file changes
between the two, the second pass stops with the error, after the shares before it.) Shares on
stdin, or in something that can be read only once, are kept as packed records until the last
one is read, and then printed one by one. -/
def runConvert (form : ShareForm) (files : List String) : IO Unit := do
  let stdout ← IO.getStdout
  let convert := fun (l : String) (bs : ByteArray) (h : bs.IsValidUTF8) =>
    convertPacked form l (decodeBytes l bs h).2
  if !files.isEmpty && (← allRegularFiles files) then
    -- `convertDecoded` only looks at whether each share converted, so the outputs of the first
    -- pass are dropped as they are made.
    let checked ← readSharesWith files fun l bs h => (convert l bs h).map fun _ => ByteArray.empty
    match convertDecoded (checked.map (·.2)) with
    | .error msg => throw (IO.userError msg)
    | .ok _ =>
      forShares files fun l bs h => do
        match convert l bs h with
        | .error msg => throw (IO.userError msg)
        | .ok s =>
          stdout.write s
          stdout.putStr "\n"
      stdout.flush
  else
    -- The input can be read only once, so the shares are kept: as packed records, which are
    -- half the size of the text to print. They are converted once to check that every one
    -- converts (`convertDecoded` only looks at that), and once more to print them.
    let decoded ← readSharesWith files fun l bs h => (decodeBytes l bs h).2
    match convertDecoded (decoded.map fun (l, d) =>
        (convertPacked form l d).map fun _ => ByteArray.empty) with
    | .error msg => throw (IO.userError msg)
    | .ok _ =>
      for (l, d) in decoded do
        match convertPacked form l d with
        | .error msg => throw (IO.userError msg)
        | .ok s =>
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
