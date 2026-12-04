import QedShareCli.Pipeline

/-!
# Cutting a stream into lines

`stdinShareRanges` and `fileShareRanges` (in `Pipeline`) cut a text that is held as a whole. For
megabyte shares that means holding every share on stdin, or in a file, at once.

`LineCut` cuts a stream of chunks into the same lines, one at a time: the numbered non-blank
lines, without the line feeds, and without a byte order mark at the start of the first line.
`cutLines` runs it over a list of chunks. `cutLines_eq` (in `LineSpec`) proves that it returns
the lines of the joined text, however the text is cut into chunks.
-/

namespace QedShare.Cli

/-- The state between chunks: the bytes of the line that is not finished yet, and its number
(counting from 1). -/
structure LineCut where
  /-- The start of the current line. -/
  buf : ByteArray := .empty
  /-- The number of the current line. -/
  lineNo : Nat := 1

/-- A finished line: without a byte order mark if it is the first line. -/
def LineCut.line (n : Nat) (bytes : ByteArray) : ByteArray :=
  if n == 1 && bomSize bytes != 0 then bytes.extract (bomSize bytes) bytes.size else bytes

/-- Loop for `LineCut.feed`: `p` is the byte looked at, `start` where the current line begins
in this chunk. -/
def LineCut.feedLoop (chunk : ByteArray) :
    Nat → Nat → Nat → LineCut → Array (Nat × ByteArray) → LineCut × Array (Nat × ByteArray)
  | 0, _, start, st, out => ({ st with buf := st.buf ++ chunk.extract start chunk.size }, out)
  | n + 1, p, start, st, out =>
    if p ≥ chunk.size then ({ st with buf := st.buf ++ chunk.extract start chunk.size }, out)
    else if chunk.get! p == 10 then
      feedLoop chunk n (p + 1) (p + 1) { buf := .empty, lineNo := st.lineNo + 1 }
        (out.push (st.lineNo, LineCut.line st.lineNo (st.buf ++ chunk.extract start p)))
    else feedLoop chunk n (p + 1) start st out

/-- Add a chunk: the lines it finishes (number and bytes, without the line feed), and the new
state. -/
def LineCut.feed (st : LineCut) (chunk : ByteArray) : LineCut × Array (Nat × ByteArray) :=
  LineCut.feedLoop chunk (chunk.size + 1) 0 0 st #[]

/-- The last line, after the last chunk (it has no line feed after it). -/
def LineCut.finish (st : LineCut) : Nat × ByteArray := (st.lineNo, LineCut.line st.lineNo st.buf)

/-- `true` if the bytes are empty or only whitespace. -/
def isBlankBytes (bs : ByteArray) : Bool := skipWs bs bs.size 0 == bs.size

/-- The numbered non-blank lines of the text made of the chunks. -/
def cutLines (chunks : List ByteArray) : List (Nat × ByteArray) :=
  let (st, out) := chunks.foldl (fun (acc : LineCut × Array (Nat × ByteArray)) chunk =>
    let (st, lines) := acc.1.feed chunk
    (st, acc.2 ++ lines)) (({} : LineCut), #[])
  (out.push st.finish).toList.filter fun (_, l) => !isBlankBytes l

end QedShare.Cli
