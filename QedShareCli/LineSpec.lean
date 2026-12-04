import QedShareCli.LineCut
import QedShareCli.AsciiDecode

/-!
# What the line cutter returns

`LineCut` cuts a stream of chunks into lines as the chunks arrive. `linesSpec` says what the
lines of a text are, on the whole text as a list of bytes: cut at every line feed, number the
lines from 1, take the byte order mark off the first one, drop the blank ones.

`cutLines_eq` proves that `cutLines` returns exactly that for the chunks put together. So where
the chunks end does not matter (`cutLines_chunks`), and no line is lost, joined or split.
`lineRanges_eq` proves the same cut for the ranges used on a text held as a whole.
-/

namespace QedShare.Cli

/-- Split a list of bytes at every line feed. -/
def splitLF : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    if b = 10 then [] :: splitLF bs
    else match splitLF bs with
      | [] => [[b]]
      | f :: fs => (b :: f) :: fs

/-- Number lines, starting at `no`. -/
def number (no : Nat) : List (List UInt8) → List (Nat × List UInt8)
  | [] => []
  | l :: ls => (no, l) :: number (no + 1) ls

/-- A numbered line as the cutter returns it: as a byte array, without a byte order mark if it
is line 1. -/
def lineOut (x : Nat × List UInt8) : Nat × ByteArray := (x.1, LineCut.line x.1 x.2.toByteArray)

/-- **The lines of a text:** cut at every line feed, numbered from 1, the first without a byte
order mark, the blank ones dropped. -/
def linesSpec (text : List UInt8) : List (Nat × ByteArray) :=
  ((number 1 (splitLF text)).map lineOut).filter fun (_, l) => !isBlankBytes l

/-- `splitLF` always returns at least one line. -/
theorem splitLF_ne_nil (l : List UInt8) : splitLF l ≠ [] := by
  cases l with
  | nil => simp [splitLF]
  | cons b l =>
    unfold splitLF
    split
    · simp
    · split <;> simp

/-- Bytes without a line feed are one line. -/
theorem splitLF_of_not_mem (l : List UInt8) (h : 10 ∉ l) : splitLF l = [l] := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitLF, Ne.symm h.1, ih h.2]

/-- A line without a line feed, a line feed, then the rest: that line, then the rest's lines. -/
theorem splitLF_append (f rest : List UInt8) (h : 10 ∉ f) :
    splitLF (f ++ 10 :: rest) = f :: splitLF rest := by
  induction f with
  | nil => simp [splitLF]
  | cons b f ih =>
    simp only [List.mem_cons, not_or] at h
    simp [splitLF, Ne.symm h.1, ih h.2]

/-- The bytes of two arrays put together. -/
theorem toList_append (a b : ByteArray) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp

/-- What `LineCut.feedLoop` does from byte `p` of a chunk on, when the current line (the kept
bytes, then bytes `start` to `p` of the chunk) has no line feed: it returns some lines `X`, and
for any text `R` that follows, the lines of everything are `X`, then the lines of the new kept
bytes and `R`, numbered from the new line number. -/
theorem feedLoop_spec (c : ByteArray) (n p start : Nat) (st : LineCut)
    (out : Array (Nat × ByteArray)) (hsp : start ≤ p) (hps : p ≤ c.size) (hn : c.size - p < n)
    (hbuf : 10 ∉ st.buf.data.toList ++ segB c start p) :
    ∃ X, (LineCut.feedLoop c n p start st out).2.toList = out.toList ++ X.map lineOut ∧
      10 ∉ (LineCut.feedLoop c n p start st out).1.buf.data.toList ∧
      ∀ R, number st.lineNo (splitLF (st.buf.data.toList ++ segB c start c.size ++ R))
        = X ++ number (LineCut.feedLoop c n p start st out).1.lineNo
            (splitLF ((LineCut.feedLoop c n p start st out).1.buf.data.toList ++ R)) := by
  induction n generalizing p start st out with
  | zero => omega
  | succ n ih =>
    unfold LineCut.feedLoop
    split
    · rename_i hp
      have hpe : p = c.size := by omega
      subst hpe
      refine ⟨[], by simp, ?_, ?_⟩
      · show 10 ∉ (st.buf ++ c.extract start c.size).data.toList
        rw [toList_append, data_extract_eq]; exact hbuf
      · intro R
        show _ = [] ++ number st.lineNo (splitLF ((st.buf ++ c.extract start c.size).data.toList ++ R))
        rw [toList_append, data_extract_eq, List.nil_append]
    · rename_i hp
      have hp' : p < c.size := by omega
      have hseg : segB c start c.size = segB c start p ++ c.get! p :: segB c (p + 1) c.size := by
        rw [segB_append c hsp hps, segB_append c (Nat.le_succ p) hp', segB_one c hp']; rfl
      split
      · rename_i h10
        have h10' : c.get! p = 10 := by simpa using h10
        obtain ⟨X, hX1, hX2, hX3⟩ := ih (p + 1) (p + 1) { buf := .empty, lineNo := st.lineNo + 1 }
          (out.push (st.lineNo, LineCut.line st.lineNo (st.buf ++ c.extract start p)))
          (Nat.le_refl _) hp' (by omega) (by simp [segB])
        refine ⟨(st.lineNo, st.buf.data.toList ++ segB c start p) :: X, ?_, hX2, ?_⟩
        · rw [hX1, Array.toList_push, List.append_assoc]
          congr 1
          show _ :: _ = _ :: _
          congr 1
          show (st.lineNo, _) = (st.lineNo, _)
          congr 2
          rw [← data_extract_eq, ← toList_append, toByteArray_toList]
        · intro R
          have hre : st.buf.data.toList ++ (segB c start p ++ 10 :: segB c (p + 1) c.size) ++ R
              = (st.buf.data.toList ++ segB c start p) ++ 10 :: (segB c (p + 1) c.size ++ R) := by
            simp
          rw [hseg, h10', hre, splitLF_append _ _ hbuf]
          show (st.lineNo, _) :: number (st.lineNo + 1) _ = _
          congr 1
          have := hX3 R
          simpa using this
      · rename_i h10
        have h10' : c.get! p ≠ 10 := by simpa using h10
        have hbuf' : 10 ∉ st.buf.data.toList ++ segB c start (p + 1) := by
          rw [segB_append c hsp (Nat.le_succ p), segB_one c hp', ← List.append_assoc]
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hbuf hm
          · simp only [List.mem_singleton] at hm; exact h10' hm.symm
        exact ih (p + 1) start st out (by omega) hp' (by omega) hbuf'

/-- What `LineCut.feed` does with a chunk (see `feedLoop_spec`). -/
theorem feed_spec (st : LineCut) (c : ByteArray) (hbuf : 10 ∉ st.buf.data.toList) :
    ∃ X, (st.feed c).2.toList = X.map lineOut ∧ 10 ∉ (st.feed c).1.buf.data.toList ∧
      ∀ R, number st.lineNo (splitLF (st.buf.data.toList ++ c.data.toList ++ R))
        = X ++ number (st.feed c).1.lineNo (splitLF ((st.feed c).1.buf.data.toList ++ R)) := by
  obtain ⟨X, h1, h2, h3⟩ := feedLoop_spec c (c.size + 1) 0 0 st #[] (Nat.le_refl _)
    (Nat.zero_le _) (by omega) (by simpa [segB] using hbuf)
  refine ⟨X, ?_, h2, ?_⟩
  · show (LineCut.feedLoop c (c.size + 1) 0 0 st #[]).2.toList = _
    simpa using h1
  intro R
  have := h3 R
  rw [segB_all] at this
  exact this

/-- The step of `cutLines`: feed one chunk, keep the lines. -/
def cutStep (acc : LineCut × Array (Nat × ByteArray)) (chunk : ByteArray) :
    LineCut × Array (Nat × ByteArray) :=
  ((acc.1.feed chunk).1, acc.2 ++ (acc.1.feed chunk).2)

/-- What feeding a list of chunks does (see `feedLoop_spec`). -/
theorem fold_spec (chunks : List ByteArray) (acc : LineCut × Array (Nat × ByteArray))
    (hbuf : 10 ∉ acc.1.buf.data.toList) :
    ∃ X, (chunks.foldl cutStep acc).2.toList = acc.2.toList ++ X.map lineOut ∧
      10 ∉ (chunks.foldl cutStep acc).1.buf.data.toList ∧
      ∀ R, number acc.1.lineNo
          (splitLF (acc.1.buf.data.toList ++ chunks.flatMap (·.data.toList) ++ R))
        = X ++ number (chunks.foldl cutStep acc).1.lineNo
            (splitLF ((chunks.foldl cutStep acc).1.buf.data.toList ++ R)) := by
  induction chunks generalizing acc with
  | nil => exact ⟨[], by simp, hbuf, fun R => by simp⟩
  | cons c chunks ih =>
    obtain ⟨X, h1, h2, h3⟩ := feed_spec acc.1 c hbuf
    obtain ⟨Y, k1, k2, k3⟩ := ih (cutStep acc c) h2
    refine ⟨X ++ Y, ?_, k2, ?_⟩
    · rw [List.foldl_cons, k1]
      show (acc.2 ++ (acc.1.feed c).2).toList ++ _ = _
      rw [Array.toList_append, h1, List.map_append, List.append_assoc]
    · intro R
      rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc, List.append_assoc, h3,
        List.append_assoc]
      congr 1
      have := k3 R
      rw [List.append_assoc] at this
      exact this

/-- **`cutLines` returns the lines of the text.** For any way of cutting a text into chunks,
`cutLines` on the chunks gives the numbered non-blank lines of the whole text (`linesSpec`). -/
theorem cutLines_eq (chunks : List ByteArray) :
    cutLines chunks = linesSpec (chunks.flatMap (·.data.toList)) := by
  obtain ⟨X, h1, h2, h3⟩ := fold_spec chunks (({} : LineCut), #[]) (by simp)
  have hf : (chunks.foldl cutStep (({} : LineCut), #[])) = chunks.foldl
      (fun (acc : LineCut × Array (Nat × ByteArray)) chunk =>
        let (st, lines) := acc.1.feed chunk
        (st, acc.2 ++ lines)) (({} : LineCut), #[]) := rfl
  unfold cutLines linesSpec
  rw [← hf]
  generalize chunks.foldl cutStep (({} : LineCut), #[]) = r at h1 h2 h3
  obtain ⟨st, out⟩ := r
  have h3' := h3 []
  simp only [List.append_nil] at h3'
  rw [splitLF_of_not_mem _ h2] at h3'
  have hfin : st.finish = lineOut (st.lineNo, st.buf.data.toList) := by
    show (st.lineNo, _) = (st.lineNo, _)
    rw [toByteArray_toList]
  have hstart : number 1 (splitLF (chunks.flatMap fun x => x.data.toList))
      = X ++ [(st.lineNo, st.buf.data.toList)] := by
    have : (({} : LineCut).buf.data.toList ++ chunks.flatMap fun x => x.data.toList)
        = chunks.flatMap fun x => x.data.toList := by simp
    rw [this] at h3'
    exact h3'
  show List.filter _ (out.push st.finish).toList = _
  rw [Array.toList_push, h1, hfin, hstart, List.map_append]
  simp

/-- **Where the chunks end does not matter:** two ways of cutting the same text into chunks give
the same lines. -/
theorem cutLines_chunks (a b : List ByteArray)
    (h : a.flatMap (·.data.toList) = b.flatMap (·.data.toList)) : cutLines a = cutLines b := by
  rw [cutLines_eq, cutLines_eq, h]

/-- What `lineRangesFrom` does from byte `i` on, when the current line (bytes `start` to `i`)
has no line feed. -/
theorem lineRangesFrom_spec (bs : ByteArray) (n start i : Nat) (acc : Array (Nat × Nat))
    (hsi : start ≤ i) (his : i ≤ bs.size) (hn : bs.size - i ≤ n) (hno : 10 ∉ segB bs start i) :
    (lineRangesFrom bs n start i acc).map (fun r => segB bs r.1 r.2)
      = acc.toList.map (fun r => segB bs r.1 r.2) ++ splitLF (segB bs start bs.size) := by
  have hend : ∀ (start : Nat) (acc : Array (Nat × Nat)) (i : Nat), i = bs.size →
      10 ∉ segB bs start i →
      ((acc.push (start, bs.size)).toList).map (fun r => segB bs r.1 r.2)
        = acc.toList.map (fun r => segB bs r.1 r.2) ++ splitLF (segB bs start bs.size) := by
    intro start acc i hi hno
    subst hi
    rw [splitLF_of_not_mem _ hno]
    simp
  induction n generalizing start i acc with
  | zero => exact hend start acc i (by omega) hno
  | succ n ih =>
    unfold lineRangesFrom
    split
    · exact hend start acc i (by omega) hno
    · rename_i hi
      have hi' : i < bs.size := by omega
      have hseg : segB bs start bs.size = segB bs start i ++ bs.get! i :: segB bs (i + 1) bs.size := by
        rw [segB_append bs hsi his, segB_append bs (Nat.le_succ i) hi', segB_one bs hi']; rfl
      split
      · rename_i h10
        have h10' : bs.get! i = 10 := by simpa using h10
        rw [ih (i + 1) (i + 1) (acc.push (start, i)) (Nat.le_refl _) hi' (by omega)
          (by simp [segB]), hseg, h10', splitLF_append _ _ hno]
        simp
      · rename_i h10
        have h10' : bs.get! i ≠ 10 := by simpa using h10
        refine ih start (i + 1) acc (by omega) hi' (by omega) ?_
        rw [segB_append bs hsi (Nat.le_succ i), segB_one bs hi']
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact hno hm
        · simp only [List.mem_singleton] at hm; exact h10' hm.symm

/-- **`lineRanges` cuts at every line feed:** the byte ranges it returns are the lines of the
bytes from `start` on. -/
theorem lineRanges_eq (bs : ByteArray) (start : Nat) (h : start ≤ bs.size) :
    (lineRanges bs start).map (fun r => segB bs r.1 r.2) = splitLF (segB bs start bs.size) := by
  rw [lineRanges, lineRangesFrom_spec bs bs.size start start #[] (Nat.le_refl _) h (by omega)
    (by simp [segB])]
  simp

end QedShare.Cli
