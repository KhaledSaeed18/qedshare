import QedShareCli.Pipeline

/-!
# Facts about the CLI pipeline

Theorems about the pure CLI layer (`QedShareCli.Pipeline`), so that the code between the proven
core and the terminal is proven too, not only tested.

* `decodeShare_encodeRecord`: every share the CLI writes, hex or words, is read back by the CLI's
  own reader (trimming, form detection, length limits, decoding) as the same record.
-/

namespace QedShare.Cli

open QedShare Shamir Encoding

/-! ## Characters -/

/-- A hex digit is never whitespace. -/
theorem digit_not_ws (n : UInt8) : (Hex.digit n).isWhitespace = false := by
  unfold Hex.digit
  split <;> decide

/-- Hex-encoded bytes contain no whitespace. -/
theorem hexEncode_not_ws (bs : List UInt8) : ∀ c ∈ Hex.encode bs, c.isWhitespace = false := by
  induction bs with
  | nil => simp [Hex.encode]
  | cons b bs ih =>
    intro c hc
    simp only [Hex.encode, Hex.encodeByte, List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | hc
    · exact digit_not_ws _
    · exact digit_not_ws _
    · exact ih c hc

/-- `n` bytes are `2n` hex digits. -/
theorem length_hexEncode (bs : List UInt8) : (Hex.encode bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [Hex.encode, Hex.encodeByte, ih]; omega

/-- `dropWhile` keeps a list whose first element fails the test. -/
theorem dropWhile_of_head {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ a ∈ l.head?, p a = false) : l.dropWhile p = l := by
  cases l with
  | nil => rfl
  | cons a l => simp [List.dropWhile, h a rfl]

/-- `trimWs` keeps text whose first and last characters are not whitespace. -/
theorem trimWs_ofList (l : List Char) (hh : ∀ c ∈ l.head?, c.isWhitespace = false)
    (hl : ∀ c ∈ l.getLast?, c.isWhitespace = false) : trimWs (String.ofList l) = String.ofList l := by
  rw [trimWs, String.toList_ofList, dropWhile_of_head _ _ hh, dropWhile_of_head _ _
    (by rw [List.head?_reverse]; exact hl), List.reverse_reverse]

/-- Text with no whitespace at all is kept by `trimWs`. -/
theorem trimWs_of_not_ws (l : List Char) (h : ∀ c ∈ l, c.isWhitespace = false) :
    trimWs (String.ofList l) = String.ofList l :=
  trimWs_ofList l (fun c hc => h c (List.mem_of_mem_head? hc))
    (fun c hc => h c (List.mem_of_getLast? hc))

/-- Either `dropWhile p` removes everything and every element passes `p`, or what is left has an
element that fails `p`. -/
theorem dropWhile_nil_or {α : Type} (p : α → Bool) (l : List α) :
    (l.dropWhile p = [] ∧ l.all p = true) ∨
      (∃ a ∈ l.dropWhile p, p a = false ∧ l.all p = false) := by
  induction l with
  | nil => left; simp
  | cons a l ih =>
    by_cases h : p a = true
    · simpa [List.dropWhile, h] using ih
    · right
      exact ⟨a, by simp [List.dropWhile, h], by simpa using h, by simp [h]⟩

/-- `isBlank` says what `(trimWs s).isEmpty` says. -/
theorem isBlank_eq (s : String) : isBlank s = (trimWs s).isEmpty := by
  rw [isBlank, String.all_bool_eq, trimWs]
  rcases dropWhile_nil_or Char.isWhitespace s.toList with ⟨hd, ha⟩ | ⟨a, ham, hpa, ha⟩
  · simp [hd, ha]
  · rcases dropWhile_nil_or Char.isWhitespace (s.toList.dropWhile Char.isWhitespace).reverse with
      ⟨-, ha2⟩ | ⟨b, hb, -, -⟩
    · rw [List.all_eq_true] at ha2
      rw [ha2 a (List.mem_reverse.mpr ham)] at hpa
      cases hpa
    · have hne : ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile
          Char.isWhitespace).reverse ≠ [] := by
        intro h0
        rw [List.reverse_eq_nil_iff] at h0
        rw [h0] at hb
        cases hb
      rw [ha]
      cases hl : ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile
          Char.isWhitespace).reverse with
      | nil => exact absurd hl hne
      | cons c cs => simp [String.ofList_eq_empty_iff]

/-! ## Hex shares -/

/-- A hex share contains no whitespace. -/
theorem hex_not_ws (r : ShareRecord) : ∀ c ∈ encodeChars r, c.isWhitespace = false := by
  intro c hc
  have htag : ∀ c ∈ tag r.fmt, c.isWhitespace = false := by
    cases r.fmt <;> decide
  have htok : ∀ c ∈ tokenField r, c.isWhitespace = false := by
    unfold tokenField
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · decide
      · exact hexEncode_not_ws _ c hc
    · simp
  simp only [encodeChars, List.mem_append, List.mem_cons] at hc
  rcases hc with ((((((h | rfl | h) | rfl | h) | rfl | h) | rfl | h) | h) | rfl | h)
  all_goals first
    | exact htag c h
    | exact htok c h
    | exact hexEncode_not_ws _ c h
    | decide

/-- A hex share has at most `61 + 2·(payload bytes)` characters (tag, six dashes, set id, `k`,
`x`, payload, a 16-byte token and the checksum). -/
theorem length_hex_le (r : ShareRecord) (h : r.token.length = tokenLen r.fmt) :
    (encodeChars r).length ≤ 61 + 2 * r.share.ys.length := by
  obtain ⟨setId, k, ⟨x, ys⟩, f, tok⟩ := r
  cases f <;>
    simp_all [encodeChars, tag, tokenField, tokenLen, length_hexEncode, Crc32.toBytes]
  all_goals omega

/-! ## Word shares -/

/-- Every word of the list has at most 8 letters. -/
theorem words_length_le : Wordlist.words.toList.all (fun w => decide (w.toList.length ≤ 8)) = true := by
  decide +kernel

/-- Every character of a word is a lowercase letter. -/
theorem wordOf_lower {n : Nat} (hn : n < 2048) :
    (Mnemonic.wordOf n).toList ≠ [] ∧
      ∀ c ∈ (Mnemonic.wordOf n).toList, 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  have hs : n < Wordlist.words.size := by rw [Wordlist.size_words]; exact hn
  rw [Mnemonic.wordOf_eq hn]
  have hmem : Wordlist.words[n] ∈ Wordlist.words.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hs)
  have h := List.all_eq_true.mp Wordlist.words_lowercase_all _ hmem
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
    decide_eq_true_eq] at h
  exact h

/-- A word has at most 8 letters. -/
theorem length_wordOf {n : Nat} (hn : n < 2048) : (Mnemonic.wordOf n).toList.length ≤ 8 := by
  have hs : n < Wordlist.words.size := by rw [Wordlist.size_words]; exact hn
  rw [Mnemonic.wordOf_eq hn]
  have hmem : Wordlist.words[n] ∈ Wordlist.words.toList :=
    Array.mem_toList_iff.mpr (Array.getElem_mem hs)
  simpa using List.all_eq_true.mp words_length_le _ hmem

/-- Words joined by spaces: every character is a space or a character of one of the words. -/
theorem mem_intercalate {c : Char} {ws : List (List Char)} (h : c ∈ [' '].intercalate ws) :
    c = ' ' ∨ ∃ w ∈ ws, c ∈ w := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    cases ws with
    | nil => simp at h; exact Or.inr ⟨w, by simp, h⟩
    | cons w' ws =>
      rw [List.intercalate_cons_cons] at h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact Or.inr ⟨w, by simp, h⟩
      · exact Or.inl h
      · rcases ih h with h | ⟨v, hv, hcv⟩
        · exact Or.inl h
        · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, hcv⟩

/-- Words joined by spaces are at most one character longer per word than the words. -/
theorem length_intercalate_le (ws : List (List Char)) (m : Nat) (h : ∀ w ∈ ws, w.length ≤ m) :
    ([' '].intercalate ws).length ≤ (m + 1) * ws.length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have ih' := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    cases ws with
    | nil => simp; omega
    | cons w' ws =>
      rw [List.intercalate_cons_cons]
      have : (m + 1) * (ws.length + 1 + 1) = (m + 1) * (ws.length + 1) + (m + 1) :=
        Nat.mul_succ _ _
      simp only [List.length_append, List.length_cons, List.length_nil] at ih' ⊢
      omega

/-- The first character of words joined by spaces is the first character of the first word. -/
theorem head?_intercalate (w : List Char) (ws : List (List Char)) (hw : w ≠ []) :
    ([' '].intercalate (w :: ws)).head? = w.head? := by
  cases ws with
  | nil => simp
  | cons w' ws =>
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hw
    rw [List.intercalate_cons_cons]
    simp

/-- The last character of words joined by spaces is the last character of the last word. -/
theorem getLast?_intercalate (ws : List (List Char)) (h : ∀ w ∈ ws, w ≠ []) :
    ∀ c ∈ ([' '].intercalate ws).getLast?, ∃ w ∈ ws, c ∈ w := by
  intro c hc
  have hm := List.mem_of_getLast? hc
  rcases mem_intercalate hm with rfl | hw
  · -- The last character is never a separator: the last word is not empty.
    induction ws with
    | nil => simp at hc
    | cons w ws ih =>
      cases ws with
      | nil =>
        simp at hc
        exact ⟨w, by simp, List.mem_of_getLast? hc⟩
      | cons w' ws =>
        have hI : [' '].intercalate (w' :: ws) ≠ [] := by
          intro h0
          have := congrArg List.head? h0
          rw [head?_intercalate _ _ (h w' (by simp))] at this
          exact h w' (by simp) (List.head?_eq_none_iff.mp this)
        obtain ⟨d, hd⟩ : ∃ d, ([' '].intercalate (w' :: ws)).getLast? = some d :=
          ⟨_, List.getLast?_eq_some_getLast hI⟩
        rw [List.intercalate_cons_cons, List.getLast?_append, hd] at hc
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hc
        subst hc
        obtain ⟨v, hv, hcv⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv)) hd
          (List.mem_of_getLast? hd)
        exact ⟨v, List.mem_cons_of_mem _ hv, hcv⟩
  · exact hw

/-- A word share: the words, as character lists. -/
theorem mem_words (r : ShareRecord) :
    ∀ w ∈ (Mnemonic.encodeWords r).map String.toList,
      w ≠ [] ∧ w.length ≤ 8 ∧ ∀ c ∈ w, 97 ≤ c.toNat ∧ c.toNat ≤ 122 := by
  intro w hw
  simp only [Mnemonic.encodeWords, List.map_map, List.mem_map, Function.comp_apply] at hw
  obtain ⟨n, hn, rfl⟩ := hw
  have hlt := Bits.pack_lt _ n hn
  exact ⟨(wordOf_lower hlt).1, length_wordOf hlt, (wordOf_lower hlt).2⟩

/-- A word share has at least one word. -/
theorem encodeWords_ne_nil (r : ShareRecord) : Mnemonic.encodeWords r ≠ [] := by
  have : 0 < (Mnemonic.encodeWords r).length := by
    simp only [Mnemonic.encodeWords, List.length_map, Bits.length_pack, Mnemonic.bytes,
      Mnemonic.body, List.length_append, List.length_cons]
    omega
  exact List.ne_nil_of_length_pos this

/-- The number of bytes in a word share. -/
theorem length_bytes (r : ShareRecord) :
    (Mnemonic.bytes r).length = 12 + r.share.ys.length + r.token.length := by
  simp [Mnemonic.bytes, Mnemonic.body, Crc32.toBytes]
  omega

/-- `tokenLen` is at most 16 bytes. -/
theorem tokenLen_le (f : Fmt) : tokenLen f ≤ 16 := by cases f <;> decide

/-- A word share contains no `-`, so it is never taken for a hex share. -/
theorem words_not_dash (r : ShareRecord) : '-' ∉ Mnemonic.encodeChars r := by
  intro h
  rcases mem_intercalate h with h | ⟨w, hw, hc⟩
  · exact absurd h (by decide)
  · have := ((mem_words r) w hw).2.2 '-' hc
    have h45 : ('-' : Char).toNat = 45 := rfl
    omega

/-- A word share has at most 8192 characters (the limit `decodeShare` allows). -/
theorem length_words_le (r : ShareRecord) (hlen : r.share.ys.length ≤ 255)
    (htok : r.token.length = tokenLen r.fmt) :
    (Mnemonic.encodeChars r).length ≤ maxWordShareChars := by
  have h1 := length_intercalate_le _ 8 fun w hw => ((mem_words r) w hw).2.1
  have ht := tokenLen_le r.fmt
  have hb := length_bytes r
  simp only [List.length_map, Mnemonic.encodeWords, Bits.length_pack] at h1
  rw [Mnemonic.encodeChars, Mnemonic.encodeWords]
  have : (Mnemonic.bytes r).length ≤ 283 := by omega
  have : (8 * (Mnemonic.bytes r).length + 10) / 11 ≤ 206 := by omega
  simp only [maxWordShareChars]
  omega

/-- **The CLI reads back what it writes.** A share written as hex or as words by `encodeRecord`
is read by `decodeShare` (trimming, telling hex from words, length limits, decoding and every
check) as exactly the same record. Conditions: the token has the right length for the format, the
payload is no longer than a 1 MiB secret's, and, for words, at most 255 bytes. -/
theorem decodeShare_encodeRecord (label : String) (form : ShareForm) (r : ShareRecord)
    (htok : r.token.length = tokenLen r.fmt)
    (hmax : r.share.ys.length ≤ maxSecretBytes + tagBytes .v3 255)
    (hw : form = .words → r.share.ys.length ≤ 255) :
    decodeShare label (encodeRecord form r) = .ok r := by
  cases form with
  | hex =>
    have hns := hex_not_ws r
    have hdash : '-' ∈ encodeChars r := by simp [encodeChars]
    have hl := length_hex_le r htok
    simp only [decodeShare, encodeRecord, Encoding.encode, trimWs_of_not_ws _ hns, looksHex,
      String.toList_ofList, String.length_ofList]
    have hany : (encodeChars r).any Char.isWhitespace = false := by
      rw [List.any_eq_false]; intro c hc; simp [hns c hc]
    rw [List.contains_iff_mem.mpr hdash, hany]
    simp only [Bool.not_false, Bool.and_self, ite_true]
    have hc : ¬ ((encodeChars r).length > maxShareChars) := by simp only [maxShareChars]; omega
    simp only [hc, ↓reduceIte]
    rw [show Encoding.decode (String.ofList (encodeChars r)) = .ok r from Encoding.decode_encode r htok]
    rfl
  | words =>
    have hlen := hw rfl
    have hws := mem_words r
    have hne := encodeWords_ne_nil r
    have hnotws : ∀ w ∈ (Mnemonic.encodeWords r).map String.toList, ∀ c ∈ w,
        c.isWhitespace = false := fun w hw c hc =>
      Wordlist.isWhitespace_of_letter ((hws w hw).2.2 c hc).1 ((hws w hw).2.2 c hc).2
    have htrim : trimWs (String.ofList (Mnemonic.encodeChars r)) =
        String.ofList (Mnemonic.encodeChars r) := by
      apply trimWs_ofList
      · obtain ⟨w, ws, hwe⟩ := List.exists_cons_of_ne_nil hne
        intro c hc
        rw [Mnemonic.encodeChars, hwe, List.map_cons, head?_intercalate _ _
          ((hws _ (by simp [hwe])).1)] at hc
        exact hnotws _ (by simp [hwe]) c (List.mem_of_mem_head? hc)
      · intro c hc
        obtain ⟨w, hw, hcw⟩ := getLast?_intercalate _ (fun w hw => (hws w hw).1) c hc
        exact hnotws w hw c hcw
    have hdash : (Mnemonic.encodeChars r).contains '-' = false := by
      simpa using words_not_dash r
    have hl := length_words_le r hlen htok
    simp only [decodeShare, encodeRecord, Mnemonic.encode, htrim, looksHex, String.toList_ofList,
      hdash, Bool.false_and, Bool.false_eq_true, ite_false, String.length_ofList]
    have hc : ¬ ((Mnemonic.encodeChars r).length > maxWordShareChars) := by omega
    simp only [hc, ↓reduceIte]
    rw [show Mnemonic.decode (String.ofList (Mnemonic.encodeChars r)) = .ok r from
      Mnemonic.decode_encode r hlen htok]
    rfl

/-! ## Reading many shares -/

/-- `mapM` in `Except` succeeds with `l.map g` when `f` succeeds with `g a` on every element. -/
theorem mapM_ok {α β ε : Type} (f : α → Except ε β) (g : α → β) (l : List α)
    (h : ∀ a ∈ l, f a = .ok (g a)) : l.mapM f = .ok (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, h a (by simp), ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl

/-- If `mapM` in `Except` succeeds, the output has the input's length and each output is `f`
of the input at the same position. -/
theorem mapM_ok_zip {α β ε : Type} (f : α → Except ε β) (l : List α) (out : List β)
    (h : l.mapM f = .ok out) : out.length = l.length ∧ ∀ p ∈ l.zip out, f p.1 = .ok p.2 := by
  induction l generalizing out with
  | nil => cases h; exact ⟨rfl, by simp⟩
  | cons a l ih =>
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error e => rw [hfa] at h; cases h
    | ok b =>
      cases hl : l.mapM f with
      | error e => rw [hfa, hl] at h; cases h
      | ok bs =>
        rw [hfa, hl] at h
        cases h
        obtain ⟨hlen, hall⟩ := ih bs hl
        refine ⟨by simp [hlen], ?_⟩
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hfa
        · exact hall p hp

/-- **What it means when `combine` accepts.** If `recoverSecret` (what `qedshare combine` runs)
returns a secret, then each input string was read as a share record (one per input, in order),
the records agree on set id, threshold `k` and format, there are at least `k` of them, and the
secret is exactly what the core computes: `combine` on their shares, then the format's check
(`Token.decode` for `qs3`: the AMD tag and every share's token). So the core theorems about
`combine` and `Token.decode`, such as `combine_detects_forgery_tok`, apply to the CLI as it runs. -/
theorem recoverSecret_ok {inputs : List (String × String)} {secret : List UInt8}
    (h : recoverSecret inputs = .ok secret) :
    ∃ records : List ShareRecord, records.length = inputs.length ∧
      (∀ p ∈ inputs.zip records, decodeShare p.1.1 p.1.2 = .ok p.2) ∧
      records ≠ [] ∧
      (∀ r ∈ records, r.setId = records.head!.setId ∧ r.k = records.head!.k ∧
        r.fmt = records.head!.fmt) ∧
      records.head!.k.toNat ≤ records.length ∧
      ∃ tagged, combine records.head!.k.toNat (records.map (·.share)) = .ok tagged ∧
        untagSecret records.head!.fmt records.head!.k.toNat tagged (tokensOf records)
          = some secret := by
  unfold recoverSecret at h
  have hthrow : ∀ {β : Type} (m : String) (f : Unit → Except String β),
      ((throw m : Except String Unit) >>= f) = .error m := fun _ _ => rfl
  by_cases h0 : inputs.isEmpty = true
  · simp only [h0, ↓reduceIte, hthrow] at h; cases h
  simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
  cases hm : inputs.mapM (fun (x : String × String) => match x with
      | (label, s) => do pure (label, ← decodeShare label s)) with
  | error e => rw [hm] at h; cases h
  | ok labelled =>
    rw [hm] at h
    obtain ⟨hlen, hall⟩ := mapM_ok_zip _ _ _ hm
    refine ⟨labelled.map (·.2), by simp [hlen], ?_, ?_⟩
    · intro p hp
      rw [List.zip_map_right, List.mem_map] at hp
      obtain ⟨⟨⟨label, s⟩, ⟨label', r⟩⟩, hp', rfl⟩ := hp
      have hf := hall _ hp'
      simp only at hf ⊢
      cases hd : decodeShare label s with
      | error e => rw [hd] at hf; cases hf
      | ok r' =>
        rw [hd] at hf
        have hf' : (Except.ok (label, r') : Except String (String × ShareRecord)) = .ok (label', r) := hf
        rw [Except.ok.injEq, Prod.mk.injEq] at hf'
        show decodeShare label s = .ok r
        rw [hd, hf'.2]
    have hb : ∀ {β γ : Type} (a : β) (f : β → Except String γ),
        ((Except.ok a : Except String β) >>= f) = f a := fun _ _ => rfl
    rw [hb] at h
    generalize hrec : labelled.map (·.2) = records at h ⊢
    by_cases h1 : (records.all fun x => x.setId == records.head!.setId) = true
    case neg =>
      simp only [h1, Bool.not_false, ↓reduceIte, hthrow] at h; cases h
    by_cases h2 : (records.all fun x => x.k == records.head!.k) = true
    case neg =>
      simp only [h1, h2, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hthrow] at h; cases h
    by_cases h3 : (records.all fun x => x.fmt == records.head!.fmt) = true
    case neg =>
      simp only [h1, h2, h3, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hthrow] at h; cases h
    by_cases h4 : records.length < records.head!.k.toNat
    · simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hthrow] at h; cases h
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hne : records ≠ [] := by
      intro h0'
      subst h0'
      have : inputs.length = 0 := by rw [← hlen, ← List.length_map (f := (·.2)), hrec]; rfl
      exact h0 (List.isEmpty_iff_length_eq_zero.mpr this)
    refine ⟨hne, ?_, by omega, ?_⟩
    · intro r hr
      simp only [List.all_eq_true, beq_iff_eq] at h1 h2 h3
      exact ⟨h1 r hr, h2 r hr, h3 r hr⟩
    cases hc : combine records.head!.k.toNat (records.map (·.share)) with
    | error e =>
      rw [hc] at h
      cases e <;> simp only at h <;> (try split at h) <;> cases h
    | ok tagged =>
      rw [hc] at h
      simp only at h
      refine ⟨tagged, rfl, ?_⟩
      cases hu : untagSecret records.head!.fmt records.head!.k.toNat tagged (tokensOf records) with
      | some s' => rw [hu] at h; cases h; rfl
      | none =>
        rw [hu] at h
        revert h
        generalize records.head!.fmt = f
        cases f <;> intro h <;> cases h

/-! ## Splitting -/

/-- **What `makeShares` returns.** When it succeeds (in the `qs3` format the CLI uses), the
parameters are valid, the secret is non-empty and within the limits, and the share strings are
the encoded shares at `1 … n` of one split of `E = Token.encode s G key`, each with its token
`G(x)`, for a token polynomial `G` with `k` coefficients and valid split randomness. -/
theorem makeShares_eq {k n : Nat} {secret random sid : List UInt8} {form : ShareForm}
    {out : List String} (h : makeShares k n secret random sid form .v3 = .ok out) :
    ∃ p : Params, p.k = k ∧ p.n = n ∧ secret ≠ [] ∧ secret.length ≤ maxSecretBytes ∧
      (form = .words → secret.length ≤ maxWordsSecretBytes k) ∧
      ∃ (key : GF2_128) (G : List GF2_128) (rand : List Poly), G.length = k ∧
        ValidRand p (Token.encode (secret.map GF256.mk) G key).length rand ∧
        out = (indices n).map fun x => encodeRecord form
          ⟨setIdOf sid, k.toUInt8, shareAt (Token.encode (secret.map GF256.mk) G key) rand x, .v3,
            ByteCoords.toBytes (Token.tokenAt G x)⟩ := by
  unfold makeShares at h
  split at h
  case h_2 => cases h
  rename_i p hp
  have hthrow : ∀ {α : Type} (m : String) (f : Unit → Except String α),
      ((throw m : Except String Unit) >>= f) = .error m := fun _ _ => rfl
  by_cases h1 : secret = []
  · simp [h1, hthrow] at h
  by_cases h2 : maxSecretBytes < secret.length
  · simp [h1, h2, hthrow] at h
  by_cases h3 : form = .words ∧ maxWordsSecretBytes k < secret.length
  · obtain ⟨rfl, hm⟩ := h3
    have hbw : (ShareForm.words == ShareForm.words) = true := rfl
    have hpos : 0 < secret.length := List.length_pos_iff.mpr h1
    by_cases h4 : maxWordsSecretBytes k = 0 <;> simp [h1, h2, hm, h4, hthrow, hbw, hpos] at h
  have h3' : ¬ ((form == ShareForm.words) = true ∧ maxWordsSecretBytes k < secret.length) := by
    rintro ⟨hb, hm⟩
    cases form
    · cases hb
    · exact h3 ⟨rfl, hm⟩
  by_cases h5 : random.length < randomBytesNeeded k secret.length
  · simp [h1, h2, h3', h5, hthrow] at h
  simp [h1, h2, h3', h5] at h
  have hpk : p.k = k ∧ p.n = n := by
    unfold Params.mk? at hp
    split at hp
    · cases hp; exact ⟨rfl, rfl⟩
    · cases hp
  split at h
  · cases h
  rename_i shares hs
  obtain ⟨hvalid, rfl⟩ := split_eq hs
  refine ⟨p, hpk.1, hpk.2, h1, Nat.le_of_not_lt h2, fun hf => Nat.le_of_not_lt fun hm => h3 ⟨hf, hm⟩,
    _, Token.coeffsOf k ((((random.drop 16).take (16 * k)).map GF256.mk)), _, by simp [Token.coeffsOf],
    hvalid, ?_⟩
  have hout := (Except.ok.inj h).symm
  rw [hout, List.map_map, hpk.2]
  rfl

end QedShare.Cli
