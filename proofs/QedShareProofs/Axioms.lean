import QedShareProofs.Field
import QedShareProofs.PolyBridge
import QedShareProofs.Interpolate
import QedShareProofs.CombineSplit
import QedShareProofs.Forgery
import QedShareProofs.SecrecyCard
import QedShareProofs.Tower
import QedShareProofs.AmdDetect
import QedShareProofs.AmdEndToEnd
import QedShareProofs.TokenEndToEnd
import QedShareProofs.AnyOrder
import QedShareProofs.Cli
import QedShareProofs.OddOneOut
import QedShareCli.Fast
import QedShareCli.FastCombine
import QedShareCli.FastInfo
import QedShareCli.LineSpec

/-!
# Axiom audit

Every headline theorem is checked here. `#audit_axioms n` collects the axioms that `n` depends
on (like `#print axioms n`), prints them, and **fails the build** if any of them is outside the
trusted base:

* `propext`, `Classical.choice`, `Quot.sound`: Lean's three standard axioms (Mathlib uses them
  everywhere).
* `<theorem>._native.bv_decide.ax_…`: one per `bv_decide` call. `bv_decide` asks a SAT solver for
  an LRAT certificate, then checks that certificate with compiled code; this axiom records "the
  compiled checker accepted it". Trusting it means trusting the Lean compiler on the checker, not
  the SAT solver. (Older Lean versions used the single axiom `Lean.ofReduceBool` for this.)

Anything else fails the build: `sorryAx` (an unfinished proof), a `native_decide` axiom (not
allowed without discussion, see `CLAUDE.md`), or a stray user `axiom`.
-/

open Lean Elab Command

/-- Is `a` one of the per-call axioms that `bv_decide` adds for its compiled certificate check? -/
def isBvDecideAxiom (a : Name) : Bool :=
  let cs := a.components.map toString
  cs.contains "_native" && cs.contains "bv_decide"

/-- Print the axioms of a theorem and fail if any is outside the trusted base. -/
elab "#audit_axioms " id:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let axs ← liftCoreM <| collectAxioms n
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let bad := axs.filter fun a => !(std.contains a || isBvDecideAxiom a)
  unless bad.isEmpty do
    throwError m!"{n} depends on axioms outside the trusted base: {bad.toList}"
  let nBv := (axs.filter isBvDecideAxiom).size
  let stdUsed := axs.filter std.contains
  logInfo m!"{n}: {stdUsed.toList} + {nBv} bv_decide certificate check(s)"

/-! ## Field (core) -/

#audit_axioms QedShare.GF256.add_comm
#audit_axioms QedShare.GF256.add_assoc
#audit_axioms QedShare.GF256.add_zero
#audit_axioms QedShare.GF256.add_self
#audit_axioms QedShare.GF256.mul_eq_mulSpec
#audit_axioms QedShare.GF256.mul_one
#audit_axioms QedShare.GF256.mul_zero
#audit_axioms QedShare.GF256.add_mul
#audit_axioms QedShare.GF256.mul_comm
#audit_axioms QedShare.GF256.mul_assoc
#audit_axioms QedShare.GF256.mul_add
#audit_axioms QedShare.GF256.mul_inv

/-! ## Polynomials -/

#audit_axioms QedShare.Poly.horner_eq_sum
#audit_axioms QedShare.Poly.eval_zero
#audit_axioms QedShare.Poly.eval_add
#audit_axioms QedShare.Poly.eval_smul
#audit_axioms QedShare.Poly.eval_mul
#audit_axioms QedShare.Poly.eval_vanishing
#audit_axioms QedShare.Poly.interpolate_correct

/-! ## Shamir -/

#audit_axioms QedShare.Shamir.Params.mk?_isSome_iff
#audit_axioms QedShare.Shamir.split_length
#audit_axioms QedShare.Shamir.split_no_zero_index
#audit_axioms QedShare.Shamir.split_distinct_indices
#audit_axioms QedShare.Shamir.combine_rejects_too_few
#audit_axioms QedShare.Shamir.combine_rejects_zero_index
#audit_axioms QedShare.Shamir.combine_rejects_duplicates
#audit_axioms QedShare.Shamir.combine_split
#audit_axioms QedShare.Poly.interpolateAt_correct
#audit_axioms QedShare.Poly.interpolateAt_node
#audit_axioms QedShare.Shamir.sameBytes_iff
#audit_axioms QedShare.Shamir.combine_rejects_inconsistent
#audit_axioms QedShare.Shamir.consistent_of_length_le
#audit_axioms QedShare.Shamir.combine_consistent_split
#audit_axioms QedShare.Shamir.combine_detects_forgery
#audit_axioms QedShare.Poly.interpolateAt_of_degree_lt
#audit_axioms QedShare.Shamir.combine_perm
#audit_axioms QedShare.Shamir.perfect_secrecy
#audit_axioms QedShare.Shamir.perfect_secrecy_card
#audit_axioms QedShare.Shamir.validRand_finite

/-! ## Encoding (core) -/

#audit_axioms QedShare.Hex.decode_encode
#audit_axioms QedShare.Encoding.decode_encode
#audit_axioms QedShare.Encoding.stripTag_withTag
#audit_axioms QedShare.Bits.unpack_pack
#audit_axioms QedShare.Bits.pack_lt
#audit_axioms QedShare.Bits.length_pack
#audit_axioms QedShare.Wordlist.size_words
#audit_axioms QedShare.Wordlist.words_injective
#audit_axioms QedShare.Wordlist.words_wellFormed
#audit_axioms QedShare.Wordlist.lookup_getElem
#audit_axioms QedShare.Wordlist.prefix_unique
#audit_axioms QedShare.Mnemonic.decode_encode
#audit_axioms QedShare.Amd.decode_encode
#audit_axioms QedShare.Amd.chooseD_spec
#audit_axioms QedShare.Token.decode_encode

/-! ## Fast paths (`@[csimp]`)

The compiler runs the right-hand side of each of these in place of the left-hand side, so the
theorems about the readable definitions hold for the compiled code only because these do. -/

#audit_axioms QedShare.Shamir.interpolateShares_eq_fast
#audit_axioms QedShare.Shamir.interpolateSharesAt_eq_fast
#audit_axioms QedShare.Hex.decode_eq_decodeTR
#audit_axioms QedShare.Hex.encode_eq_encodeTR
#audit_axioms QedShare.Encoding.splitDash_eq_splitDashTR
#audit_axioms QedShare.Amd.blocks_eq_blocksTR

/-! ## Tower field GF(2¹²⁸) (proofs/, for the AMD tag) -/

#audit_axioms QedShare.Quad.instField
#audit_axioms QedShare.trace_eq_zero_of_root
#audit_axioms QedShare.GF2_128.card
#audit_axioms QedShare.GF2_128.isField
#audit_axioms QedShare.scale_eq_embed_mul

/-! ## AMD tag (proofs/) -/

#audit_axioms QedShare.Amd.checkPoly_ne_zero
#audit_axioms QedShare.Amd.card_pass_le
#audit_axioms QedShare.Amd.amd_detect
#audit_axioms QedShare.Shamir.rebuild_eq
#audit_axioms QedShare.Shamir.combine_detects_forgery_whp
#audit_axioms QedShare.Shamir.combine_detects_forgery_whp_any_order
#audit_axioms QedShare.Token.tokens_of_decode_forge
#audit_axioms QedShare.Shamir.combine_detects_forgery_tok
#audit_axioms QedShare.Shamir.combine_detects_forgery_tok_any_order
#audit_axioms QedShare.Shamir.perfect_secrecy_tok

-- The CLI layer (pure part of `qedshare split` / `qedshare combine`).
#audit_axioms QedShare.Cli.decodeShare_encodeRecord
#audit_axioms QedShare.Cli.makeShares_eq
#audit_axioms QedShare.Cli.makeSharesBytes_eq
#audit_axioms QedShare.Cli.recoverSecret_makeShares
#audit_axioms QedShare.Cli.recoverSecret_ok
#audit_axioms QedShare.Cli.isBlank_eq
#audit_axioms QedShare.Cli.combinePacked_eq
#audit_axioms QedShare.Cli.combineBytes_eq
#audit_axioms QedShare.Cli.untagBytes_eq
#audit_axioms QedShare.Cli.decodeAscii_eq
#audit_axioms QedShare.Cli.decodeChars_map
#audit_axioms QedShare.Cli.decodeUtf8_eq
#audit_axioms QedShare.Cli.decodePackedForm_eq
#audit_axioms QedShare.Cli.decodePacked_eq
#audit_axioms QedShare.Cli.decodeBytes_eq
#audit_axioms QedShare.Cli.looksHexFast_eq
#audit_axioms QedShare.Cli.cutLines_eq
#audit_axioms QedShare.Cli.lineRanges_eq
#audit_axioms QedShare.Cli.oddOneOutPacked_eq
#audit_axioms QedShare.Shamir.combine_eraseIdx_ok_iff
#audit_axioms QedShare.Cli.oddOneOut_names_bad
#audit_axioms QedShare.Cli.recoverSecretBytes_eq
#audit_axioms QedShare.Cli.verifySharesBytes_eq
#audit_axioms QedShare.Cli.verifyPacked_decodeAll
#audit_axioms QedShare.Cli.describeSharesBytes_eq
#audit_axioms QedShare.Cli.convertSharesBytes_eq
