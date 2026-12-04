import QedShareProofs.Field
import QedShareProofs.PolyBridge
import QedShareProofs.Interpolate
import QedShareProofs.CombineSplit
import QedShareProofs.Forgery
import QedShareProofs.CombinePerm
import QedShareProofs.SecrecyCard
import QedShareProofs.Tower
import QedShareProofs.AmdDetect
import QedShareProofs.AmdEndToEnd
import QedShareProofs.TokenEndToEnd
import QedShareProofs.AnyOrder
import QedShareProofs.Cli
import QedShareProofs.OddOneOut
import QedShareProofs.Axioms

/-!
# QedShareProofs

Proofs about the `qedshare` core that need Mathlib: the `Field GF256` instance, the
bridge to Mathlib polynomials, Lagrange interpolation correctness, `combine_split`, and the
counting form of perfect secrecy, and the tower GF(2¹²⁸) (a field, with byte scaling as
multiplication) for the AMD tag, and `amd_detect`: a forged change passes the AMD check for at
most `D + 2` of the `2¹²⁸` keys; and end to end, `combine_detects_forgery_whp`; with the share tokens of `qs3`,
`combine_detects_forgery_tok` (no case condition) and `perfect_secrecy_tok`; `combine_perm`
(`combine` does not depend on the order of the shares) and with it both forgery bounds for any
order (`…_any_order`); and for the CLI,
`recoverSecret_makeShares`: what `qedshare split` writes, `qedshare combine` reads back; and
`oddOneOut_names_bad`: with exactly one bad share among `k + 2` or more, the odd-share-out hint
names it.
-/
