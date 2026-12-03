import QedShareProofs.Field
import QedShareProofs.PolyBridge
import QedShareProofs.Interpolate
import QedShareProofs.CombineSplit
import QedShareProofs.Forgery
import QedShareProofs.SecrecyCard
import QedShareProofs.Axioms

/-!
# QedShareProofs

Proofs about the `qedshare` core that need Mathlib (ADR 0004): the `Field GF256` instance, the
bridge to Mathlib polynomials, Lagrange interpolation correctness, `combine_split`, and the
counting form of perfect secrecy.
-/
