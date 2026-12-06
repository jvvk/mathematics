import LeanProofs.InversePairs.Rect
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound

/-!
# Inverse pairs (MSE 5146740): Weil's bound, proved

`WeilBound p` (Rect.lean) is Weil's bound `‖K u v‖ ≤ 2 √p` for the Kloosterman sums `K u v`,
`u, v ≠ 0`. It follows from `AddChar.norm_kloostermanSum_le_two_mul_sqrt_card` (Weil's bound over
any finite field, for a nontrivial additive character), in the vendored PaperLib modules of
google-deepmind/formal-papers (Apache-2.0, see NOTICE). Our `K p u v` is their
`kloostermanSum ZMod.stdAddChar u v` by definition, and `ZMod p` has `p` elements.
-/

namespace InversePairs

variable (p : ℕ) [hp : Fact p.Prime]

lemma K_eq_kloostermanSum (u v : ZMod p) : K p u v = AddChar.kloostermanSum (ψ p) u v := rfl

/-- Weil's bound for Kloosterman sums modulo a prime (A. Weil 1948). -/
theorem weilBound : WeilBound p := by
  intro u v hu _
  have h := AddChar.norm_kloostermanSum_le_two_mul_sqrt_card (F := ZMod p) (ψ := ψ p) (b := v)
    (prim p).ne_one (Or.inl hu)
  rwa [ZMod.card, ← K_eq_kloostermanSum] at h

end InversePairs
