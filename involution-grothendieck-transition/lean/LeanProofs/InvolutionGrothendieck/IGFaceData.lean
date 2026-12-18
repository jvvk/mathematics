import LeanProofs.InvolutionGrothendieck.IGKeepLow
import LeanProofs.InvolutionGrothendieck.IGTFHighSide
import LeanProofs.InvolutionGrothendieck.IGLateSide
import LeanProofs.InvolutionGrothendieck.IGStairs
import LeanProofs.InvolutionGrothendieck.IGTFChange
import LeanProofs.InvolutionGrothendieck.IGTFCrossLaw
import LeanProofs.InvolutionGrothendieck.IGTFRectangle

namespace IG
open IGF

structure FaceData (N j k : ℕ) (v x : Inv) : Prop where
  hv : v ∈ allInvs N
  hx : x ∈ allInvs N
  hj1 : 1 ≤ j
  hj : j ≤ N
  hjk : j < k
  hk : k ≤ N
  hvk : ev v j = k
  dom : ∀ p q, p ≤ N → q ≤ N → crk v p q ≤ crk x p q
  eq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → ¬ inD v j q p → crk x p q = crk v p q

def Retained (v : Inv) (j k p q t : ℕ) : Prop :=
  ∃ a, FreeRise v j a ∧ t < markJ v a j ∧
    ((a ≤ p ∧ p < j ∧ ev v a ≤ q ∧ q < k) ∨ (ev v a ≤ p ∧ p < k ∧ a ≤ q ∧ q < j))

end IG
