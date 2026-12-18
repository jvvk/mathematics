import LeanProofs.InvolutionGrothendieck.IGBoxes
import LeanProofs.InvolutionGrothendieck.IGInactive
import LeanProofs.InvolutionGrothendieck.IGFlip
open IGF
namespace IG

def Window (i c j k p q : ℕ) : Prop :=
  (i ≤ p ∧ p < j ∧ c ≤ q ∧ q < k) ∨ (c ≤ p ∧ p < k ∧ i ≤ q ∧ q < j)

def Survives (v : Inv) (d j k i : ℕ) : Prop :=
  FreeRise v j i ∧ (j = d → ev v (d+1) < ev v i) ∧ (k = d → ev v (d+1) < i)

def SurvRegion (v : Inv) (d j k p q : ℕ) : Prop :=
  ∃ i, Survives v d j k i ∧ Window i (ev v i) j k p q

def Strip (d b a p q : ℕ) : Prop :=
  (p = d ∧ sv d b ≤ q ∧ q < sv d a) ∨ (q = d ∧ sv d b ≤ p ∧ p < sv d a)

end IG
