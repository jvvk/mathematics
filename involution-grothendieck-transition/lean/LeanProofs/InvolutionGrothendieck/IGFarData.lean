import LeanProofs.InvolutionGrothendieck.IGAdjacent
import LeanProofs.InvolutionGrothendieck.IGSelector
import LeanProofs.InvolutionGrothendieck.IGTauRelabel
import LeanProofs.InvolutionGrothendieck.IGFarActive
import LeanProofs.InvolutionGrothendieck.IGAscFree

namespace IG
open IGF

structure FarData (N d j k : ℕ) (v w : Inv) : Prop where
  V : ClosedMark N N v j k
  W : ClosedMark N N w j k
  hd : 1 ≤ d
  hn : d < N
  far : d+1 < j ∨ k < d
  desc : ev v (d+1) < ev v d
  ne : ev v d ≠ d+1
  th : theta N d v = w
  rel : ∀ a, 1 ≤ a → a ≤ N → ev w (sv d a) = sv d (ev v a)

def Regular (v : Inv) (d j k : ℕ) : Prop :=
  k < d ∨ k < ev v d ∨ (d+2 < j ∧ ev v (d+2) = d+2 ∧ ev v d = d)

def Candidate (v : Inv) (d j k i : ℕ) : Prop :=
  1 ≤ i ∧ i < j ∧ ev v i < k ∧
    (d+2 < j → ev v (d+2) = d+2 → i < d+2 → ev v i ≤ d+2 → False)

end IG
