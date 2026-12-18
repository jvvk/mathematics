import LeanProofs.InvolutionGrothendieck.IGWindows
import LeanProofs.InvolutionGrothendieck.IGStripRow
import LeanProofs.InvolutionGrothendieck.IGAdjSupport
namespace IG
open IGF

structure Move (N d j k : ℕ) (v w : Inv) : Prop where
  hv : v ∈ allInvs N
  hd : 1 ≤ d
  hn : d < N
  hj : 1 ≤ j
  hjk : j ≤ k
  hk : k ≤ N
  hm : j = d ∨ k = d
  he : j ≠ d+1 ∧ k ≠ d+1
  hvj : ev v j = k
  hvk : ev v k = j
  hwj : ev w (sv d j) = sv d k
  desc : ev v (d+1) < ev v d
  hwd : ev w d = sv d (ev v (d+1))
  low : ∀ i, 1 ≤ i → i < d → ev w i = sv d (ev v i)
  nd : ∀ i, 1 ≤ i → i < j → ev v i ≠ d
  hbi : ev v (ev v (d+1)) = d+1
  hb : 1 ≤ ev v (d+1)
  hbd : ev v (d+1) ≠ d

theorem sv_lt_away {d a b : ℕ} (ha : a ≠ d) (hb : b ≠ d) :
    sv d a < sv d b ↔ a < b := by
  unfold sv; split_ifs <;> omega

end IG
