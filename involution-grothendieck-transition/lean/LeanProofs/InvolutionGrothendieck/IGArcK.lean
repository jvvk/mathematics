import Mathlib
import LeanProofs.InvolutionGrothendieck.IGArcMove
import LeanProofs.InvolutionGrothendieck.IGFirstRank
import LeanProofs.InvolutionGrothendieck.IGRankMoves
import LeanProofs.InvolutionGrothendieck.IGLocalCases
import LeanProofs.InvolutionGrothendieck.IGWLocal

set_option maxHeartbeats 5000000

open IGF

namespace IG

theorem WForm.arcK {n N c j k : ℕ} {y : Inv} {G : List Inv} (hw : WForm n N c y)
    (hj : 1 ≤ j) (hjc : j ≤ c) (hk : k = n + 1 - j)
    (hG : ∀ v, v ∈ G ↔ v = tau y k (n + 1)) :
    (Kset N y G).toFinset = {y, tau y k (n + 1)} := by
  subst hk
  have hn := hw.2.1
  have h2c := hw.2.2.1
  have ea : ev y j = n + 1 - j := by
    have := hw.2.2.2 j hj (by omega)
    rw [if_pos (by omega), if_pos (by omega)] at this
    exact this
  have eb : ev y (n + 1 - j) = j := by
    have := hw.2.2.2 (n + 1 - j) (by omega) (by omega)
    rw [if_pos (by omega), if_pos (by omega)] at this
    omega
  have ec : ev y (n + 1) = n + 1 := by
    have := hw.2.2.2 (n + 1) (by omega) (by omega)
    rw [if_neg (by omega)] at this
    exact this
  obtain ⟨gm, ga, gd, gb, go⟩ := arc_move hw hj hjc
  have hab : j < n + 1 - j := by omega
  have hbd : n + 1 - j < n + 1 := by omega
  have hcase := bounded_rect_case2 N y (tau y (n + 1 - j) (n + 1)) hab hbd hj ea eb ec
    ga gb gd (fun s h1 h2 h3 h4 h5 => go s h1 h2 h3 h4 h5)
  refine Kset_single_toFinset hw.1 gm hG (fun p q hp hq => ?_) ?_
  · have := hcase p q hp
    omega
  · intro x hx hdom hcond
    have hloc := WForm.localA hw hx hj hjc rfl (fun p q hp hq hnot =>
      hcond p q hp hq (by
        have := hcase p q hp
        rw [if_neg hnot] at this
        omega))
    have hev' : ∀ i, 1 ≤ i → i < j → ev x i = ev y i :=
      fun i h1 h2 => hloc i h1 (by omega) (by omega) (by omega) (by omega)
    have hge := first_changed_le hw.1 hx hdom hj (by omega) hev'
    rw [ea] at hge
    exact local_three hx hw.1 gm hj hab hbd (by omega) ea eb ec ga gb gd hloc go hge

#print axioms WForm.arcK

end IG
