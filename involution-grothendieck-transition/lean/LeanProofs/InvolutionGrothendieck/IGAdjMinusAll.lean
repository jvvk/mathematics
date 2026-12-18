import LeanProofs.InvolutionGrothendieck.IGThresholdAll
import LeanProofs.InvolutionGrothendieck.IGMoveRegion
import LeanProofs.InvolutionGrothendieck.IGWindowSet
import LeanProofs.InvolutionGrothendieck.IGStripAll
import LeanProofs.InvolutionGrothendieck.IGMoveOf
import LeanProofs.InvolutionGrothendieck.IGMoveGap
import LeanProofs.InvolutionGrothendieck.IGBoxRows

namespace IG
open IGF

theorem adj_minus_all {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) (hW : Admissible n N (theta N d v) (sv d j) (sv d k)) (hvd : ev v (d+1) < ev v d) : StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  obtain ⟨D, hne⟩ := move_of hA hd hn hm he hW hvd
  apply adjBeta_of_profiles hA hd hn hm he hF hW hvd
  · intro p q hp hq
    rw [window_set hW hF hp hq, surv_region hA hd hn hm he hF hp hq, strip_all D hne hp hq]
    exact move_region D p q
  · have hasc : ev (theta N d v) d < ev (theta N d v) (d+1) :=
      (theta_flip_desc hA.2.1 hd hn).1 hvd
    apply box_rows hW hF hd hn
    · unfold sv
      split_ifs <;> omega
    · unfold sv
      split_ifs <;> omega
    · exact hasc
  · exact gap_all hA hd hn hm he hF hvd
  · have hp : d = j ∨ d = k := by omega
    exact threshold_all hA hF hp (by omega)

#print axioms adj_minus_all
end IG
