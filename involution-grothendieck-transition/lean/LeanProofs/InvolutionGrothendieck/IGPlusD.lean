import LeanProofs.InvolutionGrothendieck.IGPlusCut
import LeanProofs.InvolutionGrothendieck.IGPlusMap
import LeanProofs.InvolutionGrothendieck.IGPlusFinish
import LeanProofs.InvolutionGrothendieck.IGAllDesc

open IGF
namespace IG

theorem adjPlusD {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d ∨ k = d)
    (hdn : j ≠ d + 1 ∧ k ≠ d + 1)
    (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k)) :
    StepTD N d (KpFin N v k) (KpFin N (theta N d v) (sv d k)) := by
  have W : Witness N d (ev v (d + 1) + 1) v (phiPlus N v k) := by
    intro g hg p _ hp
    obtain ⟨l, hl, rfl⟩ := (mem_phiPlus_free hF hA g).1 hg
    exact adj_plus_cut hA hd1 hd2 hdesc hne hmark hdn l hl p hp
  have hv : CutD d (ev v (d + 1) + 1) v := by unfold CutD; omega
  have hc := desc_cutD_of_witness hd1 (by omega) hv W
  exact adj_plus_D_from_witness hA hd1 hd2 hdesc hmark hdn hF hW W
    (adj_plus_map hF hA hW hd1 hd2 hdesc hne hmark hdn hc)

#print axioms adjPlusD
end IG
