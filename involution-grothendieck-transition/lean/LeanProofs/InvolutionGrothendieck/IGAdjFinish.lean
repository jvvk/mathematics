import LeanProofs.InvolutionGrothendieck.IGSelector
import LeanProofs.InvolutionGrothendieck.IGKequal
import LeanProofs.InvolutionGrothendieck.IGAdjActive
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

namespace IG

/-- Not compiled or checked. Two caveats:
(1) I read the "map hypothesis" as an assumption `hmap`, the membership iff, rather than something to derive.
(2) I added `hv : CutD d (ev v d) v`. `selector_TD` needs it and it cannot be derived from the supplied files.
I also assumed `Kminus N y j = Kset N y (phiMinus N y j)`, which I could not see. -/
theorem adj_D_from_witness {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d + 1 ∨ k = d + 1)
    (hdn : j ≠ d ∧ k ≠ d)
    (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (W : Witness N d (ev v d) v (phiMinus N v j))
    (hv : CutD d (ev v d) v)
    (hmap : ∀ g, g ∈ phiMinus N (theta N d v) (sv d j) ↔
      g ∈ (phiMinus N v j).map (theta N d)) :
    StepTD N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  have _ := hdesc
  have _ := hmark
  have _ := hdn
  have _ := hW
  have hvy : v ∈ allInvs N := hA.2.1
  have hj1 : 1 ≤ j := hA.2.2.2.1
  have hjk : j ≤ k := hA.2.2.2.2.1
  have hkn : k ≤ n := hA.2.2.2.2.2.1
  have hnN : n < N := hA.1
  have hH : ∀ h ∈ phiMinus N v j, h ∈ allInvs N := by
    intro g hg
    obtain ⟨i, hf, rfl⟩ := (mem_phiMinus_free hF hA g).1 hg
    exact tau_mem hvy hf.1 hf.2.1 (by omega)
  have hr := ev_range hvy (by omega : 1 ≤ d) (by omega : d ≤ N)
  have key := selector_TD W hvy hH hd1 hd2 hr.1 hr.2 hne hv
  have e := Kset_toFinset_congr (N := N) (v := theta N d v) hmap
  simp only [KmFin, Kminus]
  rw [e]
  exact key

#print axioms adj_D_from_witness

end IG
