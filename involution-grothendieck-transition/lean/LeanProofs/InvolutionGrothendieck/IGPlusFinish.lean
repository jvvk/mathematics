import LeanProofs.InvolutionGrothendieck.IGSelector
import LeanProofs.InvolutionGrothendieck.IGKequal
import LeanProofs.InvolutionGrothendieck.IGAdjActive
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

namespace IG

theorem adj_plus_D_from_witness {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hmark : j = d ∨ k = d)
    (hdn : j ≠ d + 1 ∧ k ≠ d + 1)
    (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (W : Witness N d (ev v (d + 1) + 1) v (phiPlus N v k))
    (hmap : ∀ g, g ∈ phiPlus N (theta N d v) (sv d k) ↔
      g ∈ (phiPlus N v k).map (theta N d)) :
    StepTD N d (KpFin N v k) (KpFin N (theta N d v) (sv d k)) := by
  have _ := hW
  have hvy : v ∈ allInvs N := hA.2.1
  have hj1 : 1 ≤ j := hA.2.2.2.1
  have hjk : j ≤ k := hA.2.2.2.2.1
  have hkn : k ≤ n := hA.2.2.2.2.2.1
  have hnN : n < N := hA.1
  have hek := adm_ev_k hA
  have hH : ∀ h ∈ phiPlus N v k, h ∈ allInvs N := by
    intro g hg
    obtain ⟨l, hf, rfl⟩ := (mem_phiPlus_free hF hA g).1 hg
    exact tau_mem hvy (by omega) hf.1.2.1 hf.2
  have hr := ev_range hvy (by omega : 1 ≤ d) (by omega : d ≤ N)
  have hr1 := ev_range hvy (by omega : 1 ≤ d + 1) (by omega : d + 1 ≤ N)
  have hne : ev v (d + 1) ≠ d := by
    intro h
    have h2 : ev v d = d + 1 := by
      have := gen_ev_invol hvy (by omega : 1 ≤ d + 1) (by omega : d + 1 ≤ N)
      rw [h] at this
      exact this
    rcases hmark with hmark | hmark
    · have : k = d + 1 := by rw [← hA.2.2.2.2.2.2, hmark, h2]
      exact hdn.2 this
    · have : j = d + 1 := by rw [← hek, hmark, h2]
      exact hdn.1 this
  have hv : CutD d (ev v (d + 1) + 1) v := by
    unfold CutD
    omega
  have key := selector_TD W hvy hH hd1 hd2 (by omega) (by omega) (by omega) hv
  have e := Kset_toFinset_congr (N := N) (v := theta N d v) hmap
  simp only [KpFin, Kplus]
  rw [e]
  exact key

#print axioms adj_plus_D_from_witness

end IG
