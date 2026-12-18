import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjCutLeft
import LeanProofs.InvolutionGrothendieck.IGAdjCutRight
import LeanProofs.InvolutionGrothendieck.IGMarkValue
import LeanProofs.InvolutionGrothendieck.IGAdjMap
import LeanProofs.InvolutionGrothendieck.IGAdjFinish

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adjD {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d + 1 ∨ k = d + 1)
    (hdn : j ≠ d ∧ k ≠ d)
    (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k)) :
    StepTD N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  have hA0 := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA0
  obtain ⟨hdj, hdk⟩ := hdn
  have hr := ev_range hv (by omega : 1 ≤ d) (by omega : d ≤ N)
  have hW0 : Witness N d (ev v d) v (phiMinus N v j) := by
    intro h hh p hp1 hp2
    obtain ⟨i, hi, rfl⟩ := (mem_phiMinus_free hF hA h).1 hh
    by_cases hj : j = d + 1
    · exact adj_cut_left hA hdesc hj hi p (by omega)
    · have hk : k = d + 1 := hmark.resolve_left hj
      have hjd : j < d := by omega
      have hlt : ev v i < k := by
        have := hi.2.2.1
        rw [hev] at this
        exact this
      have hgk := mark_value hv hi.1 hi.2.1 (by omega) (by omega) hev hlt
      exact adj_cut_right hA hk hjd hd1 hd2 hdesc hne i hi hgk p hp1 hp2
  have hvC : CutD d (ev v d) v := by
    have hd : d - 1 + 1 = d := by omega
    have a := crk_succ v (d - 1) (ev v d - 1)
    have b := crk_succ v d (ev v d - 1)
    rw [hd] at a
    unfold CutD
    split_ifs at a b ⊢ <;> omega
  have hc : ∀ g ∈ phiMinus N v j, CutD d (ev v d) g := by
    intro g hg
    have e0 := hW0 g hg (d - 1) (by omega) (by omega)
    have e1 := hW0 g hg d (by omega) (by omega)
    have e2 := hW0 g hg (d + 1) (by omega) (by omega)
    have hd : d - 1 + 1 = d := by omega
    have a := crk_succ g (d - 1) (ev v d - 1)
    have b := crk_succ g d (ev v d - 1)
    have a' := crk_succ v (d - 1) (ev v d - 1)
    have b' := crk_succ v d (ev v d - 1)
    rw [hd] at a a'
    unfold CutD at *
    split_ifs at a b a' b' <;> omega
  have hmap := adj_map hF hA hW hd1 hd2 hdesc hne hmark ⟨hdj, hdk⟩ hc
  exact adj_D_from_witness hA hd1 hd2 hdesc hne hmark ⟨hdj, hdk⟩ hF hW hW0 hvC hmap

#print axioms adjD

end IG
