import LeanProofs.InvolutionGrothendieck.IGAdjPlusAll
import LeanProofs.InvolutionGrothendieck.IGAdjD
import LeanProofs.InvolutionGrothendieck.IGPlusD
import LeanProofs.InvolutionGrothendieck.IGRemaining
import LeanProofs.InvolutionGrothendieck.IGUp
open IGF
namespace IG

theorem adjacent_cert {n N j k d : ℕ} {y : Inv} (hF : FreeLaw N)
    (hA : Admissible n N y j k) (hU : UA n y d) (hm : Meets d j k) :
    StepCert N d (theta N d y) (sv d j) (sv d k) := by
  have hd := hU.1
  have hn := lt_trans hU.2.1 hA.1
  obtain ⟨hV,hdesc,hne,hback⟩ := up_data hA hU
  have hW : Admissible n N (theta N d (theta N d y)) (sv d (sv d j)) (sv d (sv d k)) := by
    rw [hback,sv_invol,sv_invol]
    exact hA
  have hv := hV.2.1
  have hnot : ev (theta N d y) d ≠ d+1 := by
    intro e
    have f := ev_invol hv hd hn.le
    rw [e] at f
    exact hne ((susL_fixed_iff hv hd hn).2 (Or.inr ⟨e,f⟩))
  have hvj := hV.2.2.2.2.2.2
  have hvk := adm_ev_k hV
  have heither : (sv d j = d ∨ sv d k = d) ∨ (sv d j = d+1 ∨ sv d k = d+1) := by
    unfold Meets at hm
    unfold sv
    split_ifs <;> omega
  unfold StepCert
  dsimp only
  by_cases h : sv d j = d ∨ sv d k = d
  · have he : sv d j ≠ d+1 ∧ sv d k ≠ d+1 := by
      by_contra hbad
      apply hnot
      rcases h with e|e
      · rw [e] at hvj; omega
      · rw [e] at hvk; omega
    rw [if_pos h, if_neg (show ¬ (sv d j = d+1 ∨ sv d k = d+1) by omega)]
    exact ⟨adj_minus_all hV hd hn h he hF hW hdesc,
      adjPlusD hV hd hn hdesc hnot h he hF hW⟩
  · have he := heither.resolve_left h
    have hd' : sv d j ≠ d ∧ sv d k ≠ d := by omega
    rw [if_neg h,if_pos he]
    exact ⟨adjD hV hd hn hdesc hnot he hd' hF hW,
      adj_plus_all hV hd hn he hd' hW hdesc hF⟩

#print axioms adjacent_cert
end IG
