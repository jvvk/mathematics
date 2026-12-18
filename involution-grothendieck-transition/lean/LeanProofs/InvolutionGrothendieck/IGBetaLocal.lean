import LeanProofs.InvolutionGrothendieck.IGBetaReduction
import LeanProofs.InvolutionGrothendieck.IGLiftFull
import LeanProofs.InvolutionGrothendieck.IGAlphaPair
import LeanProofs.InvolutionGrothendieck.IGGapFinish
import LeanProofs.InvolutionGrothendieck.IGHFilter
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

namespace IG

theorem adjBeta_local {n N d j k : ℕ} {v : Inv}
    (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N)
    (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N)
    (hW : Admissible n N (theta N d v) (sv d j) (sv d k))
    (hvd : ev v (d + 1) < ev v d)
    (hR : ∀ p q, p ≤ N → q ≤ N →
      ((p, q) ∈ Rset N (theta N d v) (phiMinus N (theta N d v) (sv d j)) ↔
        ((p, q) ∈ Rset N v (HDesc N d v j) ∨
          crk v p q ≠ crk (theta N d v) p q)))
    (hprof : RowProfile N d (theta N d v) (phiMinus N (theta N d v) (sv d j)))
    (hgap : GapProfile N d v (HDesc N d v j))
    (h1 : (d, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j))
    (h2 : (d+1, ev v (d+1) - 1) ∉ Rset N v (phiMinus N v j))
    (ht : ThresholdFace N v (phiMinus N v j) d (ev v (d+1))) :
    StepTDb N d (KmFin N v j) (KmFin N (theta N d v) (sv d j)) := by
  have key : ∀ {y : Inv} {a b : ℕ}, Admissible n N y a b → ∀ g ∈ phiMinus N y a, g ∈ allInvs N := by
    intro y a b hy g hg
    rw [mem_phiMinus_free hF hy] at hg
    obtain ⟨i, hfi, rfl⟩ := hg
    have haN : a ≤ N := le_trans (le_trans hy.2.2.2.2.1 hy.2.2.2.2.2.1) hy.1.le
    exact tau_mem hy.2.1 hfi.1 hfi.2.1 haN
  have hv : v ∈ allInvs N := hA.2.1
  have hdesc := hdesc_filter hA hd hn hm he hF
  have hphi := key hA
  have hH : ∀ g ∈ HDesc N d v j, g ∈ allInvs N := by
    intro g hg
    rw [hdesc] at hg
    unfold FilterAt at hg
    exact hphi g (List.mem_of_mem_filter hg)
  refine adjBeta_of_lifting hd hn hv hvd (lift_rank hd hn)
    (fun x hx hdx p q hp hq => crk_theta_le_desc hx hd hn hdx hp hq)
    hR
    (fun x hx hdx hdom heq => remove_cross hd hn hv hx hH hvd hgap hdom heq)
    (b2_of_face hv hd hn h1 h2 hdesc ht) ?_
  intro u hu ha
  rw [mem_KmFin_Kset] at hu ⊢
  exact alpha_pair hW.2.1 (key hW) hd hn hprof hu ha

#print axioms adjBeta_local

end IG
