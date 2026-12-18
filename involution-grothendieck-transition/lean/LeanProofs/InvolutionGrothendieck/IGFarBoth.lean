import LeanProofs.InvolutionGrothendieck.IGMixStep
import LeanProofs.InvolutionGrothendieck.IGRegStep
import LeanProofs.InvolutionGrothendieck.IGFarBridge

namespace IG
open IGF

theorem far_minus {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w)
    (hc : FarChoice v d j k) (hF : FreeLaw N) :
    StepTD N d (KmFin N v j) (KmFin N w j) := by
  rcases hc with h | ⟨hk, hj, hfix⟩
  · exact regular_step D h hF
  · subst hk
    exact mixed_step ⟨D, hj, hfix⟩ hF

theorem far_cert {n N d j k : ℕ} {y : Inv} (hA : Admissible n N y j k)
    (hU : UA n y d) (hf : d+1 < j ∨ k < d) (hF : FreeLaw N)
    (hm : FarChoice (theta N d y) d j k)
    (hp : FarChoice (revI N (theta N d y)) (N-d) (N+1-k) (N+1-j)) :
    StepCert N d (theta N d y) (sv d j) (sv d k) := by
  obtain ⟨hA', D, D'⟩ := far_both hA hU hf
  have hjk : j ≤ k := hA.2.2.2.2.1
  have minus := far_minus D hm hF
  have minus' := far_minus D' hp hF
  have plus := far_mirror hA' hA D.hd D.hn hF minus'
  have h1 : j ≠ d := by omega
  have h2 : j ≠ d + 1 := by omega
  have h3 : k ≠ d := by omega
  have h4 : k ≠ d + 1 := by omega
  unfold StepCert
  dsimp only
  simp only [sv_fix_aux h1 h2,sv_fix_aux h3 h4,D.th]
  refine ⟨?_, ?_⟩
  · rw [if_neg (show ¬ (j=d ∨ k=d) by omega)]
    exact minus
  · rw [if_neg (show ¬ (j=d+1 ∨ k=d+1) by omega)]
    exact plus

end IG

#print axioms IG.far_cert
