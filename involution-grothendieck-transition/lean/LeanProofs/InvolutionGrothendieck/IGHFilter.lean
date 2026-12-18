import LeanProofs.InvolutionGrothendieck.IGArcSix
import LeanProofs.InvolutionGrothendieck.IGFaceStep
import LeanProofs.InvolutionGrothendieck.IGKequal
import LeanProofs.InvolutionGrothendieck.IGTauOff

namespace IG
open IGF

theorem hdesc_filter {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) :
 HDesc N d v j = FilterAt (phiMinus N v j) d (ev v (d+1)) := by
  unfold HDesc FilterAt
  apply List.filter_congr
  intro g hg
  obtain ⟨i, hfi, hg'⟩ := (mem_phiMinus_free hF hA g).1 hg
  subst hg'
  obtain ⟨hnN, hv, hbig, hj1, hjk, hkn, hvj⟩ := hA
  obtain ⟨hi1, hij, hlt, _⟩ := hfi
  have hjd : j ≤ d := by omega
  by_cases hc : ev v i = d + 1
  · have hkd : k ≠ d := by
      intro h
      rw [hvj] at hlt
      omega
    have hjd' : j = d := by omega
    subst hjd'
    have hk : j + 1 < k := by
      rw [hvj] at hlt
      omega
    obtain ⟨h1, h2⟩ := arc_six (N := N) (i := i) (d := j) (k := k) hv hi1 hij hk (by omega) hc hvj
    have hev : ev v (j+1) = i := by
      have := ev_invol hv hi1 (by omega : i ≤ N)
      rw [hc] at this
      exact this
    rw [h1, h2, hev]
    have : i < j + 1 := by omega
    simp [this]
  · have hoff : ev (tau v i j) (d+1) = ev v (d+1) :=
      tau_ev_off hv (by omega) (by omega) (by omega) (by omega) (fun h => hc h.symm)
        (by rw [hvj]; exact fun h => he.2 h.symm)
    rw [hoff]

#print axioms hdesc_filter
end IG
