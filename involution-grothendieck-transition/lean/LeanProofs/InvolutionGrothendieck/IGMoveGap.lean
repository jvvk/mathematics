import LeanProofs.InvolutionGrothendieck.IGSurvGap
import LeanProofs.InvolutionGrothendieck.IGSurv

namespace IG
open IGF

theorem gap_all {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k) (hd : 1 ≤ d) (hn : d < N) (hm : j = d ∨ k = d) (he : j ≠ d+1 ∧ k ≠ d+1) (hF : FreeLaw N) (hvd : ev v (d+1) < ev v d) : GapProfile N d v (HDesc N d v j) := by
  have hnN := hA.1
  have hv := hA.2.1
  have hjk := hA.2.2.2.2.1
  have hkn := hA.2.2.2.2.2.1
  have hvj := hA.2.2.2.2.2.2
  have hkN : k ≤ N := by omega
  have sr : ∀ p q, p ≤ N → q ≤ N →
      ((p,q) ∈ Rset N v (HDesc N d v j) ↔ SurvRegion v d j k p q) :=
    fun p q hp hq => surv_region hA hd hn hm he hF hp hq
  constructor
  · intro q hq hqd hnot _
    by_contra hcon
    push_neg at hcon
    exact surv_gap hv hd hn hjk hkN hm he hvj
      ((sr d q (by omega) hq).not.mp hnot)
      ((sr _ _ (by omega) hq).mp hcon.2)
      ((sr _ _ (by omega) hq).mp hcon.1)
  · intro hnot _
    by_cases hb : ev v (d+1) ≤ d
    · right
      refine ⟨hb, ?_⟩
      rw [sr d (d+1) (by omega) (by omega)]
      rintro ⟨i, ⟨_, h2, h3⟩, hw⟩
      rcases hw with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega
    · left
      refine ⟨by omega, ?_⟩
      rw [sr d (d-1) (by omega) (by omega)]
      rintro ⟨i, ⟨_, h2, h3⟩, hw⟩
      rcases hw with ⟨_,_,_,_⟩|⟨_,_,_,_⟩ <;> omega

#print axioms gap_all

end IG
