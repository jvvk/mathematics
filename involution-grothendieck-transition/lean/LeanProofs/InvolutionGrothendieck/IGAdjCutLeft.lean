import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAdjSupport
import LeanProofs.InvolutionGrothendieck.IGAdjWitness
import LeanProofs.InvolutionGrothendieck.IGTauComplete

open IGF

set_option maxHeartbeats 5000000

namespace IG

/-- `tau y i j` maps the support `{i, j, y i, y j}` into itself. -/
theorem tau_support_closed {N i j r : ℕ} {y : Inv} (hy : y ∈ allInvs N)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ N)
    (hr : r = i ∨ r = j ∨ r = ev y i ∨ r = ev y j) :
    ev (tau y i j) r = i ∨ ev (tau y i j) r = j ∨
      ev (tau y i j) r = ev y i ∨ ev (tau y i j) r = ev y j := by
  have hg := tau_mem hy hi hij hj
  have hr1N : 1 ≤ r ∧ r ≤ N := by
    rcases hr with h | h | h | h <;> rw [h] <;>
      first | omega | exact ev_range hy (by omega) (by omega)
  have hS : ev y r = i ∨ ev y r = j ∨ ev y r = ev y i ∨ ev y r = ev y j := by
    rcases hr with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · left; exact ev_invol hy (by omega) (by omega)
    · right; left; exact ev_invol hy (by omega) (by omega)
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2, c3, c4⟩ := hc
  obtain ⟨hb1, hbN⟩ := ev_range hg hr1N.1 hr1N.2
  obtain ⟨e1, _⟩ := tau_off hy hb1 hbN c1 c2 c3 c4
  have h3 := ev_invol hg hr1N.1 hr1N.2
  rw [e1] at h3
  have h4 := ev_invol hy hb1 hbN
  rw [h3] at h4
  rw [← h4] at c1 c2 c3 c4
  rcases hS with h | h | h | h
  · exact c1 h
  · exact c2 h
  · exact c3 h
  · exact c4 h

theorem adj_cut_left {n N d j k i : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hdesc : ev v (d + 1) < ev v d) (hj : j = d + 1) (hi : FreeIn v i j) :
    ∀ p, p ≤ d + 1 →
      crk (tau v i j) p (ev v d - 1) = crk v p (ev v d - 1) := by
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA
  obtain ⟨hi1, hij, hlt, _⟩ := hi
  subst hj
  have hk : k < ev v d := by rw [hev] at hdesc; exact hdesc
  have hik : ev v i < k := by rw [hev] at hlt; exact hlt
  intro p hp
  apply crk_eq_of_agree
  intro a h1 h2
  by_cases hs : a = i ∨ a = d + 1 ∨ a = ev v i ∨ a = ev v (d + 1)
  · have hvlt : ev v a < ev v d := by
      rcases hs with h | h | h | h
      · rw [h]; omega
      · rw [h, hev]; omega
      · rw [h, ev_invol hv hi1 (by omega)]; omega
      · rw [h, ev_invol hv (by omega) (by omega)]; omega
    have hg := tau_support_closed hv hi1 hij (by omega) hs
    rw [hev] at hg
    constructor <;> intro h <;> omega
  · push_neg at hs
    obtain ⟨s1, s2, s3, s4⟩ := hs
    rw [tau_ev_off hv h1 (by omega) s1 s2 s3 s4]

#print axioms tau_support_closed
#print axioms adj_cut_left

end IG
