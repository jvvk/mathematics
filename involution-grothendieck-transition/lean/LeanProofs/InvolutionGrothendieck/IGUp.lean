import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFlip
import LeanProofs.InvolutionGrothendieck.IGJoin

open IGF

namespace IG

theorem up_data {n N j k d : ℕ} {y : Inv} (hA : Admissible n N y j k) (hU : UA n y d) :
    Admissible n N (theta N d y) (sv d j) (sv d k) ∧
    ev (theta N d y) (d + 1) < ev (theta N d y) d ∧
    susL N d (theta N d y) ≠ theta N d y ∧
    theta N d (theta N d y) = y := by
  have hnN : n < N := hA.1
  have hy : y ∈ allInvs N := hA.2.1
  obtain ⟨h1, h2, hasc, hn1, hn2⟩ := hU
  have hdN : d < N := by omega
  have hth : theta N d y = susL N d y :=
    theta_eq_susL_of_UA hy hnN ⟨h1, h2, hasc, hn1, hn2⟩
  have hw : theta N d y ∈ allInvs N := theta_mem hy h1 hdN
  have hv : ∀ i, 1 ≤ i → i ≤ N → ev (theta N d y) i = sv d (ev y (sv d i)) := by
    intro i a b
    rw [hth]
    exact ev_susL a b
  have hjt := join_transfer (n := n) (N := N) (d := d) (y := y) (v := theta N d y)
    (j := j) (k := k) h1 h2 hnN hw hv hA hasc
  refine ⟨hjt.1, (theta_flip_fwd hy h1 hdN).1 hasc, ?_, theta_invol hy h1 hdN⟩
  intro hf
  have e1 : susL N d (susL N d y) = y := susL_susL hy h1 hdN
  rw [hth] at hf
  rw [e1] at hf
  have hfix : susL N d y = y := hf.symm
  rcases (susL_fixed_iff hy h1 hdN).1 hfix with ⟨p, q⟩ | ⟨p, q⟩
  · exact hn1 ⟨p, q⟩
  · exact hn2 ⟨p, q⟩

#print axioms up_data

end IG
