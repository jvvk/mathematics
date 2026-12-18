import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGAsc
import LeanProofs.InvolutionGrothendieck.IGCover

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem theta_flip_asc {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    ev y d < ev y (d + 1) ↔ ev (theta N d y) (d + 1) < ev (theta N d y) d := by
  refine ⟨(theta_flip_fwd hy hd1 hd2).1, fun h => ?_⟩
  have := (theta_flip_fwd (theta_mem hy hd1 hd2) hd1 hd2).2 h
  rwa [theta_invol hy hd1 hd2] at this

theorem theta_flip_desc {N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hd1 : 1 ≤ d) (hd2 : d < N) :
    ev y (d + 1) < ev y d ↔ ev (theta N d y) d < ev (theta N d y) (d + 1) := by
  refine ⟨(theta_flip_fwd hy hd1 hd2).2, fun h => ?_⟩
  have := (theta_flip_fwd (theta_mem hy hd1 hd2) hd1 hd2).1 h
  rwa [theta_invol hy hd1 hd2] at this

theorem theta_eq_susL_of_UA {n N d : ℕ} {y : Inv} (hy : y ∈ allInvs N) (hn : n < N)
    (hu : UA n y d) : theta N d y = susL N d y := by
  obtain ⟨h1, h2, _, hn1, hn2⟩ := hu
  have h : ¬ susL N d y = y := by
    intro h
    rcases (susL_fixed_iff hy h1 (by omega)).1 h with ⟨p, q⟩ | ⟨p, q⟩
    · exact hn1 ⟨p, q⟩
    · exact hn2 ⟨p, q⟩
  unfold theta; rw [if_neg h]

#print axioms theta_flip_asc
#print axioms theta_flip_desc
#print axioms theta_eq_susL_of_UA

end IG
