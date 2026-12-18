import Mathlib
import LeanProofs.InvolutionGrothendieck.IGPullD
import LeanProofs.InvolutionGrothendieck.IGPullA
import LeanProofs.InvolutionGrothendieck.IGCut
import LeanProofs.InvolutionGrothendieck.IGAllDesc

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem selector_TD {N d t : ℕ} {v : Inv} {H : List Inv}
    (W : Witness N d t v H) (hvy : v ∈ allInvs N) (hH : ∀ h ∈ H, h ∈ allInvs N)
    (hd1 : 1 ≤ d) (hd2 : d < N) (ht1 : 1 ≤ t) (ht2 : t ≤ N) (ht : t ≠ d + 1)
    (hv : CutD d t v) :
    StepTD N d (Kset N v H).toFinset
      (Kset N (theta N d v) (H.map (theta N d))).toFinset := by
  have hc : ∀ h ∈ H, CutD d t h := desc_cutD_of_witness hd1 ht1 hv W
  have hmm : (H.map (theta N d)).map (theta N d) = H := by
    have key : List.map (theta N d ∘ theta N d) H = List.map id H :=
      List.map_congr_left (fun h hh => theta_invol (hH h hh) hd1 hd2)
    rw [List.map_map, key, List.map_id]
  have hvA : CutA d t (theta N d v) := (cutD_to_cutA hvy hd1 hd2 ht hv).2
  have hv'y : theta N d v ∈ allInvs N := theta_mem hvy hd1 hd2
  have hH'y : ∀ h ∈ H.map (theta N d), h ∈ allInvs N := by
    intro h' hh'
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hh'
    exact theta_mem (hH h hh) hd1 hd2
  have hH'A : ∀ h ∈ H.map (theta N d), CutA d t h := by
    intro h' hh'
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hh'
    exact (cutD_to_cutA (hH h hh) hd1 hd2 ht (hc h hh)).2
  have W' := witness_theta_D W hvy hH hd1 hd2 ht1 ht2 ht hv hc
  apply desc_stepTD hd1 hd2 ht
  · intro u hu
    have hx := List.mem_toFinset.1 hu
    exact ⟨(mem_Kset.1 hx).1, witness_cutD W hd1 hd2 ht1 ht2 ht hx hv⟩
  · intro u hu
    exact (mem_Kset.1 (List.mem_toFinset.1 hu)).1
  · intro u hu
    have hx := List.mem_toFinset.1 hu
    exact List.mem_toFinset.2
      (theta_mem_Kset (pullD hd1 hd2 ht) hd1 hd2 hvy hv hH hc hx
        (witness_cutD W hd1 hd2 ht1 ht2 ht hx hv))
  · intro u hu
    have hx := List.mem_toFinset.1 hu
    have hxA : CutA d t u := witness_cutA W' hd1 hd2 ht1 ht2 ht hx hvA
    have := theta_mem_Kset (pullA hd1 hd2 ht) hd1 hd2 hv'y hvA hH'y hH'A hx hxA
    rw [theta_invol hvy hd1 hd2, hmm] at this
    exact List.mem_toFinset.2 this

#print axioms selector_TD

end IG
