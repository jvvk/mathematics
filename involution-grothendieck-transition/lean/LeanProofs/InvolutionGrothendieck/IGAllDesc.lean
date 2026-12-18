-- IGAllDesc.lean
import Mathlib
import LeanProofs.InvolutionGrothendieck.IGSelectRows
import LeanProofs.InvolutionGrothendieck.IGFlip

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem desc_cutD_desc {d t : ℕ} {u : Inv} (h : CutD d t u) :
    ev u (d + 1) < ev u d := by
  unfold CutD at h; omega

theorem desc_U_asc {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1)
    {T U : Finset Inv}
    (hT : ∀ u ∈ T, u ∈ allInvs N ∧ CutD d t u)
    (hU : ∀ u ∈ U, u ∈ allInvs N)
    (hUT : ∀ u ∈ U, theta N d u ∈ T) :
    ∀ u ∈ U, ev u d < ev u (d + 1) := by
  intro u hu
  obtain ⟨hm, hc⟩ := hT _ (hUT u hu)
  have h := (cutD_to_cutA hm hd1 hd2 ht hc).2
  rw [theta_invol (hU u hu) hd1 hd2] at h
  unfold CutA at h
  omega

theorem desc_stepTD {N d t : ℕ} (hd1 : 1 ≤ d) (hd2 : d < N) (ht : t ≠ d + 1)
    {T U : Finset Inv}
    (hT : ∀ u ∈ T, u ∈ allInvs N ∧ CutD d t u)
    (hU : ∀ u ∈ U, u ∈ allInvs N)
    (hTU : ∀ u ∈ T, theta N d u ∈ U)
    (hUT : ∀ u ∈ U, theta N d u ∈ T) :
    StepTD N d T U := by
  have hasc := desc_U_asc hd1 hd2 ht hT hU hUT
  unfold StepTD
  constructor
  · intro u hu hlt
    have := desc_cutD_desc (hT u hu).2
    omega
  · ext w
    simp only [Finset.mem_image, Finset.mem_filter, Desc]
    constructor
    · rintro ⟨u, ⟨⟨huT, _⟩, _⟩, rfl⟩
      exact hTU u huT
    · intro hw
      refine ⟨theta N d w, ⟨⟨hUT w hw, desc_cutD_desc (hT _ (hUT w hw)).2⟩, ?_⟩,
        theta_invol (hU w hw) hd1 hd2⟩
      rw [theta_invol (hU w hw) hd1 hd2]
      intro hwT
      have h1 := desc_cutD_desc (hT w hwT).2
      have h2 := hasc w hw
      omega

theorem desc_cutD_of_witness {d t : ℕ} {v : Inv} {H : List Inv}
    (hd1 : 1 ≤ d) (ht1 : 1 ≤ t) (hv : CutD d t v)
    (hw : ∀ h ∈ H, ∀ p, d - 1 ≤ p → p ≤ d + 1 →
      crk h p (t - 1) = crk v p (t - 1)) :
    ∀ h ∈ H, CutD d t h := by
  intro h hh
  have a := hw h hh d (by omega) (by omega)
  have b := hw h hh (d + 1) (by omega) le_rfl
  have c := hw h hh (d - 1) le_rfl (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hs : e + 1 - 1 = e := by omega
  rw [hs] at c
  have s1 := crk_succ h e (t - 1)
  have s2 := crk_succ v e (t - 1)
  have s3 := crk_succ h (e + 1) (t - 1)
  have s4 := crk_succ v (e + 1) (t - 1)
  unfold CutD at hv ⊢
  split_ifs at s1 s2 s3 s4 <;> omega

#print axioms desc_U_asc
#print axioms desc_stepTD
#print axioms desc_cutD_of_witness

end IG
