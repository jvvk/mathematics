-- IGStepSets.lean
import Mathlib
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGCore

open IGF

namespace IG

theorem stepTD_of_sets {N d : ℕ} {T U : Finset Inv}
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hT : ∀ x ∈ T, x ∈ allInvs N) (hU : ∀ u ∈ U, u ∈ allInvs N)
    (hflip : ∀ x ∈ allInvs N,
      ev (theta N d x) (d+1) < ev (theta N d x) d ↔ ev x d < ev x (d+1))
    (hi : ∀ x ∈ T, ev x d < ev x (d+1) → theta N d x ∈ T)
    (hii : ∀ u ∈ U, ev u d < ev u (d+1))
    (hiii : ∀ x ∈ allInvs N, ev x (d+1) < ev x d →
      (theta N d x ∈ U ↔ (x ∈ T ∧ theta N d x ∉ T))) :
    StepTD N d T U := by
  refine ⟨hi, ?_⟩
  ext w
  simp only [Finset.mem_image, Finset.mem_filter, Desc]
  constructor
  · rintro ⟨x, ⟨⟨hxT, hxd⟩, hxn⟩, rfl⟩
    exact (hiii x (hT x hxT) hxd).2 ⟨hxT, hxn⟩
  · intro hw
    have hwa := hii w hw
    have hwm := hU w hw
    have hdesc : ev (theta N d w) (d+1) < ev (theta N d w) d := (hflip w hwm).2 hwa
    have hxm := theta_mem hwm hd1 hd2
    have hθx : theta N d (theta N d w) = w := theta_invol hwm hd1 hd2
    have h3 := hiii _ hxm hdesc
    rw [hθx] at h3
    obtain ⟨hxT, hnot⟩ := h3.1 hw
    refine ⟨theta N d w, ⟨⟨hxT, hdesc⟩, ?_⟩, hθx⟩
    rw [hθx]
    exact hnot

theorem stepTDb_of_sets {N d : ℕ} {T U : Finset Inv}
    (hd1 : 1 ≤ d) (hd2 : d < N)
    (hU : ∀ u ∈ U, u ∈ allInvs N)
    (hflip : ∀ x ∈ allInvs N,
      ev (theta N d x) (d+1) < ev (theta N d x) d ↔ ev x d < ev x (d+1))
    (hst : ∀ u ∈ U, theta N d u ∈ U)
    (hD : Desc N d T = Desc N d U) :
    StepTDb N d T U := by
  unfold StepTDb
  rw [hD]
  ext u
  simp only [Finset.mem_union, Finset.mem_image, Desc, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨x, ⟨hx, _⟩, rfl⟩)
    · exact h
    · exact hst x hx
  · intro hu
    rcases lt_trichotomy (ev u d) (ev u (d+1)) with h | h | h
    · right
      exact ⟨theta N d u, ⟨hst u hu, (hflip u (hU u hu)).2 h⟩,
        theta_invol (hU u hu) hd1 hd2⟩
    · exfalso
      have := ev_inj (hU u hu) hd1 (by omega) (by omega) (by omega) h
      omega
    · left
      exact ⟨hu, h⟩

#print axioms stepTD_of_sets
#print axioms stepTDb_of_sets

end IG
