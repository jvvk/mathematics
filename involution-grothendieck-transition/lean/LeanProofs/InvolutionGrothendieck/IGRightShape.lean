import Mathlib
import LeanProofs.InvolutionGrothendieck.IGAscFree
import LeanProofs.InvolutionGrothendieck.IGFlip

open IGF

set_option maxHeartbeats 5000000

namespace IG

/-- Invariant for the left-to-right sweep from `k`. -/
def RP (y : Inv) (j k m : ℕ) : Prop :=
  ev y m < j ∨ (m = k ∧ ev y m = j) ∨
    (j = k ∧ ∀ i, k ≤ i → i ≤ m → ev y i = i)

/-- Dual ascent-free interval: if there are no usable ascents on `[k,d)` and
`j ≤ y(d)`, then `j = k` and `[k,d]` is fixed pointwise. -/
theorem dual_interval {n N : ℕ} {y : Inv} {j k d : ℕ}
    (hA : Admissible n N y j k) (hkd : k < d) (hdn : d < n)
    (hno : ∀ e, k ≤ e → e < d → ¬ UA n y e) (hj : j ≤ ev y d) :
    j = k ∧ ∀ i, k ≤ i → i ≤ d → ev y i = i := by
  have hmk : ev y k = j := Adm_mark_inv hA
  obtain ⟨hnN, hy, _, hj1, hjk, hkn, _⟩ := hA
  have step : ∀ m, k ≤ m → m < d → RP y j k m → RP y j k (m + 1) := by
    intro m h1 h2 hP
    have hne : ev y m ≠ ev y (m + 1) := fun h => by
      have := ev_inj hy (by omega) (by omega) (by omega) (by omega) h
      omega
    unfold RP at hP ⊢
    rcases lt_or_gt_of_ne hne with hl | hg
    · have hf := asc_fixed (by omega) (by omega) (hno m h1 h2) hl
      rcases hP with h | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · omega
      · right; right
        refine ⟨by omega, ?_⟩
        intro i hi1 hi2
        have hh : i = m ∨ i = m + 1 := by omega
        rcases hh with hh | hh
        · rw [hh]; exact hf.1
        · rw [hh]; exact hf.2
      · right; right
        refine ⟨h3, ?_⟩
        intro i hi1 hi2
        rcases Nat.lt_or_ge i (m + 1) with hlt | hge
        · exact h4 i hi1 (by omega)
        · have hh : i = m + 1 := by omega
          rw [hh]; exact hf.2
    · rcases hP with h | ⟨h3, h4⟩ | ⟨h3, h4⟩
      · left; omega
      · left; omega
      · left
        by_contra hc
        push_neg at hc
        have hm := h4 m h1 le_rfl
        have hr := ev_range hy (a := m + 1) (by omega) (by omega)
        have e := h4 (ev y (m + 1)) (by omega) (by omega)
        have e2 := ev_invol hy (a := m + 1) (by omega) (by omega)
        omega
  have key : ∀ t, k + t ≤ d → RP y j k (k + t) := by
    intro t
    induction t with
    | zero =>
      intro _
      unfold RP
      exact Or.inr (Or.inl ⟨rfl, hmk⟩)
    | succ t ih =>
      intro ht
      exact step (k + t) (by omega) (by omega) (ih (by omega))
  have hd := key (d - k) (by omega)
  rw [show k + (d - k) = d by omega] at hd
  unfold RP at hd
  rcases hd with h | ⟨h, _⟩ | h
  · omega
  · omega
  · exact h

theorem right_shape {n N d : ℕ} {y : Inv} {j k : ℕ}
    (hA : Admissible n N y j k) (hkd : k < d) (hd : UA n y d)
    (hno : ∀ e, k ≤ e → e < d → ¬ UA n y e) :
    (ev y d < j ∧ ev (theta N d y) (d + 1) < j) ∨
    (j = k ∧ (∀ i, k ≤ i → i ≤ d → ev y i = i) ∧ d + 1 < ev y (d + 1) ∧
      ev (theta N d y) (d + 1) = d + 1 ∧
      ev (theta N d y) d = ev y (d + 1)) := by
  have hdual := fun h => dual_interval hA hkd (hd.2.1) hno h
  have hv : theta N d y = susL N d y := theta_eq_susL_of_UA hA.2.1 hA.1 hd
  obtain ⟨hnN, hy, _, hj1, hjk, hkn, _⟩ := hA
  obtain ⟨hd1, hdn, hasc, hn1, hn2⟩ := hd
  have hdN : d < N := by omega
  have s1 : sv d d = d + 1 := by simp [sv]
  have s2 : sv d (d + 1) = d := by simp [sv]
  by_cases h : ev y d < j
  · left
    refine ⟨h, ?_⟩
    rw [hv, ev_susL (d := d) (u := y) (a := d + 1) (by omega) (by omega), s2]
    unfold sv
    split_ifs <;> omega
  · right
    push_neg at h
    obtain ⟨hjk', hf⟩ := hdual h
    have hyd : ev y d = d := hf d (by omega) le_rfl
    have hne : ev y (d + 1) ≠ d + 1 := fun h' => hn1 ⟨hyd, h'⟩
    refine ⟨hjk', hf, by omega, ?_, ?_⟩
    · rw [hv, ev_susL (d := d) (u := y) (a := d + 1) (by omega) (by omega), s2, hyd, s1]
    · rw [hv, ev_susL (d := d) (u := y) (a := d) (by omega) (by omega), s1]
      unfold sv
      split_ifs <;> omega

#print axioms dual_interval
#print axioms right_shape

end IG
