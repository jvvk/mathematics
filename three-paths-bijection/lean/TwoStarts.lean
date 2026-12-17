import Mathlib

namespace TwoStarts

/-- Position `k` (after `k` steps) is good if, reading from it around the circle
(heights `H i - H k` for `i > k`, then `2 + H i - H k` after wrapping),
all heights are positive. -/
def Good (H : ℕ → ℤ) (N k : ℕ) : Prop :=
  k < N ∧ (∀ i, k < i → i ≤ N → H k < H i) ∧ (∀ i, i ≤ k → H k < 2 + H i)

/-- Two good starts: they are the last occurrence of the minimum of `H` on `[0,N)`
and the last occurrence of minimum + 1. -/
theorem two_good (H : ℕ → ℤ) (N : ℕ) (h0 : H 0 = 0) (hN : H N = 2)
    (hs : ∀ k, k < N → H (k+1) ≤ H k + 1) (hpos : 0 < N) :
    ∃ i j, i ≠ j ∧ ∀ k, Good H N k ↔ k = i ∨ k = j := by
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image (Finset.range N) H
    ⟨0, by simp [hpos]⟩
  obtain ⟨k0, hk0S, hk0max⟩ := Finset.exists_max_image
    ((Finset.range N).filter (fun x => H x = H a)) (fun x => x)
    ⟨a, by simp [Finset.mem_range] at ha ⊢; exact ha⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hk0S
  obtain ⟨hk0N, hk0v⟩ := hk0S
  have hmin : ∀ x, x < N → H k0 ≤ H x := by
    intro x hx
    have := hamin x (Finset.mem_range.2 hx)
    omega
  have hlast : ∀ x, k0 < x → x < N → H k0 < H x := by
    intro x h1 h2
    refine lt_of_le_of_ne (hmin x h2) ?_
    intro h
    have := hk0max x (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨h2, by omega⟩)
    omega
  have hm0 : H k0 ≤ 0 := by have := hmin 0 hpos; omega
  have hk01 : k0 + 1 < N := by
    by_contra hc
    have : k0 + 1 = N := by omega
    have h := hs k0 hk0N
    rw [this] at h
    omega
  have hv1 : H (k0+1) = H k0 + 1 := by
    have := hlast (k0+1) (by omega) hk01
    have := hs k0 hk0N
    omega
  obtain ⟨k1, hk1S, hk1max⟩ := Finset.exists_max_image
    ((Finset.range N).filter (fun x => H x = H k0 + 1)) (fun x => x)
    ⟨k0+1, by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hk01, hv1⟩⟩
  have hk1ge : k0 + 1 ≤ k1 :=
    hk1max (k0+1) (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hk01, hv1⟩)
  simp only [Finset.mem_filter, Finset.mem_range] at hk1S
  obtain ⟨hk1N, hk1v⟩ := hk1S
  have hlast1 : ∀ x, k1 < x → x < N → H x ≠ H k0 + 1 := by
    intro x h1 h2 h
    have := hk1max x (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨h2, h⟩)
    omega
  refine ⟨k0, k1, ?_, ?_⟩
  · intro h; subst h; omega
  · intro k
    constructor
    · rintro ⟨hk, h1, h2⟩
      have hkm := hmin k hk
      have hle : H k ≤ H k0 + 1 := by
        rcases lt_or_ge k k0 with h | h
        · have := h1 k0 h hk0N.le; omega
        · have := h2 k0 h; omega
      rcases eq_or_lt_of_le hkm with he | hlt
      · left
        rcases lt_trichotomy k k0 with h | h | h
        · have := h1 k0 h hk0N.le; omega
        · exact h
        · have := hlast k h hk; omega
      · right
        have hv : H k = H k0 + 1 := by omega
        have hkk : k ≤ k1 :=
          hk1max k (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hk, hv⟩)
        rcases lt_or_eq_of_le hkk with h | h
        · have := h1 k1 h hk1N.le; omega
        · exact h
    · rintro (rfl | rfl)
      · refine ⟨hk0N, ?_, ?_⟩
        · intro i hi hiN
          rcases lt_or_eq_of_le hiN with h | h
          · exact hlast i hi h
          · subst h; omega
        · intro i hi
          have := hmin i (by omega); omega
      · refine ⟨hk1N, ?_, ?_⟩
        · intro i hi hiN
          rcases lt_or_eq_of_le hiN with h | h
          · have h3 := hlast1 i hi h
            have h4 := hlast i (by omega) h
            omega
          · subst h; omega
        · intro i hi
          have := hmin i (by omega); omega

#print axioms two_good

end TwoStarts
