import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFreeTop
import LeanProofs.InvolutionGrothendieck.IGThetaPerm

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem sv_of_ne {d x : ℕ} (h1 : x ≠ d) (h2 : x ≠ d + 1) : sv d x = x := by
  unfold sv; rw [if_neg h1, if_neg h2]

theorem sv_dd (d : ℕ) : sv d d = d + 1 := by simp [sv]

theorem sv_de (d : ℕ) : sv d (d + 1) = d := by simp [sv]

theorem adj_free {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d + 1 ∨ k = d + 1)
    (hdn : j ≠ d ∧ k ≠ d) :
    ∀ i, FreeIn v i j ↔ FreeIn (theta N d v) i (sv d j) := by
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA
  have hmk := Adm_mark_inv hA'
  have hinv : ∀ a, 1 ≤ a → a ≤ n → ev v (ev v a) = a :=
    fun a h1 h2 => Adm_invol hA' h1 h2
  have hs : susL N d v ≠ v := by
    intro h
    rcases (susL_fixed_iff hv hd1 hd2).1 h with ⟨p, q⟩ | ⟨p, q⟩ <;> omega
  have hθ : theta N d v = susL N d v := by
    unfold theta; rw [if_neg hs]
  have hw : ∀ a, 1 ≤ a → a ≤ N →
      ev (theta N d v) a = sv d (ev v (sv d a)) := by
    intro a h1 h2
    rw [hθ]
    exact ev_susL h1 h2
  have hdn1 : d + 1 ≤ n := by omega
  by_cases hj : j = d + 1
  · subst hj
    rw [sv_de]
    have hne' : ∀ a, 1 ≤ a → a < d → ev v a ≠ d ∧ ev v a ≠ d + 1 := by
      intro a h1 h2
      have h := hinv a h1 (by omega)
      constructor
      · intro hx; rw [hx] at h; omega
      · intro hx; rw [hx] at h; omega
    have hwa : ∀ a, 1 ≤ a → a < d → ev (theta N d v) a = ev v a := by
      intro a h1 h2
      obtain ⟨x, y⟩ := hne' a h1 h2
      rw [hw a h1 (by omega), sv_of_ne (d := d) (x := a) (by omega) (by omega),
        sv_of_ne x y]
    have hwd : ev (theta N d v) d = sv d k := by
      rw [hw d hd1 (by omega), sv_dd, hev]
    have hsk : (k = d + 1 ∧ sv d k = d) ∨ (d + 1 < k ∧ sv d k = k) := by
      rcases Nat.eq_or_lt_of_le hjk with h | h
      · left
        exact ⟨h.symm, by rw [← h]; exact sv_de d⟩
      · right
        exact ⟨h, sv_of_ne (by omega) (by omega)⟩
    intro i
    unfold FreeIn
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hid : i < d := by
        by_contra hc
        have hie : i = d := by omega
        rw [hie] at h3
        omega
      have wi := hwa i h1 hid
      have ne1 := hne' i h1 hid
      refine ⟨h1, hid, by omega, ?_⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      have ws := hwa s (by omega) hs2
      have ne2 := hne' s (by omega) hs2
      exact h4 ⟨s, hs1, by omega, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have wi := hwa i h1 h2
      have ne1 := hne' i h1 h2
      refine ⟨h1, by omega, by omega, ?_⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      by_cases hsd : s = d
      · rw [hsd] at hs4; omega
      · have hs' : s < d := by omega
        have ws := hwa s (by omega) hs'
        have ne2 := hne' s (by omega) hs'
        exact h4 ⟨s, hs1, hs', by omega, by omega⟩
  · have hk : k = d + 1 := by omega
    subst hk
    have hjd : j < d := by omega
    have sj : sv d j = j := sv_of_ne (by omega) (by omega)
    rw [sj]
    have hne' : ∀ a, 1 ≤ a → a < j → ev v a ≠ d ∧ ev v a ≠ d + 1 := by
      intro a h1 h2
      have h := hinv a h1 (by omega)
      constructor
      · intro hx; rw [hx] at h; omega
      · intro hx; rw [hx] at h; omega
    have hwa : ∀ a, 1 ≤ a → a < j → ev (theta N d v) a = ev v a := by
      intro a h1 h2
      obtain ⟨x, y⟩ := hne' a h1 h2
      rw [hw a h1 (by omega), sv_of_ne (d := d) (x := a) (by omega) (by omega),
        sv_of_ne x y]
    have hwj : ev (theta N d v) j = d := by
      rw [hw j hj1 (by omega), sj, hev, sv_de]
    intro i
    unfold FreeIn
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have wi := hwa i h1 h2
      have ne1 := hne' i h1 h2
      refine ⟨h1, h2, by omega, ?_⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      have ws := hwa s (by omega) hs2
      have ne2 := hne' s (by omega) hs2
      exact h4 ⟨s, hs1, hs2, by omega, by omega⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have wi := hwa i h1 h2
      have ne1 := hne' i h1 h2
      refine ⟨h1, h2, by omega, ?_⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      have ws := hwa s (by omega) hs2
      have ne2 := hne' s (by omega) hs2
      exact h4 ⟨s, hs1, hs2, by omega, by omega⟩

#print axioms adj_free

end IG
