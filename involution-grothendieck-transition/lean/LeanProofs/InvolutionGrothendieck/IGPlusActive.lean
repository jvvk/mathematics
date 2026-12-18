import Mathlib
import LeanProofs.InvolutionGrothendieck.IGFreeTop
import LeanProofs.InvolutionGrothendieck.IGThetaPerm
import LeanProofs.InvolutionGrothendieck.IGGenerators
import LeanProofs.InvolutionGrothendieck.IGAdjActive

open IGF

set_option maxHeartbeats 5000000

namespace IG

theorem adj_plus_free {n N d j k : ℕ} {v : Inv} (hA : Admissible n N v j k)
    (hd1 : 1 ≤ d) (hd2 : d < N) (hdesc : ev v (d + 1) < ev v d)
    (hne : ev v d ≠ d + 1) (hmark : j = d ∨ k = d)
    (hdn : j ≠ d + 1 ∧ k ≠ d + 1) :
    ∀ l, FreeOut N v k l ↔ FreeOut N (theta N d v) (sv d k) l := by
  have hA' := hA
  obtain ⟨hn, hv, hfix, hj1, hjk, hkn, hev⟩ := hA
  have hmk := Adm_mark_inv hA'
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
  have hwa : ∀ a, d + 1 < a → a ≤ N → a ≠ ev v d → a ≠ ev v (d + 1) →
      ev (theta N d v) a = ev v a ∧ ev v a ≠ d ∧ ev v a ≠ d + 1 := by
    intro a h1 h2 h3 h4
    have hi := gen_ev_invol hv (by omega : 1 ≤ a) h2
    have x : ev v a ≠ d := by
      intro hx; rw [hx] at hi; exact h3 hi.symm
    have y : ev v a ≠ d + 1 := by
      intro hx; rw [hx] at hi; exact h4 hi.symm
    refine ⟨?_, x, y⟩
    rw [hw a (by omega) h2, sv_of_ne (d := d) (x := a) (by omega) (by omega),
      sv_of_ne x y]
  by_cases hkd : k = d
  · have hevd : ev v d = j := by rw [hkd] at hmk; exact hmk
    rw [hkd, sv_dd]
    have hwd : ev (theta N d v) (d + 1) = sv d j := by
      rw [hw (d + 1) (by omega) (by omega), sv_de, hevd]
    have hsj : (j < d ∧ sv d j = j) ∨ (j = d ∧ sv d j = d + 1) := by
      rcases Nat.lt_or_ge j d with h | h
      · exact Or.inl ⟨h, sv_of_ne (by omega) (by omega)⟩
      · have e : j = d := by omega
        exact Or.inr ⟨e, by rw [e]; exact sv_dd d⟩
    intro l
    unfold FreeOut FreeIn
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hl⟩
      have hl0 : l ≠ d + 1 := by
        intro e; rw [e] at h3; omega
      have hl1 : d + 1 < l := by omega
      obtain ⟨e1, e2, e3⟩ := hwa l hl1 hl (by omega) (by omega)
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, hl⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      obtain ⟨f1, f2, f3⟩ := hwa s hs1 (by omega) (by omega) (by omega)
      exact h4 ⟨s, by omega, hs2, by omega, by omega⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hl⟩
      obtain ⟨e1, e2, e3⟩ := hwa l (by omega) hl (by omega) (by omega)
      refine ⟨⟨hd1, by omega, by omega, ?_⟩, hl⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      have hs0 : s ≠ d + 1 := by
        intro e; rw [e] at hs3; omega
      obtain ⟨f1, f2, f3⟩ := hwa s (by omega) (by omega) (by omega) (by omega)
      exact h4 ⟨s, by omega, hs2, by omega, by omega⟩
  · have hj : j = d := by
      rcases hmark with h | h
      · exact h
      · exact absurd h hkd
    have hkgt : d + 1 < k := by omega
    have hevd : ev v d = k := by rw [hj] at hev; exact hev
    have hevk : ev v k = d := by rw [hj] at hmk; exact hmk
    have hsk : sv d k = k := sv_of_ne (by omega) (by omega)
    rw [hsk]
    have hwk : ev (theta N d v) k = d + 1 := by
      rw [hw k (by omega) (by omega), hsk, hevk, sv_dd]
    intro l
    unfold FreeOut FreeIn
    constructor
    · rintro ⟨⟨h1, h2, h3, h4⟩, hl⟩
      obtain ⟨e1, e2, e3⟩ := hwa l (by omega) hl (by omega) (by omega)
      refine ⟨⟨h1, h2, by omega, ?_⟩, hl⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      obtain ⟨f1, f2, f3⟩ := hwa s (by omega) (by omega) (by omega) (by omega)
      exact h4 ⟨s, hs1, hs2, by omega, by omega⟩
    · rintro ⟨⟨h1, h2, h3, h4⟩, hl⟩
      obtain ⟨e1, e2, e3⟩ := hwa l (by omega) hl (by omega) (by omega)
      refine ⟨⟨h1, h2, by omega, ?_⟩, hl⟩
      rintro ⟨s, hs1, hs2, hs3, hs4⟩
      obtain ⟨f1, f2, f3⟩ := hwa s (by omega) (by omega) (by omega) (by omega)
      exact h4 ⟨s, hs1, hs2, by omega, by omega⟩

#print axioms adj_plus_free

end IG
