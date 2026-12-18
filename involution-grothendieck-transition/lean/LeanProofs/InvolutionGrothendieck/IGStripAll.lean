import LeanProofs.InvolutionGrothendieck.IGMove

open IGF

namespace IG

theorem strip_all {N d j k p q : ℕ} {v : Inv} (D : Move N d j k v (theta N d v))
    (hne : susL N d v ≠ v) (hp : p ≤ N) (hq : q ≤ N) :
    (crk v p q ≠ crk (theta N d v) p q ↔ Strip d (ev v (d+1)) (ev v d) p q) := by
  have hna : ev v d ≠ d+1 := by
    rcases D.hm with h | h
    · have := D.hvj
      rw [h] at this
      rw [this]
      exact D.he.2
    · have := D.hvk
      rw [h] at this
      rw [this]
      exact D.he.1
  have hrow := fun q' => strip_row (q := q') D.hv D.hd D.hn D.desc hna D.hbd hne
  by_cases hpd : p = d
  · rw [hpd, hrow q]
    unfold Strip
    constructor
    · intro h
      exact Or.inl ⟨rfl, h.1, h.2⟩
    · rintro (⟨_, h1, h2⟩ | ⟨hq', h1, h2⟩)
      · exact ⟨h1, h2⟩
      · rw [hq']
        exact ⟨h1, h2⟩
  · by_cases hqd : q = d
    · have s1 := crk_symm D.hv p hp q hq
      have s2 := crk_symm (theta_mem D.hv D.hd D.hn) p hp q hq
      rw [hqd] at s1 s2
      have h0 := hrow p
      rw [hqd]
      unfold Strip
      constructor
      · intro h
        have h' : crk v d p ≠ crk (theta N d v) d p := by omega
        have h3 := h0.1 h'
        exact Or.inr ⟨rfl, h3.1, h3.2⟩
      · rintro (⟨h, _, _⟩ | ⟨_, h1, h2⟩)
        · exact absurd h hpd
        · have h3 := h0.2 ⟨h1, h2⟩
          omega
    · rw [crk_theta_off D.hv D.hd D.hn hp hq hpd hqd]
      unfold Strip
      constructor
      · intro h
        exact absurd rfl h
      · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩)
        · exact absurd h hpd
        · exact absurd h hqd

end IG

#print axioms IG.strip_all
