import LeanProofs.InvolutionGrothendieck.IGFarData

namespace IG
open IGF

theorem cand_rise {N d j k i : ℕ} {v : Inv} (h : ClosedMark N N v j k) :
    FreeRise v j i ↔ Candidate v d j k i ∧
      ∀ s, Candidate v d j k s → i < s → ¬ev v i < ev v s := by
  obtain ⟨hn, hy, hfix, h1, hjk, hkn, hev⟩ := h
  constructor
  · rintro ⟨h1i, hij, hlt, hfree⟩
    rw [hev] at hlt hfree
    refine ⟨⟨h1i, hij, hlt, ?_⟩, ?_⟩
    · intro hj he hid hle
      have hs := hfree (d+2) hid hj
      have hn2 : ¬ ev v i < d+2 := fun hh =>
        hs ⟨by rw [he]; exact hh, by rw [he]; omega⟩
      have e : ev v i = d+2 := by omega
      have hi := ev_invol hy h1i (by omega : i ≤ N)
      rw [e, he] at hi
      omega
    · intro s hs his hlts
      obtain ⟨_, hsj, hsk, _⟩ := hs
      exact hfree s his hsj ⟨hlts, hsk⟩
  · rintro ⟨⟨h1i, hij, hlt, h4⟩, hmax⟩
    refine ⟨h1i, hij, by rw [hev]; exact hlt, ?_⟩
    intro s his hsj ⟨a, b⟩
    rw [hev] at b
    have hc : Candidate v d j k s := by
      refine ⟨by omega, hsj, b, ?_⟩
      intro hj he hsd hle
      exact h4 hj he (by omega) (by omega)
    exact hmax s hc his a

theorem cand_away {N d j k : ℕ} {v w : Inv} (D : FarData N d j k v w)
    (hr : Regular v d j k) {i : ℕ} (hi : Candidate v d j k i) :
    i ≠ d ∧ ev v i ≠ d := by
  obtain ⟨hn, hy, hfix, h1, hjk, hkn, hev⟩ := D.V
  obtain ⟨h1i, hij, hlt, h4⟩ := hi
  have hdN : d ≤ N := by have := D.hn; omega
  rcases hr with h | h | ⟨hj, he, hed⟩
  · constructor <;> omega
  · constructor
    · intro e
      subst e
      omega
    · intro e
      have hinv := ev_invol hy h1i (by omega : i ≤ N)
      rw [e] at hinv
      omega
  · constructor
    · intro e
      subst e
      exact h4 hj he (by omega) (by omega)
    · intro e
      have hinv := ev_invol hy h1i (by omega : i ≤ N)
      rw [e, hed] at hinv
      subst hinv
      exact h4 hj he (by omega) (by omega)

#print axioms cand_rise
#print axioms cand_away

end IG
