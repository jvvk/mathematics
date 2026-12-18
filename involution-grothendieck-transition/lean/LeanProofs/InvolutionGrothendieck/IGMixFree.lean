import LeanProofs.InvolutionGrothendieck.IGMixData

open IGF

namespace IG

theorem mix_free {N d j : ℕ} {v w : Inv} (M : MixData N d j v w) {i : ℕ}
    (hi : FreeRise v j i) : i = d ∨ i = d+1 ∨ i = ev v (d+1) := by
  obtain ⟨hV1, hV2, hV3, hV4, hV5, hV6, hV7⟩ := M.D.V
  obtain ⟨h1, h2, h3, h4⟩ := hi
  have hj := M.hj
  have hN := M.D.hn
  by_contra hne
  push_neg at hne
  obtain ⟨n0, n1, n2⟩ := hne
  have hid : i < d := by omega
  have hinv : ev v (ev v i) = i := ev_invol hV2 h1 (by omega)
  rw [hV7] at h3
  have hc : ev v i < d ∨ ev v i = d ∨ ev v i = d+1 := by omega
  rcases hc with e | e | e
  · exact h4 d hid (by omega) ⟨by rw [M.fix]; exact e, by rw [M.fix, hV7]; omega⟩
  · rw [e, M.fix] at hinv
    omega
  · rw [e] at hinv
    exact n2 hinv.symm

#print axioms mix_free

end IG
