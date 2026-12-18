import LeanProofs.InvolutionGrothendieck.IGMove
namespace IG
open IGF

set_option maxHeartbeats 5000000 in
theorem move_window {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) {i : ℕ}
    (hs : Survives v d j k i) (p q : ℕ) :
    (Window i (ev w i) (sv d j) (sv d k) p q ∨ Strip d (ev v (d+1)) (ev v d) p q) ↔
    (Window i (ev v i) j k p q ∨ Strip d (ev v (d+1)) (ev v d) p q) := by
  obtain ⟨⟨hi1, hij, hlt, _⟩, hs2, hs3⟩ := hs
  have hjd : j ≤ d := by
    rcases D.hm with h | h
    · omega
    · have := D.hjk; omega
  have hid : i < d := by omega
  rw [D.low i hi1 hid]
  have hcd : ev v i ≠ d := D.nd i hi1 hij
  have hck : ev v i < k := by rw [D.hvj] at hlt; exact hlt
  have hc : ev v i = d + 1 → ev v (d+1) = i := by
    intro h
    have h2 := ev_invol D.hv (a := i) hi1 (by have := D.hn; omega)
    rw [h] at h2
    exact h2
  have h1 : j = d → ev v d = k := fun h => by rw [← h]; exact D.hvj
  have h2 : k = d → ev v d = j := fun h => by rw [← h]; exact D.hvk
  have hbd := D.hbd
  have hdesc := D.desc
  have hjk := D.hjk
  have hm := D.hm
  have he := D.he
  simp only [Window, Strip, sv]
  split_ifs <;> omega

#print axioms move_window
end IG
