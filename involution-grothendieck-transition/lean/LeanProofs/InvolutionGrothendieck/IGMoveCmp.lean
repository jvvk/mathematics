import LeanProofs.InvolutionGrothendieck.IGMove

namespace IG
open IGF

theorem move_cmp {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) {i : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hr : k = d → ev v (d+1) < i) :
    (ev w i < sv d k ↔ ev v i < k) := by
  have key : j ≤ d := by
    rcases D.hm with h | h
    · omega
    · have := D.hjk; omega
  have hid : i < d := by omega
  have h1 : ev v i ≠ d := D.nd i hi hij
  have hdn := D.hn
  rw [D.low i hi hid]
  by_cases hk : k = d
  · have hr' := hr hk
    have h2 : ev v i ≠ d+1 := by
      intro h
      have := ev_invol D.hv hi (by omega : i ≤ N)
      rw [h] at this
      omega
    have e1 : sv d (ev v i) = ev v i := by
      unfold sv; rw [if_neg h1, if_neg h2]
    have e2 : sv d k = d+1 := by
      rw [hk]; unfold sv; simp
    rw [e1, e2, hk]
    omega
  · exact sv_lt_away h1 hk

theorem move_between {N d j k : ℕ} {v w : Inv} (D : Move N d j k v w) {i s : ℕ}
    (hi : 1 ≤ i) (his : i < s) (hs : s < j) (hr : k = d → ev v (d+1) < i) :
    (ev w i < ev w s ∧ ev w s < ev w (sv d j) ↔ ev v i < ev v s ∧ ev v s < ev v j) := by
  have key : j ≤ d := by
    rcases D.hm with h | h
    · omega
    · have := D.hjk; omega
  rw [D.hwj, D.hvj, move_cmp D (i := s) (by omega) hs (fun h => by have := hr h; omega),
    D.low i hi (by omega), D.low s (by omega) (by omega),
    sv_lt_away (D.nd i hi (by omega)) (D.nd s (by omega) hs)]

#print axioms move_cmp
#print axioms move_between

end IG
