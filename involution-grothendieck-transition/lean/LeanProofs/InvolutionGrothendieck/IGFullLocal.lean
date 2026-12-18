import LeanProofs.InvolutionGrothendieck.IGRect
import LeanProofs.InvolutionGrothendieck.IGSym

open IGF

namespace IG

theorem whole_local {N j k : ℕ} {v x : Inv} (hv : v ∈ allInvs N) (hx : x ∈ allInvs N) (h1 : 1 ≤ j) (hj : j ≤ N) (hvk : ev v j = k) (heq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → ¬ inD v j q p → crk x p q = crk v p q)
 {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) (hne : a ≠ j) (hnek : a ≠ k) (hd : ev x a ≠ ev v a) : FreeRise v j a ∨ FreeRise v j (ev v a) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hn1, hn2⟩ := hcon
  obtain ⟨p, rfl⟩ : ∃ p, a = p + 1 := ⟨a - 1, by omega⟩
  obtain ⟨r1, r2⟩ := ev_range hv ha haN
  have hinv := ev_invol hv ha haN
  have hrh : ev v (p + 1) ≠ j := by
    intro hc
    rw [hc] at hinv
    omega
  have key : ∀ p' q', (p' = p ∨ p' = p + 1) →
      (q' = ev v (p + 1) - 1 ∨ q' = ev v (p + 1)) → crk x p' q' = crk v p' q' := by
    intro p' q' hp hq
    have hp' : p' ≤ N := by omega
    have hq' : q' ≤ N := by omega
    apply heq p' q' hp' hq'
    · exact rowloc_not_inD hv h1 hj ha haN hne hn1 p' q' (by omega) hq
    · refine rowloc_not_inD hv h1 hj r1 r2 hrh hn2 q' p' hq ?_
      rw [hinv]
      omega
  exact hd (row_eq_of_cells hv haN
    (key p _ (Or.inl rfl) (Or.inl rfl))
    (key (p + 1) _ (Or.inr rfl) (Or.inl rfl))
    (key p _ (Or.inl rfl) (Or.inr rfl))
    (key (p + 1) _ (Or.inr rfl) (Or.inr rfl)))

end IG

#print axioms IG.whole_local
