import LeanProofs.InvolutionGrothendieck.IGHighBlock
import LeanProofs.InvolutionGrothendieck.IGFullLocal

namespace IG
open IGF

theorem high_side {N j k b s : ℕ} {v x : Inv} (hv : v ∈ allInvs N) (hj : j ≤ N) (hjk : j < k) (hvk : ev v j = k) (hbs : b < s) (hsj : s < j) (hvs : j < ev v s) (hsk : ev v s < k)
    (heq : ∀ p q, p ≤ N → q ≤ N → ¬ inD v j p q → ¬ inD v j q p → crk x p q = crk v p q) :
    ∀ a, 1 ≤ a → a ≤ b → (j < ev x a ↔ j < ev v a) := by
  intro a ha1 hab
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 1 := ⟨a - 1, by omega⟩
  have hc := high_clean hvk hsj hvs hsk (p := c) (by omega)
  have hc1 := high_clean hvk hsj hvs hsk (p := c + 1) (by omega)
  have h1 := heq c j (by omega) hj hc.1 hc.2
  have h2 := heq (c + 1) j (by omega) hj hc1.1 hc1.2
  have e1 := crk_succ x c j
  have e2 := crk_succ v c j
  rw [h2, h1] at e1
  split_ifs at e1 e2 <;> omega

theorem blocked_low {j k a s : ℕ} {v : Inv} (hvk : ev v j = k) (has : a < s) (hsj : s < j) (hvs : j < ev v s) (hsk : ev v s < k) (hva : ev v a < j) : ¬ FreeRise v j a := by
  intro h
  obtain ⟨_, _, _, h4⟩ := h
  exact h4 s has hsj ⟨by omega, by omega⟩

end IG

#print axioms IG.high_side
#print axioms IG.blocked_low
