import Mathlib
import LeanProofs.InvolutionGrothendieck.IGTop
import LeanProofs.InvolutionGrothendieck.IGRect

open IGF

namespace IG

/-- Case A (outer arc `j ↔ k = n+1-j`): row locality away from `j, k, n+1`. -/
theorem WForm.localA {n N c : ℕ} {y x : Inv} (hw : WForm n N c y) (hx : x ∈ allInvs N)
    {j k : ℕ} (hj1 : 1 ≤ j) (hjc : j ≤ c) (hk : k = n + 1 - j)
    (heq : ∀ p q, p ≤ N → q ≤ N →
      ¬ ((j ≤ p ∧ p < k ∧ k ≤ q ∧ q < n + 1) ∨ (k ≤ p ∧ p < n + 1 ∧ j ≤ q ∧ q < n + 1)) →
      crk x p q = crk y p q) :
    ∀ r, 1 ≤ r → r ≤ N → r ≠ j → r ≠ k → r ≠ n + 1 → ev x r = ev y r := by
  intro r hr1 hrN hrj hrk hrn
  have hn := hw.2.1
  have h2 := hw.2.2.1
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  have e := hw.2.2.2 (p + 1) hr1 hrN
  have hb := ev_range hw.1 (a := p + 1) hr1 hrN
  refine row_eq_of_cells hw.1 hrN ?_ ?_ ?_ ?_ <;>
  · apply heq _ _ (by omega) (by omega)
    intro h
    split_ifs at e <;> omega

/-- Case B (central point `t`, square `[t,l)^2`): row locality away from `t, l`. -/
theorem WForm.localB {n N c : ℕ} {y x : Inv} (hw : WForm n N c y) (hx : x ∈ allInvs N)
    {t l : ℕ} (ht1 : c < t) (ht2 : t ≤ n - c)
    (hl : l = if t = n - c then n + 1 else t + 1)
    (heq : ∀ p q, p ≤ N → q ≤ N → ¬ (t ≤ p ∧ p < l ∧ t ≤ q ∧ q < l) →
      crk x p q = crk y p q) :
    ∀ r, 1 ≤ r → r ≤ N → r ≠ t → r ≠ l → ev x r = ev y r := by
  intro r hr1 hrN hrt hrl
  have hn := hw.2.1
  have h2 := hw.2.2.1
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  have e := hw.2.2.2 (p + 1) hr1 hrN
  have hb := ev_range hw.1 (a := p + 1) hr1 hrN
  refine row_eq_of_cells hw.1 hrN ?_ ?_ ?_ ?_ <;>
  · apply heq _ _ (by omega) (by omega)
    intro h
    split_ifs at e hl <;> omega

#print axioms WForm.localA
#print axioms WForm.localB

end IG
