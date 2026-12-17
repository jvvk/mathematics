import Core
import Pay
import Reach
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype E]
theorem bill_bound (sp : Sparse G) (hp : Best G p) (T : V → Bool) (e : E) :
 ind (bill G p T e) ≤ ind (D G p e) + ind (inside G p T e) + ind (outstanding G p T (G.a e) e) + ind (outstanding G p T (G.b e) e) := by
  have key : bill G p T e → D G p e ∨ inside G p T e ∨ outstanding G p T (G.a e) e ∨ outstanding G p T (G.b e) e := by
    rintro ⟨i, hboth, hs⟩
    have inca : Inc G (G.a e) e := Or.inl rfl
    have incb : Inc G (G.b e) e := Or.inr rfl
    have ends : ∀ x, Inc G x e → Free G p x i ∨ (T x = true ∧ R G p x i) := by
      intro x hx
      have h := hs x hx
      by_cases hu : Used G p x i
      · right
        by_contra hc
        exact h ⟨hu, hc⟩
      · left
        exact ⟨hboth x hx, hu⟩
    by_cases hD : D G p e
    · left; exact hD
    have ra : R G p (G.a e) i := by
      rcases ends _ inca with h | h
      · exact R.root h
      · exact h.2
    have rb : R G p (G.b e) i := by
      rcases ends _ incb with h | h
      · exact R.root h
      · exact h.2
    have hon := common_on sp hp ra rb
    have hne : G.a e ≠ G.b e := G.loop e
    cases hpe : p e with
    | none => exact absurd hpe hon
    | some j =>
      right
      rcases ends _ inca with fa | ⟨ta, _⟩
      · rcases ends _ incb with fb | ⟨tb, _⟩
        · exfalso
          apply hD
          refine ⟨i, fun x hx => ?_⟩
          rcases hx with h | h
          · rw [h]; exact fa
          · rw [h]; exact fb
        · right; right
          exact ⟨⟨tb, incb, j, hpe, R.step incb inca hne.symm hpe rb fa⟩, hD⟩
      · rcases ends _ incb with fb | ⟨tb, _⟩
        · right; left
          exact ⟨⟨ta, inca, j, hpe, R.step inca incb hne hpe ra fb⟩, hD⟩
        · by_cases hAa : A G p (G.a e) e
          · right; left; exact ⟨⟨ta, hAa⟩, hD⟩
          · by_cases hAb : A G p (G.b e) e
            · right; right; exact ⟨⟨tb, hAb⟩, hD⟩
            · left
              exact ⟨⟨⟨i, ra, rb⟩, hAa, hAb⟩, ta, tb⟩
  unfold ind
  split_ifs <;> first | omega | (exfalso; tauto)

end TC
