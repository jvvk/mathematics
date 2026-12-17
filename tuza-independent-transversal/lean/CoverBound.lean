import Core
import Bills
import Savings
open Classical Finset
noncomputable section
namespace TC
variable {V E C : Type} {G : Net V E C} {p : Paint E C}
variable [Fintype V] [Fintype E] [Fintype C]

theorem total_bound (sp : Sparse G) (hp : Best G p) (T : V → Bool) :
 target G p T + (∑ x, if T x = true then degD G p x else 0) ≤
  2 * num (On p) + num (D G p) + num (inside G p T) := by
  have h1 : num (bill G p T) ≤ ∑ e, (ind (D G p e) + ind (inside G p T e)
      + ind (outstanding G p T (G.a e) e) + ind (outstanding G p T (G.b e) e)) := by
    rw [num_sum]
    exact sum_le_sum (fun e _ => bill_bound (G := G) (p := p) sp hp T e)
  have hs : (∑ e, (ind (D G p e) + ind (inside G p T e)
      + ind (outstanding G p T (G.a e) e) + ind (outstanding G p T (G.b e) e)))
      = num (D G p) + num (inside G p T)
        + ∑ e, (ind (outstanding G p T (G.a e) e) + ind (outstanding G p T (G.b e) e)) := by
    simp only [num_sum, sum_add_distrib]
    try ring
  have h2 := double (G := G) (On p)
  have h3 : ∑ x, (num (slot G p T x) + num (save G p T x))
      = ∑ x, num (fun e => Inc G x e ∧ On p e) :=
    sum_congr rfl (fun x _ => local_save (G := G) (p := p) hp.toOK T x)
  rw [sum_add_distrib] at h3
  have h4 : ∑ x, num (save G p T x)
      = ∑ x, num (outstanding G p T x) + ∑ x, (if T x = true then degD G p x else 0) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun x _ => local_split (G := G) (p := p) sp hp T x)
  have h5 := out_sum G p T
  unfold target
  omega

structure Cut (G : Net V E C) where
  base : E → Prop
  spoke : V → C → Prop
  legal : ∀ x i, spoke x i → i ∈ G.L x
  covers : ∀ e i, Both G e i → base e ∨ spoke (G.a e) i ∨ spoke (G.b e) i

def Cut.size (c : Cut G) := num c.base + ∑ x, num (c.spoke x)

theorem witness_cut (hp : OK G p) (T : V → Bool) : ∃ c : Cut G, c.size = target G p T := by
  refine ⟨⟨bill G p T, fun x i => slot G p T x i, ?_, ?_⟩, rfl⟩
  · intro x i h
    obtain ⟨⟨e, hx, he⟩, _⟩ := h
    exact hp.elig e i he x hx
  · intro e i hb
    by_cases h : bill G p T e
    · exact Or.inl h
    · right
      by_contra hn
      apply h
      refine ⟨i, hb, fun x hx hs => ?_⟩
      rcases hx with hx | hx
      · subst hx
        exact hn (Or.inl hs)
      · subst hx
        exact hn (Or.inr hs)

end TC
