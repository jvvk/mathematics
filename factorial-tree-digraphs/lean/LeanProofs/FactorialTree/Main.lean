import LeanProofs.FactorialTree.Theta

/-!
# The factorial tree theorem (Stanley, Additional Problems for EC1, Problem 1.23) and its cycle refinement

The note's proof: by Lemma 2 (`label_eq`) the labels at height `n` add up to a sum over the pairs `(j, w)` of a vertex
and a down-walk, and by Theorem 3 (`theta_inj`, `theta_surj`, `theta_counts`) the map `Θ` matches these pairs with the
digraphs on `n` vertices whose components are directed paths and cycles, jumps to paths and steps from a vertex `m`
with `j_m = 0` to cycles.

`factorial_tree_cycles` is Corollary 4. `factorial_tree` is Problem 1.23(a), the case `t = 1`, where the rule is
Stanley's `a_m = a_{m-1} + q a_{j_m}`.
-/

set_option linter.unusedSectionVars false

namespace FactorialTree

open Finset

variable {R : Type*} [CommSemiring R] (q t : R)

/-- **The note's Corollary 4.** With `a_0 = 1` and `a_m = t^[j_m = 0] a_{m-1} + q a_{j_m}`, the labels at height `n`
add up to `∑_G q ^ #paths(G) t ^ #cycles(G)` over the digraphs on `n` vertices with in- and out-degree at most one. -/
theorem factorial_tree_cycles (n : ℕ) :
    ∑ j : Seq n, label q t n j = ∑ G : PInj (Fin n), q ^ nStarts G * t ^ nCycles G := by
  simp only [(label_eq q t n).1]
  rw [← Finset.sum_sigma (univ : Finset (Seq n)) (walks n)
    (fun x => q ^ x.2.count true * t ^ zs n x.1 x.2)]
  refine Finset.sum_bij (fun x _ => theta n x.1 x.2) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · rintro ⟨j, w⟩ hx ⟨j', w'⟩ hx' h
    simp only [mem_sigma, mem_univ, true_and] at hx hx'
    obtain ⟨rfl, rfl⟩ := (theta_inj n).1 j j' w w' hx hx' h
    rfl
  · intro G _
    obtain ⟨j, w, hw, rfl⟩ := (theta_surj n).1 G
    exact ⟨⟨j, w⟩, by simpa using hw, rfl⟩
  · rintro ⟨j, w⟩ hx
    simp only [mem_sigma, mem_univ, true_and] at hx
    obtain ⟨h1, h2⟩ := (theta_counts n).1 j w hx
    rw [h1, h2]

/-- **Stanley, EC1 supplementary Problem 1.23(a).** With Stanley's rule `a_0 = 1`, `a_m = a_{m-1} + q a_{j_m}`, the
labels at height `n` add up to `g_n(q) = ∑_G q ^ #paths(G)` over the digraphs on `n` vertices with in- and out-degree
at most one. -/
theorem factorial_tree (n : ℕ) :
    ∑ j : Seq n, label q 1 n j = ∑ G : PInj (Fin n), q ^ nStarts G := by
  rw [factorial_tree_cycles]
  simp

end FactorialTree
