import LeanProofs.CubeTiling.Nets

/-!
# The theorems are not vacuous

The theorems speak of every way to roll the cube along a tree. There is always at least one.
-/

namespace CubeTiling

open scoped Classical

/-- The cube can be rolled along every spanning tree of its facet graph. -/
theorem facet_rolling {d : ℕ} (hd : 1 ≤ d) {T : SimpleGraph (Facet d)} (hT : T ∈ facetTrees d) :
    Nonempty (Rolling facetOpp T (Fin (d - 1))) := by
  have o : Facet d := (⟨0, hd⟩, false)
  obtain ⟨f, hf⟩ := exists_frame (facetOpp_pairing (d := d)) o (ι := Fin (d - 1))
    (by rw [card_facet, Fintype.card_fin]; omega)
  obtain ⟨R, -⟩ := exists_rolling facetOpp_pairing (mem_legal.1 hT) o f hf
  exact ⟨R⟩

end CubeTiling
