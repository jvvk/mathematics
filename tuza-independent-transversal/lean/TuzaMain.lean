import NetBound
import GraphLocal
import GraphCover
import GraphPack

/-! # Tuza's bound with a local condition on an independent triangle transversal

The statement only uses the original graph. A linear order is chosen inside
the proof to index each outside edge once. See GraphDefs for the definitions
of the triangle cover and packing numbers.
-/
open Classical Finset
noncomputable section
namespace TC
variable {V : Type} [Fintype V] (J : SimpleGraph V) (S : Finset V)

/-- Theorem 1.1. At each vertex outside S, at most four neighbours belong
to S, or at most three outside neighbours share at least two hubs with it. -/
theorem tuza_main (hi : Independent J S) (ht : Transversal J S)
    (hl : LocalCondition J S) : coverNumber J ≤ 2 * packingNumber J := by
  let : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  obtain ⟨q, c, hq, hc⟩ := net_bound (splitNet J S) (sparse_graph ht) (local_graph hi hl)
  exact (graph_cover hi ht c).trans (hc.trans (Nat.mul_le_mul_left 2 (graph_pack hq)))

/-- The independent transversal of size at most four case. -/
theorem tuza_four (hi : Independent J S) (ht : Transversal J S)
    (hs : S.card ≤ 4) : coverNumber J ≤ 2 * packingNumber J := by
  apply tuza_main J S hi ht
  intro x _
  exact Or.inl ((Finset.card_filter_le S (J.Adj x)).trans hs)

#print axioms tuza_main
#print axioms tuza_four
end TC
