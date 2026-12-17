import Choose
import CoverBound

open Classical Finset
noncomputable section
namespace TC

/-- The cover built by the exchange argument meets the budget of a
maximum partial list colouring. -/
theorem net_bound {V E C : Type} [Fintype V] [Fintype E] [Fintype C]
    (G : Net V E C) (sp : Sparse G) (loc : Local G) :
    ∃ (p : Paint E C) (c : Cut G), OK G p ∧ c.size ≤ 2 * num (On p) := by
  obtain ⟨p,hp⟩ := best_exists G
  obtain ⟨T,hT⟩ := choose_set sp hp loc
  have h := total_bound sp hp T
  obtain ⟨c,hc⟩ := witness_cut hp.toOK T
  exact ⟨p,c,hp.toOK,by omega⟩

end TC
