import Handles

/- The same finite definition of Euler genus occurs on both sides. No
geometric realization hypothesis or bound on the size of the graph is used. -/
namespace Genus

def Sufficient (g k : ℕ) : Prop :=
  ∀ {ι X E : Type} [Fintype ι] [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X],
  ∀ (G : Rotation ι X E), Nonempty (Cover G.arcs) →
  g < G.ribbonGenus Finset.univ →
    ∃ s : Finset ι, s.card ≤ k ∧ g < G.ribbonGenus s

theorem optimal (g k : ℕ) : Sufficient g k ↔ 4*g + 4 ≤ k := by
  constructor
  · intro H
    obtain ⟨G,C,_,hg,small⟩ := Handle.tight g
    obtain ⟨s,hs,above⟩ := H G C (by omega)
    by_contra! below
    exact (Nat.not_le_of_lt above) (small s (by omega))
  · intro hk ι X E fi fe fx de dx G c above
    obtain ⟨C⟩ := c
    cases isEmpty_or_nonempty ι with
    | inl e =>
      exact ⟨Finset.univ,by simp,above⟩
    | inr n =>
      let := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
      obtain ⟨r⟩ := n
      obtain ⟨s,h,a⟩ := G.ribbon_witness C r g above
      exact ⟨s,h.trans hk,a⟩

end Genus
#print axioms Genus.optimal
