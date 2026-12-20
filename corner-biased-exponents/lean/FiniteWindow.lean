import CompactPaths
open Set Filter
open scoped NNReal Topology
namespace Corner
def anyMatch (ε : ℝ) (J : ℕ) : Set Paths :=
  {p | fits p.1 p.2 ε J} ∪ {p | fits p.2 p.1 ε J}
theorem finite_window {A c ε : ℝ} {K : ℝ≥0} (hc : 0 < c) (he : 0 < ε) (J₀ : ℕ) :
    ∃ J₁ : ℕ, J₀ ≤ J₁ ∧ ∀ p ∈ eligible A c K,
      ∃ J ∈ Finset.Icc J₀ J₁, p ∈ anyMatch ε J := by
  let U (n : ℕ) := anyMatch ε (J₀+n)
  have o (n : ℕ) : IsOpen (U n) :=
    (fits_open _ _ continuous_fst continuous_snd).union
      (fits_open _ _ continuous_snd continuous_fst)
  have cov : eligible A c K ⊆ ⋃ n, U n := by
    intro p hp
    have ne : p.1 0 ≠ p.1 1 := sub_ne_zero.mp (abs_pos.mp (hc.trans_le hp.2))
    have e : ∀ᶠ J in atTop, p ∈ anyMatch ε J := by
      rcases tangent hp.1.1.2 hp.1.2.2 _ _ ne with h|h
      · exact (straight_matches h he).mono fun _ u => Or.inl u
      · exact (straight_matches h he).mono fun _ u => Or.inr u
    obtain ⟨N,hN⟩ := eventually_atTop.mp e
    exact mem_iUnion.mpr ⟨N,hN _ (Nat.le_add_left _ _)⟩
  obtain ⟨s,t⟩ := (eligible_compact A c K).elim_finite_subcover U o cov
  refine ⟨J₀+s.sup id,by omega,?_⟩
  intro p hp
  obtain ⟨n,g,l⟩ := mem_iUnion₂.mp (t hp)
  have u : n ≤ s.sup id := Finset.le_sup (f:=id) g
  exact ⟨J₀+n,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,l⟩
#print axioms finite_window
end Corner
