import LeanProofs.InvolutionGrothendieck.IGFarData

open IGF

namespace IG

theorem mix_glue {N d : ℕ} {T K U : Finset Inv} (h : StepTD N d T U)
    (sub : ∀ x ∈ T, x ∈ K)
    (outside : ∀ x ∈ T, ev x (d+1) < ev x d ∧ theta N d x ∉ K)
    (inside : ∀ x ∈ K, x ∉ T → theta N d x ∈ K) : StepTD N d K U := by
  refine ⟨?_, ?_⟩
  · intro u hu hlt
    by_cases hT : u ∈ T
    · have := (outside u hT).1
      omega
    · exact inside u hu hT
  · have hK : (Desc N d K).filter (fun u => theta N d u ∉ K) = T := by
      ext x
      simp only [Desc, Finset.mem_filter]
      constructor
      · rintro ⟨⟨xK, _⟩, hth⟩
        by_contra hxT
        exact hth (inside x xK hxT)
      · intro xT
        exact ⟨⟨sub x xT, (outside x xT).1⟩, (outside x xT).2⟩
    have hT2 : (Desc N d T).filter (fun u => theta N d u ∉ T) = T := by
      ext x
      simp only [Desc, Finset.mem_filter]
      constructor
      · rintro ⟨⟨xT, _⟩, _⟩
        exact xT
      · intro xT
        exact ⟨⟨xT, (outside x xT).1⟩, fun hx => (outside x xT).2 (sub _ hx)⟩
    rw [hK]
    have h2 := h.2
    rw [hT2] at h2
    exact h2

end IG

#print axioms IG.mix_glue
