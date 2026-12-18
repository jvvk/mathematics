import LeanProofs.InvolutionGrothendieck.IGCore

open IGF

namespace IG

theorem desc_image_mirror (N d : ℕ) (Kv : Finset Inv) (ρ : Inv → Inv)
    (hdesc : ∀ u ∈ Kv, ev (ρ u) (N - d + 1) < ev (ρ u) (N - d) ↔ ev u (d + 1) < ev u d) :
    Desc N (N - d) (Kv.image ρ) = (Desc N d Kv).image ρ := by
  ext x
  simp only [Desc, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, h⟩
    exact ⟨u, ⟨hu, (hdesc u hu).1 h⟩, rfl⟩
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    exact ⟨⟨u, hu, rfl⟩, (hdesc u hu).2 h⟩

theorem stepTD_mirror (N d : ℕ) (Kv Kw : Finset Inv) (ρ : Inv → Inv)
    (hθ : ∀ u ∈ Kv, theta N (N - d) (ρ u) = ρ (theta N d u))
    (hdesc : ∀ u ∈ Kv, ev (ρ u) (N - d + 1) < ev (ρ u) (N - d) ↔ ev u (d + 1) < ev u d)
    (hasc : ∀ u ∈ Kv, ev (ρ u) (N - d) < ev (ρ u) (N - d + 1) ↔ ev u d < ev u (d + 1))
    (hInj : Set.InjOn ρ ↑(Kv ∪ Kv.image (theta N d)))
    (h : StepTD N d Kv Kw) :
    StepTD N (N - d) (Kv.image ρ) (Kw.image ρ) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro x hx hasc'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    have := h1 u hu ((hasc u hu).1 hasc')
    rw [hθ u hu]
    exact Finset.mem_image_of_mem ρ this
  · have key : ((Desc N (N - d) (Kv.image ρ)).filter
        fun x => theta N (N - d) x ∉ Kv.image ρ)
        = ((Desc N d Kv).filter fun u => theta N d u ∉ Kv).image ρ := by
      rw [desc_image_mirror N d Kv ρ hdesc]
      ext x
      constructor
      · intro hx
        obtain ⟨hx1, hn⟩ := Finset.mem_filter.1 hx
        obtain ⟨u, hDu, rfl⟩ := Finset.mem_image.1 hx1
        have hu : u ∈ Kv := (Finset.mem_filter.1 hDu).1
        refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hDu, ?_⟩, rfl⟩
        intro hmem
        apply hn
        rw [hθ u hu]
        exact Finset.mem_image_of_mem ρ hmem
      · intro hx
        obtain ⟨u, hu', rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hDu, hn⟩ := Finset.mem_filter.1 hu'
        have hu : u ∈ Kv := (Finset.mem_filter.1 hDu).1
        refine Finset.mem_filter.2 ⟨Finset.mem_image_of_mem ρ hDu, ?_⟩
        rw [hθ u hu]
        intro hmem
        obtain ⟨w, hw, hww⟩ := Finset.mem_image.1 hmem
        apply hn
        have hw' : w ∈ (↑(Kv ∪ Kv.image (theta N d)) : Set Inv) :=
          Finset.mem_coe.2 (Finset.mem_union.2 (Or.inl hw))
        have ht' : theta N d u ∈ (↑(Kv ∪ Kv.image (theta N d)) : Set Inv) :=
          Finset.mem_coe.2 (Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ hu)))
        have := hInj hw' ht' hww
        rw [← this]
        exact hw
    rw [key, ← h2, Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro u hu
    have hu' := Finset.mem_filter.1 (Finset.mem_coe.1 hu)
    have hD := hu'.1
    simp only [Desc, Finset.mem_filter] at hD
    simp only [Function.comp_apply]
    exact hθ u hD.1

theorem stepTDb_mirror (N d : ℕ) (Kv Kw : Finset Inv) (ρ : Inv → Inv)
    (hθ : ∀ u ∈ Kv, theta N (N - d) (ρ u) = ρ (theta N d u))
    (hdesc : ∀ u ∈ Kv, ev (ρ u) (N - d + 1) < ev (ρ u) (N - d) ↔ ev u (d + 1) < ev u d)
    (h : StepTDb N d Kv Kw) :
    StepTDb N (N - d) (Kv.image ρ) (Kw.image ρ) := by
  unfold StepTDb at h ⊢
  rw [desc_image_mirror N d Kv ρ hdesc, ← h]
  simp only [Finset.image_union, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro u hu
  have hD := Finset.mem_coe.1 hu
  simp only [Desc, Finset.mem_filter] at hD
  simp only [Function.comp_apply]
  exact hθ u hD.1

#print axioms desc_image_mirror
#print axioms stepTD_mirror
#print axioms stepTDb_mirror

end IG
