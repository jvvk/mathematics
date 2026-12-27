import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Continuation of solutions under an a priori bound

If every solution on a shorter interval stays in a fixed compact subset of the domain of the field,
then the solution exists on the whole interval. The field is cut off outside the compact set, which
makes it globally Lipschitz, and the solution of the cut-off equation never feels the cut.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace Saari

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_solution_of_apriori {F : E → E} {Ω K : Set E} {y₀ : E} {T : ℝ} (hT : 0 < T)
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hy₀ : y₀ ∈ K)
    (hap : ∀ τ, 0 < τ → τ ≤ T → ∀ y : ℝ → E, y 0 = y₀ →
      (∀ t ∈ Ioo (-τ) τ, HasDerivAt y (F (y t)) t ∧ y t ∈ Ω) → ∀ t ∈ Ioo (-τ) τ, y t ∈ K) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ ∀ t ∈ Ioo (-T) T, HasDerivAt y (F (y t)) t ∧ y t ∈ K := by
  -- a compact neighbourhood of `K` inside `Ω`, and a cut-off function
  obtain ⟨L, hL, hKL, hLΩ⟩ := exists_compact_between hK hΩ hKΩ
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := 1)
    (modelWithCornersSelf ℝ E) hK.isClosed hKL
  have hχ : ContDiff ℝ 1 χ := χ.contMDiff.contDiff
  set G : E → E := fun x ↦ χ x • F x with hG
  have hGc : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact hL fun x hx ↦ ?_
    by_contra h; exact hx (by simp [hG, hχ0 x h])
  have hGd : ContDiff ℝ 1 G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω
    · exact hχ.contDiffAt.smul ((hF x hx).contDiffAt (hΩ.mem_nhds hx))
    · have : ∀ᶠ z in 𝓝 x, G z = 0 := by
        filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h ↦ hx (hLΩ h)] with z hz
        simp [hG, hχ0 z hz]
      exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq this
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hGc hGd one_ne_zero
  obtain ⟨b, hb⟩ := hGd.continuous.bounded_above_of_compact_support hGc
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb y₀)
  -- the solution of the cut-off equation on the whole interval
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT.le⟩
  have hpl : IsPicardLindelof (fun _ ↦ G) (⟨0, h0⟩ : Icc (-T) T) y₀
      (⟨b, hb0⟩ * ⟨T, hT.le⟩) 0 ⟨b, hb0⟩ C := by
    refine .of_time_independent (fun x _ ↦ hb x) hC.lipschitzOnWith ?_
    simp only [sub_zero, zero_sub, neg_neg, max_self, NNReal.coe_zero]
    exact le_rfl
  obtain ⟨y, hy0, hy⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hy' : ∀ t ∈ Ioo (-T) T, HasDerivAt y (G (y t)) t := fun t ht ↦
    (hy t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hyc : ContinuousOn y (Icc (-T) T) := fun t ht ↦ (hy t ht).continuousWithinAt
  -- where the cut-off is one
  obtain ⟨A, hKA, hAo, hA1⟩ : ∃ A : Set E, K ⊆ A ∧ IsOpen A ∧ ∀ x ∈ A, χ x = 1 ∧ x ∈ Ω := by
    refine ⟨interior {x | χ x = 1} ∩ Ω, fun x hx ↦ ⟨?_, hKΩ hx⟩, isOpen_interior.inter hΩ,
      fun x hx ↦ ⟨interior_subset hx.1, hx.2⟩⟩
    exact subset_interior_iff_mem_nhdsSet.2 hχ1 hx
  have good : ∀ τ, 0 < τ → τ ≤ T → (∀ t ∈ Ioo (-τ) τ, y t ∈ A) → ∀ t ∈ Ioo (-τ) τ, y t ∈ K := by
    intro τ h1 h2 h3
    refine hap τ h1 h2 y hy0 fun t ht ↦ ⟨?_, (hA1 _ (h3 t ht)).2⟩
    have := hy' t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa [hG, (hA1 _ (h3 t ht)).1] using this
  suffices hall : ∀ t ∈ Ioo (-T) T, y t ∈ K by
    refine ⟨y, hy0, fun t ht ↦ ⟨?_, hall t ht⟩⟩
    simpa [hG, (hA1 _ (hKA (hall t ht))).1] using hy' t ht
  refine good T hT le_rfl ?_
  -- continuity argument on `σ = |t|`
  by_contra hbad
  push Not at hbad
  obtain ⟨t₁, ht₁, hn₁⟩ := hbad
  set S : Set ℝ := {σ | σ ∈ Icc 0 |t₁| ∧ ¬ (y σ ∈ A ∧ y (-σ) ∈ A)} with hS
  have ht₁T : |t₁| < T := abs_lt.2 ht₁
  have hSne : S.Nonempty := by
    refine ⟨|t₁|, ⟨abs_nonneg _, le_rfl⟩, fun h ↦ hn₁ ?_⟩
    rcases abs_choice t₁ with e | e
    · rw [e] at h; exact h.1
    · rw [e, neg_neg] at h; exact h.2
  have hc1 : ContinuousOn (fun σ ↦ y σ) (Icc 0 |t₁|) :=
    hyc.mono fun σ h ↦ ⟨by linarith [h.1], by linarith [h.2]⟩
  have hc2 : ContinuousOn (fun σ ↦ y (-σ)) (Icc 0 |t₁|) :=
    hyc.comp continuous_neg.continuousOn fun σ h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩
  have hScl : IsClosed S := by
    have := (hc1.prodMk hc2).preimage_isClosed_of_isClosed isClosed_Icc
      ((hAo.prod hAo).isClosed_compl)
    have e : S = Icc 0 |t₁| ∩ (fun x ↦ (y x, y (-x))) ⁻¹' (A ×ˢ A)ᶜ := by
      ext σ; simp [hS]
    rwa [e]
  have hSb : BddBelow S := ⟨0, fun σ h ↦ h.1.1⟩
  obtain ⟨hσI, hσn⟩ := hScl.csInf_mem hSne hSb
  set σ := sInf S
  have hlt : ∀ r, 0 ≤ r → r < σ → y r ∈ A ∧ y (-r) ∈ A := by
    intro r h0r hr
    by_contra h
    exact absurd (csInf_le hSb (show r ∈ S from ⟨⟨h0r, hr.le.trans hσI.2⟩, h⟩)) (not_le.2 hr)
  have hσ0 : 0 < σ := by
    refine hσI.1.lt_of_ne fun e ↦ hσn ?_
    rw [← e, neg_zero, hy0]; exact ⟨hKA hy₀, hKA hy₀⟩
  have hin : ∀ t ∈ Ioo (-σ) σ, y t ∈ K := by
    refine good σ hσ0 (hσI.2.trans ht₁T.le) fun t ht ↦ ?_
    rcases le_total 0 t with h | h
    · exact (hlt t h ht.2).1
    · simpa using (hlt (-t) (by linarith) (by linarith [ht.1])).2
  have hcl : ∀ t ∈ Icc (-σ) σ, y t ∈ K := by
    intro t ht
    have h2 : t ∈ closure (Ioo (-σ) σ) := by rwa [closure_Ioo (by linarith)]
    have h3 : ContinuousWithinAt y (Ioo (-σ) σ) t :=
      (hyc t ⟨by linarith [ht.1, hσI.2], by linarith [ht.2, hσI.2]⟩).mono
        fun r hr ↦ ⟨by linarith [hr.1, hσI.2], by linarith [hr.2, hσI.2]⟩
    exact hK.isClosed.closure_subset (h3.mem_closure h2 hin)
  exact hσn ⟨hKA (hcl σ ⟨by linarith, le_rfl⟩), hKA (hcl (-σ) ⟨le_rfl, by linarith⟩)⟩

end Saari
