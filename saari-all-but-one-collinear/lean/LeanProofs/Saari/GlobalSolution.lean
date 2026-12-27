import LeanProofs.Saari.Continuation

/-!
# Gluing solutions on longer and longer intervals

A field that is continuously differentiable on an open set has at most one solution with a given
initial value. So solutions on all intervals `(-T, T)` fit together to one solution on the line.
-/

open Set Filter Topology

namespace Saari

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eq_of_solutions {F : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) {T : ℝ}
    (hT : 0 < T) {f g : ℝ → E} (h0 : f 0 = g 0)
    (hf : ∀ t ∈ Ioo (-T) T, HasDerivAt f (F (f t)) t ∧ f t ∈ Ω)
    (hg : ∀ t ∈ Ioo (-T) T, HasDerivAt g (F (g t)) t ∧ g t ∈ Ω) :
    ∀ t ∈ Ioo (-T) T, f t = g t := by
  have key : ∀ t ∈ Ioo (-T) T, f t = g t → f =ᶠ[𝓝 t] g := by
    intro t ht e
    obtain ⟨K, V, hV, hL⟩ :=
      ((hF _ (hf t ht).2).contDiffAt (hΩ.mem_nhds (hf t ht).2)).exists_lipschitzOnWith
    have hn := isOpen_Ioo.mem_nhds ht
    refine ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ V)
      (Eventually.of_forall fun _ ↦ hL) ?_ ?_ e
    · filter_upwards [hn, (hf t ht).1.continuousAt hV] with r h1 h2 using ⟨(hf r h1).1, h2⟩
    · rw [e] at hV
      filter_upwards [hn, (hg t ht).1.continuousAt hV] with r h1 h2 using ⟨(hg r h1).1, h2⟩
  have hsub := isPreconnected_Ioo.subset_of_closure_inter_subset (s := Ioo (-T) T)
    (u := {t | f =ᶠ[𝓝 t] g}) isOpen_setOfPred_eventually_nhds
    ⟨0, ⟨by linarith, hT⟩, key 0 ⟨by linarith, hT⟩ h0⟩ (by
      rintro t ⟨hc, ht⟩
      refine key t ht ?_
      have h1 : ContinuousAt (fun r ↦ f r - g r) t :=
        (hf t ht).1.continuousAt.sub (hg t ht).1.continuousAt
      have h2 : f t - g t ∈ closure ({0} : Set E) :=
        h1.continuousWithinAt.mem_closure hc fun r hr ↦ by
          simp only [mem_singleton_iff, sub_eq_zero]; exact EventuallyEq.eq_of_nhds (show f =ᶠ[𝓝 r] g from hr)
      rw [closure_singleton] at h2
      exact sub_eq_zero.1 h2)
  exact fun t ht ↦ EventuallyEq.eq_of_nhds (show f =ᶠ[𝓝 t] g from hsub ht)

theorem exists_global_solution {F : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    {y₀ : E} (h : ∀ T : ℝ, 0 < T → ∃ y : ℝ → E, y 0 = y₀ ∧
      ∀ t ∈ Ioo (-T) T, HasDerivAt y (F (y t)) t ∧ y t ∈ Ω) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ ∀ t, HasDerivAt y (F (y t)) t ∧ y t ∈ Ω := by
  choose! y h0 hy using h
  have agree : ∀ T, 0 < T → ∀ t ∈ Ioo (-T) T, y (|t| + 1) t = y T t := by
    intro T hT t ht
    have hp : 0 < |t| + 1 := by positivity
    have hm : 0 < min (|t| + 1) T := lt_min hp hT
    refine eq_of_solutions hΩ hF hm (by rw [h0 _ hp, h0 _ hT])
      (fun r hr ↦ hy _ hp r ⟨?_, ?_⟩) (fun r hr ↦ hy _ hT r ⟨?_, ?_⟩) t ?_
    · linarith [hr.1, min_le_left (|t| + 1) T]
    · linarith [hr.2, min_le_left (|t| + 1) T]
    · linarith [hr.1, min_le_right (|t| + 1) T]
    · linarith [hr.2, min_le_right (|t| + 1) T]
    · have : |t| < min (|t| + 1) T := lt_min (by linarith) (abs_lt.2 ht)
      exact abs_lt.1 this
  refine ⟨fun t ↦ y (|t| + 1) t, by simpa using h0 1 one_pos, fun t ↦ ?_⟩
  have hp : 0 < |t| + 1 := by positivity
  have ht : t ∈ Ioo (-(|t| + 1)) (|t| + 1) := abs_lt.1 (by linarith)
  refine ⟨(hy _ hp t ht).1.congr_of_eventuallyEq ?_, (hy _ hp t ht).2⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using agree _ hp r hr

end Saari
