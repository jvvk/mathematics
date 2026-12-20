import UnitWeight
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma ticket_integrable (p q : Bias) (n : ℕ) (y r : Site) :
    Integrable (ticket n y r) (law p q) := by
  apply Integrable.indicator _ (traffic_meas ..)
  have m : Measurable (fun w => ((size w (y+r):ℝ)⁻¹)) :=
    (measurable_of_countable (fun k : ℕ => (k:ℝ)⁻¹)).comp (size_meas _)
  apply (integrable_const (μ:=law p q) (1:ℝ)).mono' m.aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases e : size w (y+r)=0
  · simp [e]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ size w (y+r) by omega))
lemma mass_balance (p q : Bias) (n : ℕ) :
    ∑ y ∈ offsets 1, mass p q (some (baseAt y)) n = 4*intensity p q n := by
  rw [←count_intensity,incoming]
  apply Finset.sum_congr rfl
  intro y _
  rw [mass,←integral_indicator_one (cells_meas ..)]
  simp_rw [←ticket_unit]
  rw [integral_finsetSum _ (fun _ _ => ticket_integrable ..)]
  apply Finset.sum_congr rfl
  intro r _
  rw [ticket,integral_indicator (traffic_meas ..)]
  rfl
#print axioms mass_balance
end Corner.Duration
