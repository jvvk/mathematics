import Credits
import AnchorBudget
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
def totalW (p q : Bias) (h : ℕ) := ∑ A, W p q A h
lemma budget_integral (p q : Bias) :
    (∫⁻ w, ∑' x : Site, ∑ y ∈ offsets 1, countMark (anchored x y) 1 w ∂law p q) ≤ 4 := by
  have k (x y : Site) := unit_mean p q (anchor_meas x y)
  rw [lintegral_tsum (fun x => (Finset.measurable_fun_sum _
    (fun y _ => (k x y).1)).aemeasurable)]
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) (anchor_budget p q)
  rw [lintegral_finsetSum _ (fun y _ => (k x y).1)]
  exact sum_congr rfl fun y _ => (k x y).2.trans ofReal_measureReal
theorem split_mass (p q : Bias) : SplitMass (W p q) (totalW p q) := by
  refine ⟨W_nonneg p q,fun _ => rfl,fun n => ?_⟩
  have k (h : ℕ) (A : Phase) := outer_mean p q (orient_sign A h) (start A h) h
  have t (h : ℕ) := Mean.finite univ (fun A _ => k h A) (fun A _ => W_nonneg p q A h)
  have f := Mean.finite (range n) (fun h _ => t h)
    (fun h _ => sum_nonneg fun A _ => W_nonneg p q A h)
  have le : ENNReal.ofReal (∑ h ∈ range n, totalW p q h) ≤ 4 := by
    rw [show ENNReal.ofReal (∑ h ∈ range n, totalW p q h) = _ from f.2.symm]
    refine le_trans (lintegral_mono ?_) (budget_integral p q)
    intro w
    dsimp only
    simp_rw [credit_sum]
    have r := ENNReal.tsum_le_tsum fun x => credit_bound n x w
    simp_rw [sum_exchange (range n),sum_exchange univ] at r
    exact r
  simpa using (ENNReal.ofReal_le_iff_le_toReal (by norm_num : (4:ℝ≥0∞) ≠ ⊤)).mp le
#print axioms split_mass
end Corner.Mesh

