import SawBound.LowerBound
open scoped ENNReal Topology
open Filter Finset
noncomputable section
namespace SawBound
abbrev Irred := {w : List Step // IsIrredBridge w}
def mass (x : ℝ≥0∞) : ℝ≥0∞ := ∑' w : Irred, x ^ w.val.length

theorem strict_mass {x : ℝ} (hx : 0 < x) (h : 1 < mass (ENNReal.ofReal x)) :
    1 / x < mu := by
  classical
  rw [mass, tsum_eq_iSup_sum, lt_iSup_iff] at h
  obtain ⟨s, hs⟩ := h
  have hreal : 1 < ∑ w ∈ s, x ^ w.val.length := by
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    simpa only [ENNReal.ofReal_pow hx.le] using hs
  have cont : Continuous (fun t : ℝ => ∑ w ∈ s, t ^ w.val.length) := by fun_prop
  have ev : ∀ᶠ t in 𝓝[<] x, 1 < ∑ w ∈ s, t ^ w.val.length :=
    (cont.continuousWithinAt.eventually (lt_mem_nhds hreal))
  obtain ⟨t,ht,htx,hts⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds hx)).and ((show ∀ᶠ t in 𝓝[<] x, t < x from self_mem_nhdsWithin).and ev)).exists
  change t < x at htx
  apply lt_of_lt_of_le (one_div_lt_one_div_of_lt ht htx)
  by_cases hc : Summable fun n => (c n : ℝ) * t ^ n
  · have ha : Summable fun n => (a n : ℝ) * t ^ n := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hc
      have hc' : a n ≤ c n := by
        unfold a c
        exact Fintype.card_le_of_injective
          (fun p => ⟨p.val,p.property.1.2.1⟩) (by intro u v e; simpa [Subtype.ext_iff] using e)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (by positivity)
    let len := fun w : Irred => w.val.length
    refine mu_ge_of_finset_certificate a t ht (fun _ => le_rfl) ha (s.image len) (hts.le.trans ?_)
    rw [← sum_fiberwise_of_maps_to (fun w hw => mem_image_of_mem len hw)]
    apply sum_le_sum
    intro n _
    have hcard : (s.filter (fun w => len w = n)).card ≤ a n := by
      rw [← card_irredSet]
      apply card_le_card_of_injOn Subtype.val
      · intro w hw
        have hw' := (mem_filter.mp hw).2
        exact mem_irredSet.mpr ⟨hw',w.property⟩
      · exact Subtype.val_injective.injOn
    calc
      _ = ∑ _w ∈ s.filter (fun w => len w = n), t ^ n := by
        apply sum_congr rfl
        intro w hw
        rw [show w.val.length = n from (mem_filter.mp hw).2]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  · exact mu_ge_of_not_summable ht hc
end SawBound
