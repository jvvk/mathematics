import LeanProofs.NgonHalfDisc.Envelope
noncomputable section
open MeasureTheory Set Real Filter Topology
namespace Ngon.Envelope
variable {k : ℕ}

lemma score_fiber_null (x : Vec k) :
    volume {u | join u x ∈ {y | score y = π} ∩ simplex (k+1)} = 0 := by
  let t := slack x
  let B := ∑ i, sin (x i)
  let a := arccos ((π-B)/(2*sin (t/2)))
  apply measure_mono_null (t := ({t/2+a} ∪ {t/2-a}))
    _ (measure_union_null (measure_singleton _) (measure_singleton _))
  rintro u ⟨he,hs⟩
  simp only [simplex,join,mem_ofPred_eq,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Fin.cons_zero,Fin.cons_succ] at hs
  have hu : u < t := lt_sub_iff_add_lt.mpr hs.2
  have hl := hs.1.1
  have h₀ := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hs.1.2 i)
  have ht : t ≤ turn := sub_le_self _ h₀
  have hh : B + (sin u + sin (t-u)) = π := by
    simp only [mem_ofPred_eq,score,join,slack,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ] at he
    unfold t B slack
    rw [show turn-∑ i,x i-u = turn-(u+∑ i,x i) by ring]
    linarith
  rw [last_pair] at hh
  rcases ht.eq_or_lt with ht|ht
  · have hz : ∑ i,x i = 0 := by unfold t slack at ht; linarith
    have hx (i) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs.1.2 j)).mp hz
      i (Finset.mem_univ _)
    simp [ht,B,hx,turn] at hh
    exact (pi_pos.ne hh).elim
  have hp : t/2 < π := by unfold turn at ht; linarith
  have hsin : 0 < 2*sin (t/2) := mul_pos (by norm_num)
    (sin_pos_of_pos_of_lt_pi (by linarith) hp)
  have hc : cos (u-t/2) = (π-B)/(2*sin (t/2)) := (eq_div_iff hsin.ne').mpr (by linarith)
  have ha : |u-t/2| = a := by
    rw [show a = arccos _ from rfl,← hc,← cos_abs,
      arccos_cos (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  rcases (abs_eq (by rw [← ha]; exact abs_nonneg _)).mp ha with h|h
  · exact Or.inl (show u = t/2+a by linarith)
  · exact Or.inr (show u = t/2-a by linarith)

lemma score_null (k : ℕ) : law (k+1) {y | score y = π} = 0 := by
  have hm : MeasurableSet ({y | score y = π} ∩ simplex (k+1)) :=
    (measurableSet_eq_fun continuous_score.measurable measurable_const).inter measurable_simplex
  rw [law_apply,← join_law.measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply_symm (hm.preimage join_law.measurable)]
  change _ * (∫⁻ x : Vec k, volume {u | join u x ∈ {y | score y = π} ∩ simplex (k+1)}) = 0
  simp only [score_fiber_null,lintegral_zero,mul_zero]

theorem boundary_null (k : ℕ) : law (k+1) {y | value (units y) = 0} = 0 := by
  rw [← compl_compl {y : Vec (k+1) | value (units y) = 0},← mem_ae_iff]
  have h : ∀ᵐ y ∂law (k+1), score y ≠ π := by simpa [ae_iff] using score_null k
  filter_upwards [ae_simplex,h] with y hy he
  change value (units y) ≠ 0
  have hp := pi_pos
  have u (i) : π*units y i = full y i := mul_div_cancel₀ _ hp.ne'
  by_cases ha : ∃ i, π < full y i
  · obtain ⟨i,hi⟩ := ha
    have hl : 1 < units y i := (lt_div_iff₀ hp).mpr (by simpa using hi)
    have h₁ : f (units y i) < 0 := by
      rw [f,ite_eq_right hl.not_ge]
      exact mul_neg_of_pos_of_neg hp (by linarith)
    have h₂ := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ =>
      (f_le (div_nonneg (full_nonneg hy j) hp.le)).trans_eq (u j)
    have h₃ := full_sum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),turn] at h₃
    rw [value,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    unfold units at *
    linarith
  have h₁ (i) : f (units y i) = sin (full y i) := by
    have hi := le_of_not_gt (show ¬π < full y i from fun hi => ha ⟨i,hi⟩)
    rw [f,ite_eq_left (show units y i ≤ 1 from (div_le_one hp).mpr hi),u]
  rw [value,sub_ne_zero]
  rw [score_full] at he
  simp_rw [h₁]
  exact he

theorem band_limit (k : ℕ) :
    Tendsto (fun r : ℝ => (law (k+1)).real {y | |value (units y)| ≤ r}) (𝓝[>] 0) (𝓝 0) := by
  have hf : Measurable f :=
    Measurable.ite (measurableSet_le measurable_id measurable_const) (by fun_prop) (by fun_prop)
  have hx : Measurable (fun y : Vec (k+1) => value (units y)) :=
    (Finset.measurable_fun_sum _ fun i _ =>
      hf.comp ((continuous_full i).div_const _).measurable).sub measurable_const
  let s (r : ℝ) := {y : Vec (k+1) | |value (units y)| ≤ r}
  have h := tendsto_measure_biInter_gt (μ := law (k+1)) (a := (0:ℝ)) (s := s)
    (fun r _ => (measurableSet_le (continuous_abs.measurable.comp hx) measurable_const).nullMeasurableSet)
    (fun _ _ _ h _ hy => le_trans hy h) ⟨1,zero_lt_one,measure_ne_top _ _⟩
  have he : (⋂ r, ⋂ (_ : r > 0), s r) = {y | value (units y) = 0} := by
    ext y
    simp only [mem_iInter,s,mem_ofPred_eq]
    constructor
    · intro h₁
      by_contra hn
      have hp := abs_pos.mpr hn
      linarith [h₁ _ (half_pos hp)]
    · intro h₁ r hr; simp [h₁,hr.le]
  rw [he,boundary_null] at h
  simpa [measureReal_def,s,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
end Ngon.Envelope
