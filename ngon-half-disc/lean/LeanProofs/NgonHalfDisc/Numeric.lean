import LeanProofs.NgonHalfDisc.Enclosure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Radial integration and a decimal certificate for four vertices. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Quad

theorem polar (f : ℝ → ℝ) :
    (∫ y in ball, f (size y)) = 4 * π * ∫ r in (0:ℝ)..rad, r^2 * f (r^2) := by
  let g := (Iio rad).indicator (fun r => f (r^2))
  have he (x : EuclideanSpace ℝ (Fin 3)) :
      ball.indicator (fun y => f (size y)) x.ofLp = g ‖x‖ := by
    have h : size x.ofLp = ‖x‖^2 := by
      simp [size,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
    have h' : x.ofLp ∈ ball ↔ ‖x‖ < rad := by
      change size x.ofLp < rad^2 ↔ _
      rw [h,sq_lt_sq₀ (norm_nonneg _) rad_pos.le]
    simp [g,indicator,h',h]
  rw [← integral_indicator measurable_ball,
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp']
  change (∫ x : EuclideanSpace ℝ (Fin 3), ball.indicator (fun y => f (size y)) x.ofLp) = _
  simp_rw [he]
  rw [integral_fun_norm_addHaar]
  have hv : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = π*4/3 := by
    rw [measureReal_def,EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : 0 ≤ π*4/3)]
  rw [hv]
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  simp only [hd,show 3-1 = 2 by rfl,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat]
  have hg : (fun r : ℝ => r^2 * g r) = (Iio rad).indicator (fun r => r^2*f (r^2)) := by
    ext r; simp [g,indicator]
  rw [hg,setIntegral_indicator measurableSet_Iio,Ioi_inter_Iio,
    intervalIntegral.integral_of_le rad_pos.le,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  ring

lemma int_hi : IntegrableOn (fun y => hi (size y)) ball := by
  have hc : Continuous (fun y => hi (size y)) := by unfold hi size; fun_prop
  apply (hc.continuousOn.integrableOn_compact
    (isCompact_Icc (a := fun _ : Fin 3 => -rad) (b := fun _ => rad))).mono_set
  intro y hy
  have h (i : Fin 3) : |y i| ≤ rad := by
    apply le_of_sq_le_sq _ rad_pos.le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_of_lt hy)
  exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩

theorem integral_interval :
    (∫ y in ball, lo (size y)) ≤ volume.real good ∧
      volume.real good ≤ (∫ y in ball, hi (size y)) := by
  have h : ∀ᵐ y ∂volume.restrict ball, lo (size y) ≤ J y ∧ J y ≤ hi (size y) := by
    filter_upwards [ae_restrict_mem measurable_ball,ae_restrict_of_ae ae_nz] with y hy hz
    exact J_interval hy hz
  have hj (y : Vec 3) : 0 ≤ J y := Finset.prod_nonneg fun i _ => D_nonneg _
  have hm : Measurable J := by unfold J D E; fun_prop
  have hint : IntegrableOn J ball := by
    refine int_hi.integrable.mono' hm.aestronglyMeasurable ?_
    filter_upwards [h] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (hj y)]; exact hy.2
  rw [jacobian]
  constructor
  · apply integral_mono_of_nonneg _ hint.integrable (h.mono fun _ hy => hy.1)
    filter_upwards [ae_restrict_mem measurable_ball] with y hy
    change 0 ≤ 1 - size y / 4
    nlinarith [show size y < rad^2 from hy,rad_pos,radius_interval.2]
  · exact integral_mono_ae hint.integrable int_hi.integrable (h.mono fun _ hy => hy.2)

lemma integrate_poly (c : ℝ) :
    (∫ r in (0:ℝ)..rad, r^2 * (1-r^2/4+c*(r^2)^2)) =
      rad^3/3 - rad^5/20 + c*rad^7/7 := by
  have he : (fun r : ℝ => r^2 * (1-r^2/4+c*(r^2)^2)) =
      fun r => r^2 - r^4/4 + c*r^6 := by ext; ring
  rw [he,intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow,
    integral_pow,integral_pow]
  norm_num; ring

theorem p4_interval : 0.12623 < p 4 ∧ p 4 < 0.12667 := by
  obtain ⟨hl,hu⟩ := integral_interval
  rw [polar] at hl hu
  have h₁ := integrate_poly 0
  simp only [zero_mul,zero_div,add_zero] at h₁
  have h₂ := integrate_poly (1/32)
  simp only [one_div,inv_mul_eq_div] at h₂
  unfold lo at hl; unfold hi at hu
  rw [h₁] at hl
  rw [h₂] at hu
  obtain ⟨ha,hb⟩ := radius_interval
  have h (n : ℕ) := pow_le_pow_left₀ (by norm_num) ha.le n
  have h' (n : ℕ) := pow_le_pow_left₀ rad_pos.le hb.le n
  rw [p4_domain]
  have hp := pi_pos
  constructor
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 3/π^3))
    field_simp
    linarith [h 3,h' 5,pow_le_pow_left₀ hp.le pi_lt_d6.le 2]
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3/π^3)) _
    field_simp
    linarith [h' 3,h 5,h' 7,pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2]
end Ngon.Quad
