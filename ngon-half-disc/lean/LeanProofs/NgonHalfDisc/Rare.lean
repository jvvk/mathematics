import LeanProofs.NgonHalfDisc.Binomial
noncomputable section
open MeasureTheory Real Set
namespace Ngon

-- Bound the exceptional contribution itself. Split the layers at s = z²/4.
theorem rare_bound (k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hu : z < 1) :
    (∫ y in {y | z < Z y}, R y^(k+1) ∂law k) ≤
      3*((k:ℝ)+1)^2*exp (-(k*z/10)) := by
  let E := {y : Vec k | z < Z y}
  have hm : MeasurableSet E := by
    have h : E = ⋃ i, {y : Vec k | z < X y i} := by
      ext y; simp [E,Z,Finset.lt_sup'_iff]
    rw [h]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const ((continuous_full i).div_const _).measurable
  let a := z^2/4
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 2/5 := by unfold a; nlinarith
  let f := fun y : Vec k => R y^(k+1)
  let c := (1+a)^(k+1)
  have hf : Integrable f (law k) := integrable_R _
  have hi := hf.indicator hm
  have hj := (integrable_const (μ := law k) c).indicator hm
  have h := layer_majorant k ha ha' ((hf.sub' hi).add hj) (by
    intro y
    simp only [Pi.add_apply]
    by_cases hy : y ∈ E
    · rw [indicator_of_mem hy,indicator_of_mem hy,sub_self,zero_add]
      exact pow_le_pow_left₀ (le_min (zero_le_one.trans (R_ge _)) (by positivity))
        (min_le_right _ _) _
    rw [indicator_of_notMem hy,indicator_of_notMem hy,sub_zero,add_zero]
    exact pow_le_pow_left₀ (le_min (zero_le_one.trans (R_ge _)) (by positivity))
      (min_le_left _ _) _)
  simp only [Pi.add_apply,integral_add (hf.sub' hi) hj,integral_sub hf hi,
    integral_indicator_const _ hm,smul_eq_mul,integral_indicator hm] at h
  let b := exp (-(k*z/10))
  have hb : 0 < b := exp_pos _
  have he : (1-z/10)^k ≤ b := by
    have h₁ : 1-z/10 ≤ exp (-(z/10)) := by linarith [add_one_le_exp (-(z/10))]
    exact (pow_le_pow_left₀ (by linarith) h₁ k).trans_eq (by
      rw [← exp_nat_mul]; unfold b; congr 1; ring)
  have hl : (law k).real E * c ≤ 2*((k:ℝ)+1)^2*b := by
    have ht : (1-z)*(1+a) ≤ 1-z/10 := by
      unfold a; nlinarith [pow_nonneg hz 3]
    have h₁ := (pow_le_pow_left₀ (by positivity : 0 ≤ (1-z)*(1+a)) ht k).trans he
    have h₂ : ((k:ℝ)+1)*(1+a) ≤ 2*((k:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
    apply (mul_le_mul_of_nonneg_right (max_tail k hz hu) (show 0 ≤ c by unfold c; positivity)).trans
    unfold c
    rw [pow_succ,show ((k:ℝ)+1)*(1-z)^k*((1+a)^k*(1+a)) =
      ((k:ℝ)+1)*(1+a)*((1-z)*(1+a))^k by rw [mul_pow]; ring]
    exact mul_le_mul h₂ h₁ (by positivity) (by positivity)
  have hr : (∫ s in a..(2/5:ℝ), H s^k) ≤ b := by
    apply (intervalIntegral.integral_mono_on ha' (H_int k ha ha')
      (intervalIntegrable_const (c := b)) (fun s hs => ?_)).trans
    · rw [intervalIntegral.integral_const,smul_eq_mul]; nlinarith
    have hp := ha.trans hs.1
    have h₁ : z/2 ≤ √s := (Real.le_sqrt (by positivity) hp).mpr (by
      unfold a at hs; linarith [hs.1])
    exact (pow_le_pow_left₀ (H_range hp).1
      (show H s ≤ 1-z/10 by linarith [H_all hp hs.2]) _).trans he
  unfold moment at h
  unfold f at h
  change (∫ y in E, R y^(k+1) ∂law k) ≤ 3*((k:ℝ)+1)^2*b
  linarith [mul_le_mul_of_nonneg_left hr (sq_nonneg ((k:ℝ)+1))]

theorem rare_G (k : ℕ) (hk : 1 ≤ k) :
    (∫ y in {y | ((k:ℝ)+1)^(-(2:ℝ)/3) < Z y}, R y^(k+1) ∂law k) ≤
      3*((k:ℝ)+1)^2*exp (-(((k:ℝ)+1)^((1:ℝ)/3)/20)) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 1 < (k:ℝ)+1 := by linarith
  apply (rare_bound _ (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num : -(2:ℝ)/3 < 0))).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp,show (1:ℝ)/3 = 1+(-2)/3 by norm_num,
    Real.rpow_add (by positivity),Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ ((k:ℝ)+1)^(-(2:ℝ)/3))]
end Ngon
