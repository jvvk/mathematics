import LeanProofs.SortTime.ExtraRisk

/-! Bounding the remaining costs at the scale of the forbidden interval. -/
namespace SortTime
noncomputable section
open Real
variable {m N r h l z L : ℕ}

theorem gap_scale (hm : 1 ≤ (m : ℝ)) (hl : (L : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4)) :
    14 * L * (32768 / √(m : ℝ)) ≤ 917504 * (m : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hp : 0 < (m : ℝ) := by linarith
  have he : (m : ℝ) ^ (-(1 : ℝ) / 4) * √(m : ℝ) = (m : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [sqrt_eq_rpow,← rpow_add hp]; norm_num
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith

theorem extra_cost_bound
    (hm : 1 ≤ (m : ℝ)) (hbig : 524288 * logb 2 m ≤ m) (hr : (m : ℝ) ≤ 8192 * r)
    (hh : h ≤ m) (hz : z ≤ m)
    (hl : 8 * logb 2 m ≤ L) (hl' : (L : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 4))
    (hb : basicCost N m r h l z ≤ 6 * (m : ℝ) ^ (-(5 : ℝ))) :
    extraCost N m r h l z L ((m : ℝ) ^ (-(1 : ℝ) / 4)) ≤
      1000000 * (m : ℝ) ^ (-(1 : ℝ) / 4) := by
  have hp : 0 < (m : ℝ) := by linarith
  have hx : 0 ≤ logb 2 m := logb_nonneg (by norm_num) hm
  have hn : log m ≤ logb 2 m := by
    have he : logb 2 m * log 2 = log m := div_mul_cancel₀ _ (by positivity)
    nlinarith [log_two_lt_d9]
  let u := 1 / (m : ℝ) ^ 8
  have hu : 0 ≤ u := by unfold u; positivity
  have e1 : exp (m * (1 / 2 : ℝ) ^ 15 - log 2 * r) ≤ u := by
    apply exp_small hm
    nlinarith [log_two_gt_d9]
  have e2 : exp (-(m : ℝ) * (1 / 2) ^ 16) ≤ u := by
    apply exp_small hm
    linarith
  have e3 : (1 / 2 : ℝ) ^ L ≤ u := half_small hm hl
  have hh' : (h : ℝ) ≤ m := by exact_mod_cast hh
  have hz' : (z : ℝ) ≤ m := by exact_mod_cast hz
  have he : (z : ℝ) ^ 2 + z ≤ 2 * (m : ℝ) ^ 2 := by nlinarith
  have h1 := mul_le_mul hh' e2 (by positivity) (by positivity)
  have h2 := mul_le_mul he e3 (by positivity) (by positivity)
  have h3 := gap_scale hm hl'
  have h4 : (m : ℝ) ^ 2 * u ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
    unfold u
    rw [Real.rpow_neg hp.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    nlinarith
  have h5 : (m : ℝ) ^ (-(5 : ℝ)) ≤ (m : ℝ) ^ (-(1 : ℝ) / 4) :=
    rpow_le_rpow_of_exponent_le hm (by norm_num)
  have h6 : suffixCost N m r l z ≤ 6 * (m : ℝ) ^ (-(5 : ℝ)) := by
    unfold basicCost lateCost at hb
    exact le_trans (by
      apply le_add_of_le_of_nonneg _ (by positivity)
      exact le_add_of_nonneg_left (by positivity)) hb
  have h7 := mul_le_mul_of_nonneg_right hm hu
  have h8 := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith) hu
  unfold extraCost
  linarith [show 0 ≤ (m : ℝ) ^ (-(1 : ℝ) / 4) by positivity]

end
end SortTime
