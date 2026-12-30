import LeanProofs.SortTime.BasicRisk

/-! The basic exceptional probability is at most six times m to the power −5. -/
namespace SortTime
noncomputable section
open Real
variable {m N h r l z : ℕ}

theorem half_small (hm : 1 ≤ (m : ℝ)) (hh : 8 * logb 2 m ≤ h) :
    (1 / 2 : ℝ) ^ h ≤ 1 / (m : ℝ) ^ 8 := by
  have hp : 0 < (m : ℝ) := by linarith
  have he : (m : ℝ) ^ 8 ≤ (2 : ℝ) ^ h := by
    rw [← logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity),
      logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num; exact hh
  rw [one_div, inv_pow, one_div]
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) he

theorem exp_small (hm : 1 ≤ (m : ℝ)) {x : ℝ} (hx : x ≤ -8 * log m) :
    exp x ≤ 1 / (m : ℝ) ^ 8 := by
  have hp : 0 < (m : ℝ) := by linarith
  rw [one_div,← congrArg Inv.inv (exp_log (by positivity : 0 < (m : ℝ) ^ 8)),
    ← exp_neg, exp_le_exp, log_pow]
  norm_num; linarith

theorem basic_cost_bound (hm : 1 ≤ (m : ℝ)) (hh : 8 * logb 2 m ≤ h)
    (hl : 64 * logb 2 m ≤ l) (hl' : (l : ℝ) ≤ 65 * logb 2 m)
    (hz : 510 * logb 2 m ≤ z)
    (hr : 120 * logb 2 m ≤ N * (1 / 2 : ℝ) ^ r) (hr' : N * (1 / 2 : ℝ) ^ r ≤ 256 * logb 2 m) :
    basicCost N m r h l z ≤ 6 * (m : ℝ) ^ (-(5 : ℝ)) := by
  let u := 1 / (m : ℝ) ^ 8
  have hp : 0 < (m : ℝ) := by linarith
  have hu : 0 ≤ u := by unfold u; positivity
  have hx : 0 ≤ logb 2 m := logb_nonneg (by norm_num) hm
  have hn : log m ≤ logb 2 m := by
    have he : logb 2 m * log 2 = log m := div_mul_cancel₀ _ (by positivity)
    nlinarith [log_two_lt_d9]
  have e1 : exp (log 2 * l - N * (1 / 2 : ℝ) ^ r / 2) ≤ u := by
    apply exp_small hm
    nlinarith [log_two_lt_d9]
  have e2 : exp (N * (1 / 2 : ℝ) ^ r - log 2 * z) ≤ u := by
    apply exp_small hm
    nlinarith [log_two_gt_d9]
  have e3 : exp (-(N : ℝ) * (1 / 2) ^ (r + 1)) ≤ u := by
    apply exp_small hm
    rw [pow_succ]; linarith
  have e4 : (1 / 2 : ℝ) ^ h ≤ u := half_small hm hh
  have e5 : (1 / 2 : ℝ) ^ l ≤ u := half_small hm (by linarith)
  have he : (((m - r : ℕ) : ℝ) ^ 2 + (m - r : ℕ)) ≤ 2 * (m : ℝ) ^ 2 := by
    have hb : ((m - r : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m r
    nlinarith
  have ht : basicCost N m r h l z ≤ (m : ℝ) ^ 2 * u + (u + u + m * u) + (2 * (m : ℝ) ^ 2) * u :=
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left e4 (by positivity))
      (add_le_add (add_le_add e1 e2) (mul_le_mul_of_nonneg_left e3 (by positivity))))
      (mul_le_mul he e5 (by positivity) (by positivity))
  have hu' : (m : ℝ) ^ 2 * u ≤ (m : ℝ) ^ (-(5 : ℝ)) := by
    unfold u
    rw [Real.rpow_neg hp.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp
    nlinarith
  have h1 := mul_le_mul_of_nonneg_right hm hu
  have h2 := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ (m : ℝ) ^ 2 by nlinarith) hu
  linarith

end
end SortTime
