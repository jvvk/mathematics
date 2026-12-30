import LeanProofs.SortTime.Rates
import LeanProofs.SortTime.Samples

/-! Rates for the prefix capacity and the pair test. Here t is the fourth root of n. -/
namespace SortTime
noncomputable section
open Real Filter

theorem quarter_scale : ∀ᶠ n : ℕ in atTop, ∀ m, Admissible m n →
    2 ≤ m ∧ 16384 * (m : ℝ) ^ 2 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound
    (by positivity : 0 < log 2 / (128 * 4096))
  filter_upwards [log_scale 1 (by norm_num), eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually h] with n hx hn h1
  intro m ha
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n : ℝ) := by linarith
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg hn'),
    abs_of_nonneg (rpow_nonneg hn0.le ((1 : ℝ) / 8))] at h1
  have h2 : 128 * 4096 * logb 2 n ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by
    unfold logb
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hm : 128 * (m : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 8) := by linarith [ha.2]
  have he : ((n : ℝ) ^ ((1 : ℝ) / 8)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul_natCast hn0.le]; norm_num
  refine ⟨by exact_mod_cast (by linarith [ha.1, hx.1] : (2 : ℝ) ≤ m), ?_⟩
  linarith [pow_le_pow_left₀ (by positivity) hm 2]

variable {n : ℕ} {t : ℝ}

theorem q_window (ht : 16 ≤ t) (he : t ^ 4 = n) :
    (2 : ℝ) ^ qSize n ≤ t ^ 2 ∧ t ^ 2 ≤ 2 * (2 : ℝ) ^ qSize n ∧
    (∀ i : ℕ, i < pSize n → (2 : ℝ) ^ i ≤ t ^ 5) := by
  have ht0 : 0 < t := by linarith
  have hn : 1 ≤ (n : ℝ) := he ▸ (one_le_pow₀ (by linarith : 1 ≤ t))
  have hx := logb_nonneg (by norm_num : (1 : ℝ) < 2) hn
  have hlog : logb 2 n = 4 * logb 2 t := by rw [← he, logb_pow]; norm_num
  have hq : (qSize n : ℝ) ≤ logb 2 n / 2 := Nat.floor_le (by positivity)
  have hq' : logb 2 n / 2 < qSize n + (1 : ℝ) := Nat.lt_floor_add_one _
  have hp : (pSize n : ℝ) ≤ 5 * logb 2 n / 4 := Nat.floor_le (by positivity)
  refine ⟨?_,?_, fun i hi => ?_⟩
  · rw [← logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity),
      logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
    push_cast; linarith
  · rw [← logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity),
      logb_pow, logb_mul (by norm_num) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
    push_cast; linarith
  · rw [← logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity),
      logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
    push_cast
    linarith [show (i : ℝ) < pSize n by exact_mod_cast hi]

theorem width_window (ht : 16 ≤ t) (he : t ^ 4 = n) :
    (width n : ℝ) ≤ t ^ 3 ∧ t ^ 3 ≤ (width n : ℝ) + 1 := by
  have ht0 : 0 < t := by linarith
  have h1 : (width n : ℝ) ^ 4 ≤ (n : ℝ) ^ 3 :=
    by exact_mod_cast (show width n ^ 4 ≤ n ^ 3 from Nat.pow_nthRoot_le_iff.mpr (Or.inl (by decide)))
  have h2 : (n : ℝ) ^ 3 < ((width n : ℝ) + 1) ^ 4 :=
    by exact_mod_cast Nat.lt_pow_nthRoot_add_one (by decide : 4 ≠ 0) (n ^ 3)
  have h : (t ^ 3) ^ 4 = (n : ℝ) ^ 3 := by rw [← he]; ring
  constructor
  · exact le_of_not_gt fun hlt => (h1.trans_eq h.symm).not_gt
      (pow_lt_pow_left₀ hlt (by positivity) (by decide))
  · exact le_of_not_gt fun hlt => (h.trans_lt h2).not_ge (pow_le_pow_left₀ (by positivity) hlt.le _)

theorem pair_arith {u I Q R : ℝ} (ht : 16 ≤ t) (hR : 0 ≤ R) (h : 576 * R ≤ t)
    (hu : t ^ 4 ≤ 3 * u) (hi : 0 < I) (hi' : I ≤ t ^ 5) (hq : 0 < Q) (hq' : Q ≤ t ^ 2) :
    R ≤ I / Q * (min ((u / (I * 4)) ^ 2) (u / (I * 4)) / 4) := by
  have ht0 : 0 < t := by linarith
  have hu0 : 0 ≤ u := by linarith [show 0 < t ^ 4 by positivity]
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ)<4), mul_min_of_nonneg _ _ (by positivity)]
  apply le_min
  · have he : 576 * R * I * Q ≤ (t ^ 4) ^ 2 := by
      have h1 := mul_le_mul h hi' hi.le ht0.le
      have h2 := mul_le_mul h1 hq' hq.le (by positivity)
      linarith
    field_simp
    linarith [pow_le_pow_left₀ (by positivity) hu 2]
  · have he : 48 * R * Q ≤ t ^ 4 := by
      have h1 : 48 * R ≤ t ^ 2 := by nlinarith
      have h2 := mul_le_mul h1 hq' hq.le (sq_nonneg _)
      linarith
    field_simp
    linarith

theorem pair_scale {R : ℝ} (ht : 16 ≤ t) (he : t ^ 4 = n)
    (hR : 0 ≤ R) (hr : 576 * R ≤ t) (i : ℕ) (hi : qSize n ≤ i) (hi' : i < pSize n) :
    R ≤ pairRate n i (qSize n) := by
  obtain ⟨hq, _, hp⟩ := q_window ht he
  have hn : 2 ≤ n := by
    exact_mod_cast (show (2 : ℝ) ≤ n by linarith [pow_le_pow_left₀ (by norm_num) ht 4])
  have hu : t ^ 4 ≤ 3 * ((n / 2 : ℕ) : ℝ) := by rw [he]; exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
  unfold pairRate
  dsimp only
  have hp2 : (2 : ℝ) ^ (i - qSize n) = 2 ^ i / 2 ^ qSize n := by
    rw [eq_div_iff (by positivity),← pow_add, Nat.sub_add_cancel hi]
  rw [hp2, one_div, inv_pow,← div_eq_mul_inv, pow_add]
  norm_num
  exact pair_arith ht hR hr hu (by positivity) (hp i hi') (by positivity) hq

theorem prefix_scale {R : ℝ} (ht : 16 ≤ t) (he : t ^ 4 = n) (hr : R ≤ t) :
    width n ≤ n ∧ log 2 * width n - n / 4 ≤ -R ∧ R ≤ log 2 * width n ∧
    (n : ℝ) * (1 / 2) ^ qSize n - log 2 * width n ≤ -R := by
  obtain ⟨h1, h2⟩ := width_window ht he
  have h3 := (q_window ht he).2.1
  have ht0 : 0 < t := by linarith
  have ha : (n : ℝ) * (1 / 2) ^ qSize n ≤ 2 * t ^ 2 := by
    rw [one_div, inv_pow,← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg t)]
  have hb : t ≤ t ^ 2 := by nlinarith
  have hc : 16 * t ^ 2 ≤ t ^ 3 := by linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg t)]
  have hd : 16 * t ^ 3 ≤ t ^ 4 := by
    linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ t ^ 3 by positivity)]
  have hlow : (width n : ℝ) / 2 ≤ log 2 * width n := by
    linarith [mul_le_mul_of_nonneg_right log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (width n)),
      Nat.cast_nonneg (α := ℝ) (width n)]
  have hhi : log 2 * width n ≤ (width n : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (width n)),
      Nat.cast_nonneg (α := ℝ) (width n)]
  exact ⟨by exact_mod_cast (by linarith : (width n : ℝ) ≤ n), by linarith, by linarith, by linarith⟩

theorem counting_cost {m : ℕ} (hm : 2 ≤ m) :
    (m : ℝ) * (exp (-(8 * (m : ℝ) ^ 2)) + exp (-(8 * (m : ℝ) ^ 2))) +
      m.factorial * (exp (-(8 * (m : ℝ) ^ 2)) + (m : ℝ) ^ 2 * exp (-(8 * (m : ℝ) ^ 2))) ≤
      (m : ℝ) ^ (-(5 : ℝ)) := by
  let x := (m : ℝ) ^ 2
  have hm' : 2 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m : ℝ) := by linarith
  have hx : 4 ≤ x := by unfold x; nlinarith
  have hmx : (m : ℝ) ≤ x := by unfold x; nlinarith
  have h1 := add_one_le_exp x
  have h2 : (m.factorial : ℝ) ≤ exp x := by
    have h3 : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast m.factorial_le_pow
    refine h3.trans ?_
    rw [show x = (m : ℝ) * m from sq _, exp_nat_mul]
    exact pow_le_pow_left₀ hm0.le (by linarith [add_one_le_exp (m : ℝ)]) _
  have h3 : (2 : ℝ) * m + m.factorial * (1 + x) ≤ exp (3 * x) := by
    have h4 := mul_le_mul h2 (show 1 + x ≤ exp x by linarith)
      (by linarith : 0 ≤ 1 + x) (exp_pos _).le
    rw [show 3 * x = x + x + x by ring, exp_add, exp_add]
    have h5 : exp x ≤ exp x * exp x := by nlinarith
    linarith [mul_le_mul_of_nonneg_right (show 3 ≤ exp x by linarith)
      (by positivity : 0 ≤ exp x * exp x)]
  calc
    _ = (2 * (m : ℝ) + m.factorial * (1 + x)) * exp (-(8 * x)) := by unfold x; ring
    _ ≤ exp (3 * x) * exp (-(8 * x)) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, Real.rpow_def_of_pos hm0, exp_le_exp]
      linarith [log_le_sub_one_of_pos hm0]

end
end SortTime
