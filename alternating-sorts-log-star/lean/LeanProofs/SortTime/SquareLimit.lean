import LeanProofs.SortTime.SquareRisk

/-! Uniform numerical choices for the passage from squares to rectangles. -/
namespace SortTime
noncomputable section
open Real Filter

theorem choose_power (n : ℕ) (z : ℝ) (hz : 1 ≤ z) (hn : z ≤ n) :
    ∃ d : ℕ, d ≤ Nat.log 2 n ∧ z ≤ n * (1 / 2 : ℝ) ^ d ∧ n * (1 / 2 : ℝ) ^ d ≤ 2 * z := by
  let k := ⌊(n : ℝ) / z⌋₊
  have hz' : 0 < z := by linarith
  have hk : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hz').mpr hn)
  have hk' : k ≤ n := by
    have h : (k : ℝ) ≤ n := (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) hz)
    exact_mod_cast h
  let d := Nat.log 2 k
  refine ⟨d, Nat.log_mono_right hk',?_⟩
  have hlo : (2 : ℝ) ^ d ≤ (n : ℝ) / z := by
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  have hhi : (n : ℝ) / z < (2 : ℝ) ^ (d + 1) := by
    have := (Nat.floor_lt (show 0 ≤ (n : ℝ) / z by positivity)).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
    exact_mod_cast this
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  rw [le_div_iff₀ hz'] at hlo
  rw [div_lt_iff₀ hz', pow_succ] at hhi
  constructor <;> linarith

theorem log_scale (C : ℝ) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ logb 2 n ∧ C * logb 2 n ≤ n := by
  have h := (isLittleO_logb_id_atTop (b := 2)).bound (show 0 < C⁻¹ by positivity)
  apply tendsto_natCast_atTop_atTop.eventually
    (p := fun x : ℝ => 2 ≤ logb 2 x ∧ C * logb 2 x ≤ x)
  filter_upwards [h, (tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).eventually
    (eventually_ge_atTop 2), eventually_ge_atTop (0 : ℝ)] with x hx hl h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id_eq, abs_of_nonneg (by linarith : 0 ≤ logb 2 x),
    abs_of_nonneg h0, inv_mul_eq_div, le_div_iff₀ hc] at hx
  exact ⟨hl, by linarith⟩

theorem square_col_cost {n N m : ℕ} (hn : 1 ≤ (n : ℝ)) (hN : N ≤ n)
    (h : 3 * logb 2 n ≤ (m : ℝ)) :
    ((N : ℝ) ^ 2 + N) * (1 / 2 : ℝ) ^ m ≤ 2 / n := by
  have hn' : 0 < (n : ℝ) := by linarith
  have hh : (n : ℝ) ^ 3 ≤ (2 : ℝ) ^ m := by
    rw [← logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity),
      logb_pow, logb_pow, logb_self_eq_one (by norm_num)]
    norm_num; exact h
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hN
  rw [one_div, inv_pow, ← div_eq_mul_inv]
  apply le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hh)
  rw [div_le_div_iff₀ (by positivity) hn']
  have h1 : (N : ℝ) ^ 2 + N ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h1 hn'.le]

theorem square_cost {n d : ℕ} (hn : 1 ≤ (n : ℝ)) (hd : d ≤ n)
    (hx : 2 ≤ logb 2 n) (hl : 256 * logb 2 n ≤ n * (1 / 2 : ℝ) ^ d)
    (hu : n * (1 / 2 : ℝ) ^ d ≤ 512 * logb 2 n) :
    (2 / (n : ℝ) + (exp (log 2 * (128 * logb 2 n) - n * (1 / 2 : ℝ) ^ d / 2) +
      exp (n * (1 / 2 : ℝ) ^ d - log 2 * (1024 * logb 2 n))) +
      d * exp (-(n : ℝ) * (1 / 2) ^ d)) * (2 * n + 2) ≤ 20 := by
  have hn' : 0 < (n : ℝ) := by linarith
  have he : logb 2 n * log 2 = log n := div_mul_cancel₀ _ (by positivity)
  have hc : log n ≤ logb 2 n := by nlinarith [log_two_lt_d9]
  have h1 : exp (log 2 * (128 * logb 2 n) - n * (1 / 2 : ℝ) ^ d / 2) ≤ 1 / n := by
    rw [one_div (n : ℝ),← congrArg Inv.inv (exp_log hn'),← exp_neg, exp_le_exp]
    nlinarith [log_two_lt_d9]
  have h2 : exp (n * (1 / 2 : ℝ) ^ d - log 2 * (1024 * logb 2 n)) ≤ 1 / n := by
    rw [one_div (n : ℝ),← congrArg Inv.inv (exp_log hn'),← exp_neg, exp_le_exp]
    nlinarith [log_two_gt_d9]
  have h3 : exp (-(n : ℝ) * (1 / 2) ^ d) ≤ 1 / (n : ℝ) ^ 2 := by
    rw [one_div ((n : ℝ) ^ 2),← congrArg Inv.inv (exp_log (by positivity : 0 < (n : ℝ) ^ 2)),
      ← exp_neg, exp_le_exp, log_pow]
    norm_num; linarith
  have h4 : (d : ℝ) * exp (-(n : ℝ) * (1 / 2) ^ d) ≤ 1 / n := by
    refine le_trans (mul_le_mul (by exact_mod_cast hd : (d : ℝ) ≤ n) h3
      (by positivity) (by positivity)) ?_
    exact le_of_eq (by field_simp)
  have hh : 5 / (n : ℝ) * (2 * n + 2) ≤ 20 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn']; linarith
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hh
  rw [show (5 : ℝ) / n = 2 / n + (1 / n + 1 / n) + 1 / n by ring]
  exact add_le_add (add_le_add le_rfl (add_le_add h1 h2)) h4

theorem square_eventual : ∀ᶠ n : ℕ in atTop, Nonempty (SquareData n 20) := by
  filter_upwards [log_scale 256 (by norm_num)] with n h
  obtain ⟨hx, hn⟩ := h
  have hn' : 1 ≤ (n : ℝ) := by linarith
  obtain ⟨d, hd, hl, hu⟩ := choose_power n _ (by linarith) hn
  have hlog : (Nat.log 2 n : ℝ) ≤ logb 2 n := by simpa using natLog_le_logb n 2
  have hhalf : 2 * Nat.log 2 n ≤ n := by
    exact_mod_cast (show 2 * (Nat.log 2 n : ℝ) ≤ n by linarith)
  let N := n - d
  have hall : n = d + N := by unfold N; omega
  have hnn : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (show n ≤ 2 * N by omega)
  have hN : 0 < (N : ℝ) := by linarith
  have hlo : Nat.log 2 n ≤ N := by omega
  have hNn : N ≤ n := by omega
  have h1 : logb 2 N ≤ logb 2 n :=
    logb_le_logb_of_le (by norm_num) hN (by exact_mod_cast hNn)
  have h2 : logb 2 n ≤ 1 + logb 2 N := by
    have ht := logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < (n : ℝ)) hnn
    rwa [logb_mul (by norm_num) hN.ne', logb_self_eq_one (by norm_num)] at ht
  apply square_numerical hall hlo (128 * logb 2 n) (1024 * logb 2 n) (2 / n) 20 (by positivity)
  · intro m hm hm'
    exact ⟨by linarith, by linarith⟩
  · intro m hm
    exact square_col_cost hn' hNn (by linarith [hm.1])
  · exact square_cost hn' (by omega) hx hl (by linarith)

theorem mean_abs_dev_of_rect_step {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (h : RectStep c N) :
    ∃ C : ℝ, ∀ n : ℕ,
      (∑ A : Mat n n, |(T A : ℝ) - 2 * logStar n|) / 2 ^ (n * n) ≤ C := by
  obtain ⟨H, hH, hd⟩ := uniform_D hc h
  obtain ⟨K, hK⟩ := eventually_atTop.1 square_eventual
  refine ⟨max (2 * K + 2) (4 + H + 20), fun n => ?_⟩
  have hcard : (Fintype.card (Mat n n) : ℝ) = 2 ^ (n * n) := by simp [Mat, ← pow_mul]
  rw [← hcard]
  change avg (sqDev (n := n)) ≤ _
  by_cases hn : K ≤ n
  · obtain ⟨x⟩ := hK n hn
    exact (square_average x hH hd).trans (le_max_right _ _)
  · refine le_trans (avg_mono (sqDev_bound (n := n))) ?_
    rw [avg_const]
    apply le_trans _ (le_max_left _ _)
    gcongr; omega

end
end SortTime
