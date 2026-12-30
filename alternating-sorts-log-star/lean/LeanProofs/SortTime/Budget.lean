import LeanProofs.SortTime.RectEvents

/-! Sufficiency of the two rectangular tail bounds. -/
namespace SortTime
noncomputable section
open Real Filter

theorem logb_small : ∀ᶠ m : ℕ in atTop, logb 2 m ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := by
  apply tendsto_natCast_atTop_atTop.eventually
    (p := fun x : ℝ => logb 2 x ≤ x ^ ((1 : ℝ) / 8))
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).bound
    (by positivity : 0 < log 2)
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with x hx h
  simp only [Real.norm_eq_abs, abs_of_nonneg (log_nonneg h),
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) ((1 : ℝ) / 8))] at hx
  unfold logb
  rw [div_le_iff₀ (by positivity), mul_comm]; exact hx

theorem star_cost {n m : ℕ} (hm : 2 ≤ m) (ha : Admissible m n) :
    (logStar (n ^ 8) : ℝ) ≤ 2 + logb 2 m := by
  have h : Nat.log 2 (n ^ 8) ≤ m := by
    have hh := natLog_le_logb (n ^ 8) 2
    push_cast at hh
    rw [logb_pow] at hh
    norm_num at hh
    exact_mod_cast (by linarith [ha.1] : (Nat.log 2 (n ^ 8) : ℝ) ≤ m)
  have h1 : logStar (n ^ 8) ≤ 1 + logStar m := by
    conv_lhs => rw [logStar]
    split
    · omega
    · exact Nat.add_le_add_left (logStar_mono h) _
  have h2 : logStar m ≤ 1 + Nat.log 2 m := by
    rw [logStar, dite_eq_right (by omega)]
    exact Nat.add_le_add_left (logStar_le _) _
  have hh : (logStar (n ^ 8) : ℝ) ≤ 2 + Nat.log 2 m :=
    by exact_mod_cast (show logStar (n ^ 8) ≤ 2 + Nat.log 2 m by omega)
  exact hh.trans (by simpa using add_le_add_right (natLog_le_logb m 2) (2 : ℝ))

theorem sum_errors {m n h z : ℕ} {P Q c : ℝ} (hc : 0 ≤ c)
    (hm : 2 ≤ m) (ha : Admissible m n)
    (hs : logb 2 m ≤ (m : ℝ) ^ ((1 : ℝ) / 8)) (hz : (h : ℝ) + z ≤ 600 * logb 2 m)
    (hP : P ≤ c * (m : ℝ) ^ (-(5 : ℝ))) (hQ : Q ≤ c * (m : ℝ) ^ (-(1 : ℝ) / 4)) :
    P * (2 * m + 2 + 2 * (logStar (n ^ 8) : ℝ)) +
      Q * (rectCost h z + 2 * (logStar (n ^ 8) : ℝ)) ≤ penalty (1230 * c) m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : 0 < (m : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 8) := one_le_rpow hm1 (by norm_num)
  have h2 : (m : ℝ) ^ ((1 : ℝ) / 8) ≤ m :=
    by simpa using rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 : ℝ) / 8 ≤ 1)
  have hl := star_cost hm ha
  have hb : 2 * m + 2 + 2 * (logStar (n ^ 8) : ℝ) ≤ 10 * (m : ℝ) := by linarith
  have hg : rectCost h z + 2 * (logStar (n ^ 8) : ℝ) ≤ 1220 * (m : ℝ) ^ ((1 : ℝ) / 8) := by
    unfold rectCost; linarith
  have hb' := mul_le_mul hP hb (by positivity) (by positivity)
  have hg' := mul_le_mul hQ hg (by unfold rectCost; positivity) (by positivity)
  refine le_trans (add_le_add hb' hg') ?_
  have hp : (m : ℝ) ^ (-(5 : ℝ)) * m ≤ (m : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [← Real.rpow_add_one hm0.ne']
    exact rpow_le_rpow_of_exponent_le hm1 (by norm_num)
  have hq : (m : ℝ) ^ (-(1 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 8) = (m : ℝ) ^ (-(1 : ℝ) / 8) := by
    rw [← Real.rpow_add hm0]; norm_num
  unfold penalty
  linarith [mul_le_mul_of_nonneg_left hp hc, congrArg (fun x : ℝ => c * x) hq]

def RectEstimates (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ m, Admissible m n →
    ∃ h r q p z : ℕ, ∃ hh : h ≤ n, ∃ a : Mat m h → ℕ,
      q ≤ r ∧ r ≤ m ∧ (h : ℝ) + z ≤ 600 * logb 2 m ∧
      prob (fun M : Mat m n => ¬ Basic hh r z M) ≤ c * (m : ℝ) ^ (-(5 : ℝ)) ∧
      prob (fun M : Mat m n => Basic hh r z M ∧ ¬ Extra hh a r q p M) ≤ c * (m : ℝ) ^ (-(1 : ℝ) / 4)

theorem step_of_estimates {c : ℝ} (hc : 0 ≤ c) (hest : RectEstimates c) :
    ∃ N, RectStep (1230 * c) N := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 logb_small
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hest.and ((log_scale (256 * 4096) (by norm_num)).and
    (eventually_ge_atTop (2 ^ (65536 + K) : ℕ))))
  refine ⟨N, rect_step_of_data ?_⟩
  intro m n hn ha
  obtain ⟨hE, ⟨hx, hscale⟩, hbig⟩ := hN n hn.le
  have hlarge : 65536 + K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hbig
  have hlog : (Nat.log 2 n : ℝ) ≤ logb 2 n := by simpa using natLog_le_logb n 2
  have hlog' : logb 2 n < Nat.log 2 n + (1 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (logb (2 : ℕ) (n : ℝ))
    rw [natFloor_logb_natCast] at hlt
    push_cast at hlt; exact hlt
  have hm : Nat.log 2 n ≤ m := by
    exact_mod_cast (by linarith [ha.1] : (Nat.log 2 n : ℝ) ≤ m)
  have hm' : m ≤ 4096 * (Nat.log 2 n + 1) := by
    exact_mod_cast (by linarith [ha.2] : (m : ℝ) ≤ 4096 * (Nat.log 2 n + (1 : ℝ)))
  have hmn : 256 * m ≤ n := by exact_mod_cast (by linarith [ha.2] : 256 * (m : ℝ) ≤ n)
  obtain ⟨h, r, q, p, z, hh, a, hq, hr, hz, hP, hQ⟩ := hE m ha
  exact ⟨by omega, hmn, rect_data hh a (by omega) hm hm' hq hr
    (sum_errors hc (by omega) ha (hK _ (by omega)) hz hP hQ)⟩

theorem mean_abs_dev_of_estimates {c : ℝ} (hc : 0 ≤ c) (hest : RectEstimates c) :
    ∃ C : ℝ, ∀ n : ℕ,
      (∑ A : Mat n n, |(T A : ℝ) - 2 * logStar n|) / 2 ^ (n * n) ≤ C := by
  obtain ⟨N, h⟩ := step_of_estimates hc hest
  exact mean_abs_dev_of_rect_step (by positivity) h

end
end SortTime
