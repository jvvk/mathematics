import LeanProofs.DeletionCover
import LeanProofs.DeletionRate.Upper

/-!
# The exact rate of binary subsequence covers (MO 142857)

`H n b` (from `DeletionCover`) is the least number of words of length `n - b` such that every binary word of
length `n` contains one of them as a subsequence. For `m ≤ n` and every `r ∈ [0, 1]`,

* `H_lower` (in `DeletionRate/Lower.lean`): `(1 + r) ^ m (1 - r) ^ (n - m) ≤ H n (n - m)`;
* `Rate.H_upper` (in `DeletionRate/Upper.lean`): if `1 ≤ m` and `M` bounds `(1 + r) ^ m (1 - r) ^ (n - m)` on
  `[0, 1]`, then `H n (n - m) ≤ 8 m n ^ 2 (n + 1) M + 1`.

With `n = 3k`, `m = 2k` and `max_{[0,1]} (1 + r) ^ 2 (1 - r) = 32/27` (at `r = 1/3`) this gives

* `H3_lower`, `H3_upper`: `(32/27) ^ k ≤ H (3k) k ≤ 144 k ^ 3 (3k + 1) (32/27) ^ k + 1`;
* `lim_eq`: the Fekete limit of `log H (3k) k / k` from `DeletionCover` is `log (32/27)`;
* `alpha_eq`: `exp (lim / 3) = 2 ^ (5/3) / 3`;
* `rate_root`: `H (3k) k ^ (1 / (3k)) → 2 ^ (5/3) / 3`.

## Route

The lower bound is a weighted count (`cnt_mul_le`) and a union bound. The upper bound follows Section 3 of
the paper: backward paths of reset configurations under a product measure
(`DeletionRate/Chain.lean`), a splice and the intermediate value theorem giving `r` with `G(r) ≥ 1/(8n²)`
(`exists_good_r`), the passage from configurations to words through cylinders (`DeletionRate/Words.lean`,
`Gv_le`), one measure `mu` on words for all inputs (`sum_mu`, `mu_ge`), and random selection (`H_upper`).

## Deviations from the paper's statements

* `H_lower` needs only `m ≤ n` (the paper assumes `1 ≤ m`); the statement is otherwise as specified.
* `H3_lower` and `H3_upper` hold for every `k`, including `k = 0`.
* The configuration space is `Fin (n + 1) → Bool` (resets at `j < n`, terminal bit at `n`) and inputs are
  `ℕ → Bool` read on `[0, n)`; `H_upper` itself is stated for `H` exactly as in `DeletionCover`.
-/

namespace DeletionCover

open Finset Filter Topology

theorem cubic_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (1 + r) ^ 2 * (1 - r) ≤ 32 / 27 := by
  nlinarith [mul_nonneg (sq_nonneg (r - 1 / 3)) (by linarith : (0 : ℝ) ≤ r + 5 / 3)]

theorem H3_lower (k : ℕ) : (32 / 27 : ℝ) ^ k ≤ H (3 * k) k := by
  have h := H_lower (n := 3 * k) (m := 2 * k) (by omega) (r := 1 / 3) (by norm_num) (by norm_num)
  rw [show 3 * k - 2 * k = k by omega] at h
  calc (32 / 27 : ℝ) ^ k = (1 + 1 / 3) ^ (2 * k) * (1 - 1 / 3) ^ k := by
        rw [pow_mul, ← mul_pow]; norm_num
    _ ≤ _ := h

theorem H3_upper (k : ℕ) : (H (3 * k) k : ℝ) ≤ 144 * k ^ 3 * (3 * k + 1) * (32 / 27) ^ k + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 := H_le (covers_words 0 0) (fun y hy => mem_words.mp hy)
    have h2 := sum_words_one 0
    simp only [sum_const, nsmul_eq_mul, mul_one, pow_zero] at h2
    have h3 : ((H 0 0 : ℕ) : ℝ) ≤ ((words 0).card : ℝ) := by exact_mod_cast h1
    simp only [mul_zero, Nat.cast_zero, zero_pow (by norm_num : 3 ≠ 0), zero_mul, pow_zero, zero_add]
    linarith
  · have hM : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1 + r) ^ (2 * k) * (1 - r) ^ (3 * k - 2 * k) ≤ (32 / 27) ^ k := by
      intro r hr0 hr1
      rw [show 3 * k - 2 * k = k by omega, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) (cubic_le hr0 hr1) k
    have h := Rate.H_upper (n := 3 * k) (m := 2 * k) (by omega) (by omega) hM
    rw [show 3 * k - 2 * k = k by omega] at h
    push_cast at h
    calc (H (3 * k) k : ℝ) ≤ 8 * (2 * k) * (3 * k) ^ 2 * (3 * k + 1) * (32 / 27) ^ k + 1 := h
      _ = _ := by ring

/-- `log H (3k) k / k → log (32/27)`. -/
theorem rate_tendsto :
    Tendsto (fun k : ℕ => Real.log (H (3 * k) k) / k) atTop (𝓝 (Real.log (32 / 27))) := by
  have hlow : ∀ᶠ k : ℕ in atTop, Real.log (32 / 27) ≤ Real.log (H (3 * k) k) / k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hk', mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) (H3_lower k)
  have hup : ∀ᶠ k : ℕ in atTop, Real.log (H (3 * k) k) / k ≤
      Real.log (32 / 27) + (Real.log 1152 / k + 4 * (Real.log k / k)) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hk0 : (0 : ℝ) < k := by linarith
    have hq : (1 : ℝ) ≤ (32 / 27) ^ k := one_le_pow₀ (by norm_num)
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk'
    have hk34 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk' (by norm_num)
    have h4q : 1 ≤ (k : ℝ) ^ 4 * (32 / 27) ^ k := one_le_mul_of_one_le_of_one_le hk4 hq
    have h3q : (k : ℝ) ^ 3 * (32 / 27) ^ k ≤ (k : ℝ) ^ 4 * (32 / 27) ^ k :=
      mul_le_mul_of_nonneg_right hk34 (by positivity)
    have hb : (H (3 * k) k : ℝ) ≤ 1152 * k ^ 4 * (32 / 27) ^ k := by
      have := H3_upper k
      nlinarith
    have hHpos : (0 : ℝ) < H (3 * k) k := by exact_mod_cast H_pos _ _
    have hlog : Real.log (1152 * (k : ℝ) ^ 4 * (32 / 27) ^ k) =
        Real.log 1152 + 4 * Real.log k + k * Real.log (32 / 27) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [div_le_iff₀ hk0]
    calc Real.log (H (3 * k) k) ≤ Real.log (1152 * k ^ 4 * (32 / 27) ^ k) := Real.log_le_log hHpos hb
      _ = _ := by rw [hlog]; field_simp; ring
  have h1 : Tendsto (fun k : ℕ => Real.log 1152 / (k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun k : ℕ => Real.log k / (k : ℝ)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa [Function.comp_def] using this
  have hlim := (h1.add (h2.const_mul 4)).const_add (Real.log (32 / 27))
  simp only [mul_zero, add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup

/-- The Fekete limit of `DeletionCover` is `log (32/27)`. -/
theorem lim_eq : subadditive_log.lim = Real.log (32 / 27) :=
  tendsto_nhds_unique rate_exists rate_tendsto

/-- The growth rate per input bit: `α = exp (lim / 3) = 2 ^ (5/3) / 3`. -/
theorem alpha_eq : Real.exp (subadditive_log.lim / 3) = 2 ^ ((5 : ℝ) / 3) / 3 := by
  rw [lim_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h32 : Real.log (32 / 27) = 5 * Real.log 2 - 3 * Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num,
      show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h : (5 * Real.log 2 - 3 * Real.log 3) / 3 = Real.log 2 * (5 / 3) - Real.log 3 := by ring
  rw [h32, h, Real.exp_sub, Real.exp_log (by norm_num)]

/-- `H (3k) k ^ (1 / (3k)) → 2 ^ (5/3) / 3`. -/
theorem rate_root :
    Tendsto (fun k : ℕ => (H (3 * k) k : ℝ) ^ ((1 : ℝ) / (3 * k))) atTop (𝓝 (2 ^ ((5 : ℝ) / 3) / 3)) := by
  rw [← alpha_eq]
  have h := ((Real.continuous_exp.comp (continuous_id.div_const 3)).tendsto _).comp rate_exists
  refine h.congr (fun k => ?_)
  simp only [Function.comp_def, id]
  rw [Real.rpow_def_of_pos (by exact_mod_cast H_pos _ _)]
  congr 1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have : (0 : ℝ) < k := by exact_mod_cast hk
    field_simp

end DeletionCover
