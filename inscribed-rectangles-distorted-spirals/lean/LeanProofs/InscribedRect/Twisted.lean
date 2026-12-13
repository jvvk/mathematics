import Mathlib

/-!
# Scale arithmetic for the twisted-disc curve (Section 5)

With `R_m = m⁻²` and `N_m = m³`:
* `NR_sq`: `N_m R_m² = 1/m`, so `∑ N_m R_m²` diverges (`not_summable_NR_sq`): infinite `2`-variation and
  infinite hull area;
* `NR_lin`: `(2 N_m - 1) R_m = 2m - m⁻²`, unbounded: the inner-distance lower bound;
* `subarc_bound`: with `N = R^(-3/2)`, `min (2R) ((1 + 4πN) d) ≤ (3 + 4π) d^(2/5)` for every `d > 0`;
* `range_bound`: `R/Λ - Λ R/(2N) ≥ R/(2Λ)` once `N ≥ Λ²`.
-/

namespace InscribedRect

theorem NR_sq (m : ℕ) (hm : 1 ≤ m) : (m : ℝ) ^ 3 * (((m : ℝ) ^ 2)⁻¹) ^ 2 = 1 / m := by
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem not_summable_NR_sq : ¬ Summable (fun m : ℕ => (m : ℝ) ^ 3 * (((m : ℝ) ^ 2)⁻¹) ^ 2) := by
  have e : (fun m : ℕ => (m : ℝ) ^ 3 * (((m : ℝ) ^ 2)⁻¹) ^ 2) = fun m : ℕ => 1 / (m : ℝ) := by
    funext m
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp
    · exact NR_sq m h
  rw [e]
  exact Real.not_summable_one_div_natCast

theorem NR_lin (m : ℕ) (hm : 1 ≤ m) : (2 * (m : ℝ) ^ 3 - 1) * ((m : ℝ) ^ 2)⁻¹ = 2 * m - ((m : ℝ) ^ 2)⁻¹ := by
  have : (m : ℝ) ≠ 0 := by positivity
  field_simp

theorem subarc_bound (R N d : ℝ) (hR : 0 < R) (hN : N = R ^ (-(3 : ℝ) / 2)) (hN1 : 1 ≤ N) (hd : 0 < d) :
    min (2 * R) ((1 + 4 * Real.pi * N) * d) ≤ (3 + 4 * Real.pi) * d ^ ((2 : ℝ) / 5) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd25 : 0 < d ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hd _
  have hsplit : d = d ^ ((3 : ℝ) / 5) * d ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_add hd]; norm_num
  by_cases hcase : R ^ ((5 : ℝ) / 2) ≤ d
  · -- large d: use 2R
    have hRd : R ≤ d ^ ((2 : ℝ) / 5) := by
      have h1 : (R ^ ((5 : ℝ) / 2)) ^ ((2 : ℝ) / 5) ≤ d ^ ((2 : ℝ) / 5) :=
        Real.rpow_le_rpow (by positivity) hcase (by norm_num)
      rwa [← Real.rpow_mul hR.le, show (5 : ℝ) / 2 * (2 / 5) = 1 by norm_num, Real.rpow_one] at h1
    calc min (2 * R) ((1 + 4 * Real.pi * N) * d) ≤ 2 * R := min_le_left _ _
      _ ≤ 2 * d ^ ((2 : ℝ) / 5) := by linarith
      _ ≤ (3 + 4 * Real.pi) * d ^ ((2 : ℝ) / 5) := by nlinarith
  · -- small d: use (1 + 4πN) d ≤ (1 + 4π) N d^(3/5) d^(2/5) and N d^(3/5) ≤ N R^(3/2) = 1
    push Not at hcase
    have h35 : d ^ ((3 : ℝ) / 5) ≤ R ^ ((3 : ℝ) / 2) := by
      have h1 : d ^ ((3 : ℝ) / 5) ≤ (R ^ ((5 : ℝ) / 2)) ^ ((3 : ℝ) / 5) :=
        Real.rpow_le_rpow hd.le hcase.le (by norm_num)
      rwa [← Real.rpow_mul hR.le, show (5 : ℝ) / 2 * (3 / 5) = 3 / 2 by norm_num] at h1
    have hNR : N * R ^ ((3 : ℝ) / 2) = 1 := by
      rw [hN, ← Real.rpow_add hR]; norm_num
    have hd35 : 0 ≤ d ^ ((3 : ℝ) / 5) := (Real.rpow_pos_of_pos hd _).le
    have hNd : N * d ^ ((3 : ℝ) / 5) ≤ 1 := by
      calc N * d ^ ((3 : ℝ) / 5) ≤ N * R ^ ((3 : ℝ) / 2) := by gcongr
        _ = 1 := hNR
    calc min (2 * R) ((1 + 4 * Real.pi * N) * d) ≤ (1 + 4 * Real.pi * N) * d := min_le_right _ _
      _ ≤ (1 + 4 * Real.pi) * N * d := by nlinarith
      _ = (1 + 4 * Real.pi) * (N * d ^ ((3 : ℝ) / 5)) * d ^ ((2 : ℝ) / 5) := by
          rw [hsplit]; ring_nf; rw [← hsplit]
      _ ≤ (1 + 4 * Real.pi) * 1 * d ^ ((2 : ℝ) / 5) := by gcongr
      _ ≤ (3 + 4 * Real.pi) * d ^ ((2 : ℝ) / 5) := by nlinarith

theorem range_bound (R N Λ : ℝ) (hR : 0 < R) (hΛ : 1 ≤ Λ) (hN : Λ ^ 2 ≤ N) :
    R / (2 * Λ) ≤ R / Λ - Λ * R / (2 * N) := by
  have hΛ0 : 0 < Λ := by linarith
  have hN0 : 0 < N := by nlinarith
  have key : Λ * R / (2 * N) ≤ R / (2 * Λ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hN (by positivity : (0 : ℝ) ≤ 2 * R)]
  have e : R / Λ - R / (2 * Λ) = R / (2 * Λ) := by field_simp; ring
  linarith

end InscribedRect
