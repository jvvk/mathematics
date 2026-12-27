import LeanProofs.Saari.FourPoints
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# One negative and three positive solutions: the argument of the paper

`four_bounds` proves the bound `ρ < 2 / 3` by a polynomial inequality. This file proves the same
bound, and the inequalities on the way to it, by the argument printed in the paper.
-/

open Set

namespace Saari

/-- The slope of `y ^ 4 - y ^ 5` between two points is at most `27 / 125`. -/
lemma slope_le {p q : ℝ} (hpq : p < q) :
    (q ^ 4 - q ^ 5) - (p ^ 4 - p ^ 5) ≤ 27 / 125 * (q - p) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 4 - y ^ 5) (4 * x ^ 3 - 5 * x ^ 4) x := fun x ↦ by
    have h := (hasDerivAt_pow 4 x).sub (hasDerivAt_pow 5 x)
    norm_num at h; exact h
  obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ 4 - y ^ 5) _ hpq
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt) (fun x _ ↦ hd x)
  have h1 : 4 * c ^ 3 - 5 * c ^ 4 ≤ 27 / 125 := by
    nlinarith [mul_nonneg (sq_nonneg (5 * c - 3)) (sq_nonneg (5 * c + 1)),
      sq_nonneg (5 * c - 3), mul_nonneg (sq_nonneg (5 * c - 3)) (sq_nonneg c)]
  have h2 : 0 < q - p := sub_pos.2 hpq
  rw [eq_div_iff h2.ne'] at hc
  nlinarith

/-- The steps of the printed proof, in their order. -/
theorem one_negative_bounds {A B p q r ρ : ℝ} (hp : 0 < p) (hpq : p < q) (hqr : q < r) (hρ : 0 < ρ)
    (h1 : Rel 1 A B p) (h2 : Rel 1 A B q) (h3 : Rel 1 A B r) (h4 : Rel 1 A B (-ρ)) :
    r < 1 ∧ p ≤ 2 / 3 ∧ -A ≤ 27 / 125 ∧ 0 < B ∧ B < -A * p ∧ -(2 / 3) * A + B < 36 / 125 ∧
      ρ < 2 / 3 := by
  have hq := hp.trans hpq
  have hr := hq.trans hqr
  have e1 := h1.of_pos hp
  have e2 := h2.of_pos hq
  have e3 := h3.of_pos hr
  have e4 := h4.of_neg (neg_neg_of_pos hρ)
  rw [neg_neg] at e4
  -- three points on a line: `h₃ = h₂`, and the intercept is positive
  obtain ⟨line, B1⟩ := positive_three hp hq hr hpq.ne (hpq.trans hqr).ne hqr.ne e1 e2 e3
  rw [one_mul] at line
  have hh : 0 < p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r := by positivity
  have r1 : r < 1 := by
    have : 0 < p ^ 3 + p ^ 2 * q + p * q ^ 2 + q ^ 3 := by positivity
    by_contra h; push Not at h
    nlinarith [mul_le_mul_of_nonneg_right h hh.le]
  have p1 : p ≤ 2 / 3 := by
    have a1 : p * (q ^ 2 + q * r + r ^ 2) ≤ q ^ 3 + q ^ 2 * r + q * r ^ 2 + r ^ 3 := by
      nlinarith [mul_nonneg (sub_pos.2 hpq).le (by positivity : 0 ≤ q ^ 2 + q * r + r ^ 2),
        pow_pos hr 3]
    have a2 : p ^ 2 + q ^ 2 + r ^ 2 + p * q + p * r + q * r ≤ 2 * (q ^ 2 + q * r + r ^ 2) := by
      nlinarith [mul_pos hp hq, mul_pos hp hr, mul_pos hq hr, mul_lt_mul_of_pos_left hpq hp,
        mul_lt_mul_of_pos_right hpq hq, mul_lt_mul_of_pos_right hpq hr,
        mul_lt_mul_of_pos_right hqr hr, mul_lt_mul_of_pos_left hqr hq]
    by_contra h; push Not at h
    have a3 := mul_le_mul_of_nonneg_left a2 hp.le
    have a4 := mul_lt_mul_of_pos_right h hh
    nlinarith
  have A1 : -A ≤ 27 / 125 := by
    have := slope_le hpq
    have h5 : 0 < q - p := sub_pos.2 hpq
    refine le_of_mul_le_mul_right ?_ h5
    linarith
  have B2 : B < -A * p := by
    have : 0 < p ^ 4 * (1 - p) := mul_pos (by positivity) (by linarith)
    nlinarith
  have s1 : -(2 / 3) * A + B < 36 / 125 := by
    have hA : 0 < -A := by
      by_contra h; push Not at h; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left p1 hA.le]
  refine ⟨r1, p1, A1, B1, B2, s1, ?_⟩
  by_contra h; push Not at h
  have h5 : (2 / 3 : ℝ) ^ 3 ≤ ρ ^ 3 := by gcongr
  have h6 : (2 / 3 : ℝ) ^ 4 ≤ ρ ^ 4 := by gcongr
  have h7 : ρ * (ρ ^ 4 + ρ ^ 3) = -A * ρ + B := by linarith
  have h8 : ρ * (80 / 243) * (2 / 3) ≤ (-A * ρ + B) * (2 / 3) := by
    rw [← h7]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h B1.le]

end Saari
