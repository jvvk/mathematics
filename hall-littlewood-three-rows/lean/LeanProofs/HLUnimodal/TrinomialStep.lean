import Mathlib

/-!
Lemma 7.4, the algebraic step of the ratio induction.

For `A_r = [t^r] (1 + t + γ t^2)^m` the ratio `x = A_r / A_{r-1}` satisfies the recurrence
`(r+1) x y = (m-r) x + γ (2m-r+1)` with `y = A_{r+1}/A_r`. Write
`Q_r(x) = (r+1) x^2 - (m-r) x - γ (2m-r+1)`. The induction keeps `Q_r(x_r) ≥ 0` (log-concavity at
`r`) and `Q_{r-1}(x_r) ≤ 0`. This file proves that both are passed on from `r` to `r+1` for `1 ≤ r ≤
m-1` and `2γ ≤ m+1`.
-/

namespace HLUnimodal

/-- The upper bracket passes on: `Q_r(y) ≤ 0`, written for `N = (r+1) x y`. Uses only `Q_r(x) ≥ 0`.
-/
theorem step_upper (m r γ x : ℝ) (hr : r + 1 ≤ 2 * m) (hγ : 0 < γ) (hx : 0 < x)
    (hlo : (m - r) * x + γ * (2 * m - r + 1) ≤ (r + 1) * x ^ 2) :
    let N := (m - r) * x + γ * (2 * m - r + 1)
    (r + 1) * N ^ 2 ≤ (m - r) * N * ((r + 1) * x) + γ * (2 * m - r + 1) * ((r + 1) * x) ^ 2 := by
  intro N
  have hN : N = (m - r) * x + γ * (2 * m - r + 1) := rfl
  have hc : 0 ≤ γ * (2 * m - r + 1) := by nlinarith
  -- (r+1) N^2 - (m-r) N (r+1) x - c (r+1)^2 x^2 = (r+1) [N (N - (m-r) x) - c (r+1) x^2] = (r+1) c
  -- [N - (r+1) x^2]
  have key : (m - r) * N * ((r + 1) * x) + γ * (2 * m - r + 1) * ((r + 1) * x) ^ 2 - (r + 1) * N ^ 2
      = (r + 1) * (γ * (2 * m - r + 1)) * ((r + 1) * x ^ 2 - N) := by rw [hN]; ring
  have hr0 : 0 ≤ r + 1 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hr0 hc) (sub_nonneg.2 hlo)]

/-- In the hard case `4γ > 2m - r + 2` the lower bracket forces `x ≥ 1`. -/
theorem one_le_of_lower (m r γ x : ℝ) (hrm : r + 1 ≤ m) (hx : 0 < x)
    (h4 : 2 * m - r + 2 < 4 * γ)
    (hlo : (m - r) * x + γ * (2 * m - r + 1) ≤ (r + 1) * x ^ 2) (hr : 1 ≤ r) : 1 ≤ x := by
  by_contra hc
  push Not at hc
  have hs : 0 < 2 * m - r + 1 := by linarith
  have hxx : (r + 1) * x ^ 2 ≤ (r + 1) * x :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hc, hx]) (by linarith)
  have e1 : γ * (2 * m - r + 1) ≤ (2 * r + 1 - m) * x := by linarith
  have e2 : (2 * r + 1 - m) * x ≤ m - 1 := by
    rcases le_or_gt 0 (2 * r + 1 - m) with h | h
    · nlinarith only [mul_le_mul_of_nonneg_left hc.le h, hrm]
    · nlinarith only [mul_neg_of_neg_of_pos h hx, hrm, hr]
  have e3 : (2 * m - r + 2) * (2 * m - r + 1) < 4 * γ * (2 * m - r + 1) :=
    mul_lt_mul_of_pos_right h4 hs
  have e4 : 4 * (m - 1) ≤ (2 * m - r + 2) * (2 * m - r + 1) := by
    nlinarith only [hrm, hr]
  linarith

/-- The two top terms of the hard case: `0 ≤ (2γ(r-1) + m - r + 1) + γ (2m - r + 2 - 4γ)`. -/
theorem top_terms_nonneg (m r γ : ℝ) (hr : 1 ≤ r) (hrm : r + 1 ≤ m) (hγ : 0 < γ)
    (hγm : 2 * γ ≤ m + 1) :
    0 ≤ (2 * γ * (r - 1) + m - r + 1) + γ * (2 * m - r + 2 - 4 * γ) := by
  have e1 : -(γ * r) ≤ γ * (2 * m - r + 2 - 4 * γ) := by
    have : -r ≤ 2 * m - r + 2 - 4 * γ := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left this hγ.le]
  rcases le_or_gt 2 r with h2 | h2
  · nlinarith only [mul_le_mul_of_nonneg_left (by linarith : (0:ℝ) ≤ r - 2) hγ.le, e1, hrm]
  · have : γ * (2 - r) ≤ (m + 1) / 2 * (2 - r) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith only [this, e1, hr, hrm]

/-- The lower bracket passes on: `Q_{r+1}(y) ≥ 0`, written for `N = (r+1) x y`. -/
theorem step_lower (m r γ x : ℝ) (hr : 1 ≤ r) (hrm : r + 1 ≤ m) (hγ : 0 < γ) (hγm : 2 * γ ≤ m + 1)
    (hx : 0 < x)
    (hlo : (m - r) * x + γ * (2 * m - r + 1) ≤ (r + 1) * x ^ 2)
    (hup : r * x ^ 2 ≤ (m - r + 1) * x + γ * (2 * m - r + 2)) :
    let N := (m - r) * x + γ * (2 * m - r + 1)
    (m - r - 1) * N * ((r + 1) * x) + γ * (2 * m - r) * ((r + 1) * x) ^ 2 ≤ (r + 2) * N ^ 2 := by
  intro N
  have hN : N = (m - r) * x + γ * (2 * m - r + 1) := rfl
  set lead := (m + 1) * (m - r) - γ * (r + 1) ^ 2 * (2 * m - r) with hlead
  set lin := γ * (2 * m - r + 1) * (r * (m - r) + 3 * m - 2 * r + 1) with hlin
  set cst := γ ^ 2 * (r + 2) * (2 * m - r + 1) ^ 2 with hcst
  have hP : (r + 2) * N ^ 2 -
      ((m - r - 1) * N * ((r + 1) * x) + γ * (2 * m - r) * ((r + 1) * x) ^ 2)
      = lead * x ^ 2 + lin * x + cst := by rw [hN, hlead, hlin, hcst]; ring
  have hlin0 : 0 ≤ lin := by
    have : 0 ≤ r * (m - r) + 3 * m - 2 * r + 1 := by nlinarith
    have : 0 ≤ γ * (2 * m - r + 1) := by nlinarith
    positivity
  have hcst0 : 0 ≤ cst := by positivity
  rcases le_or_gt 0 lead with hL | hL
  · nlinarith [mul_nonneg hL (sq_nonneg x), mul_nonneg hlin0 hx.le]
  · -- r P = lead Q_{r-1}(x) + a x + b
    set a := (m - r) * (m + 1) * (2 * γ * (r - 1) + m - r + 1) with ha
    set b := γ * (m - r) * (m + 1) * (2 * m - r + 2 - 4 * γ) with hb
    have hrP : r * (lead * x ^ 2 + lin * x + cst)
        = lead * (r * x ^ 2 - (m - r + 1) * x - γ * (2 * m - r + 2)) + a * x + b := by
      rw [hlead, hlin, hcst, ha, hb]; ring
    have hQ : 0 ≤ lead * (r * x ^ 2 - (m - r + 1) * x - γ * (2 * m - r + 2)) :=
      mul_nonneg_of_nonpos_of_nonpos hL.le (by linarith)
    have hmr : 0 < (m - r) * (m + 1) := by nlinarith
    have ha0 : 0 < a := by
      have : 0 < 2 * γ * (r - 1) + m - r + 1 := by nlinarith
      positivity
    have hab : 0 ≤ a * x + b := by
      rcases le_or_gt (4 * γ) (2 * m - r + 2) with h4 | h4
      · have : 0 ≤ b := by
          have : 0 ≤ 2 * m - r + 2 - 4 * γ := by linarith
          have : 0 ≤ γ * (m - r) * (m + 1) :=
            mul_nonneg (mul_nonneg hγ.le (by linarith)) (by linarith)
          rw [hb]; exact mul_nonneg this (by linarith)
        exact add_nonneg (mul_pos ha0 hx).le this
      · -- here x ≥ 1, from the lower bracket
        have hx1 := one_le_of_lower m r γ x hrm hx h4 hlo hr
        have hab1 : 0 ≤ a + b := by
          have : a + b = (m - r) * (m + 1) * ((2 * γ * (r - 1) + m - r + 1)
              + γ * (2 * m - r + 2 - 4 * γ)) := by rw [ha, hb]; ring
          rw [this]; exact mul_nonneg hmr.le (top_terms_nonneg m r γ hr hrm hγ hγm)
        have e : a * x + b = a * (x - 1) + (a + b) := by ring
        rw [e]; exact add_nonneg (mul_nonneg ha0.le (sub_nonneg.2 hx1)) hab1
    have hr0 : 0 < r := by linarith
    have : 0 ≤ r * (lead * x ^ 2 + lin * x + cst) := by rw [hrP]; linarith
    have : 0 ≤ lead * x ^ 2 + lin * x + cst := (mul_nonneg_iff_of_pos_left hr0).1 this
    linarith

end HLUnimodal
