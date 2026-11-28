/-
Staircase unimodality, Lemma C: the one-step supermartingale bound.
For a step X ∈ {-1, +1} with P(X = 1) = p, E e^{-aX} = p e^{-a} + (1 - p) e^{a} = cosh a - (2p - 1) sinh a.
We prove: if 0 ≤ a ≤ 1 and tanh a ≤ 2p - 1, then p e^{-a} + (1 - p) e^{a} ≤ e^{-a²/3}.
Route: the left side is at most cosh a - tanh a · sinh a = 1 / cosh a, and
cosh a ≥ 1 + a²/2 ≥ 1 / (1 - a²/3) ≥ e^{a²/3} for a² ≤ 1.
Corollary (logit form): the same bound when p = 1 / (1 + e^{-ℓ}) with ℓ ≥ 2a.
-/
import Mathlib

open Real

namespace Staircase.StepIneq

/-- `cosh a ≥ 1 + a²/2`, from `cosh a = 1 + 2 sinh²(a/2)` and `|sinh x| ≥ |x|`. -/
lemma one_add_sq_half_le_cosh (a : ℝ) : 1 + a ^ 2 / 2 ≤ Real.cosh a := by
  have h2 : Real.cosh a = 1 + 2 * Real.sinh (a / 2) ^ 2 := by
    have := Real.cosh_two_mul (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    rw [this, Real.cosh_sq]; ring
  rw [h2]
  have key : (a / 2) ^ 2 ≤ Real.sinh (a / 2) ^ 2 := by
    rcases le_total 0 (a / 2) with h | h
    · have := Real.self_le_sinh_iff.mpr h
      nlinarith
    · have h' : 0 ≤ -(a / 2) := by linarith
      have := Real.self_le_sinh_iff.mpr h'
      rw [Real.sinh_neg] at this
      nlinarith
  nlinarith

/-- `e^u ≤ 1/(1-u)` for `0 ≤ u < 1`, from `e^{-u} ≥ 1 - u`. -/
lemma exp_le_inv_one_sub {u : ℝ} (hu : u < 1) : Real.exp u ≤ 1 / (1 - u) := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  rw [le_div_iff₀ hpos]
  have : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

/-- `1 / cosh a ≤ e^{-a²/3}` for `|a| ≤ 1`. -/
lemma inv_cosh_le {a : ℝ} (ha : a ^ 2 ≤ 1) : 1 / Real.cosh a ≤ Real.exp (-a ^ 2 / 3) := by
  have hc := one_add_sq_half_le_cosh a
  have hcpos := Real.cosh_pos a
  have hu : a ^ 2 / 3 < 1 := by linarith
  have he := exp_le_inv_one_sub hu
  have hpos : 0 < 1 - a ^ 2 / 3 := by linarith
  -- 1/(1 - a²/3) ≤ 1 + a²/2 ≤ cosh a
  have hq : 1 / (1 - a ^ 2 / 3) ≤ Real.cosh a := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg a]
  have hexp : Real.exp (a ^ 2 / 3) ≤ Real.cosh a := he.trans hq
  rw [show -a ^ 2 / 3 = -(a ^ 2 / 3) by ring, Real.exp_neg, div_le_iff₀ hcpos]
  rw [inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
  linarith

/-- **Lemma C (one-step bound).** If `0 ≤ a ≤ 1` and `tanh a ≤ 2p - 1`, then
`p e^{-a} + (1 - p) e^{a} ≤ e^{-a²/3}`. -/
theorem step_bound {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp : Real.tanh a ≤ 2 * p - 1) :
    p * Real.exp (-a) + (1 - p) * Real.exp a ≤ Real.exp (-a ^ 2 / 3) := by
  have hcpos := Real.cosh_pos a
  have hs : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha0
  have hE : Real.exp a = Real.cosh a + Real.sinh a := (Real.cosh_add_sinh a).symm
  have hE' : Real.exp (-a) = Real.cosh a - Real.sinh a := (Real.cosh_sub_sinh a).symm
  have hlhs : p * Real.exp (-a) + (1 - p) * Real.exp a =
      Real.cosh a - (2 * p - 1) * Real.sinh a := by rw [hE, hE']; ring
  rw [hlhs]
  have htanh : Real.tanh a = Real.sinh a / Real.cosh a := Real.tanh_eq_sinh_div_cosh a
  -- cosh a - (2p-1) sinh a ≤ cosh a - tanh a · sinh a = 1 / cosh a
  have h1 : Real.cosh a - (2 * p - 1) * Real.sinh a ≤ 1 / Real.cosh a := by
    have hm : Real.tanh a * Real.sinh a ≤ (2 * p - 1) * Real.sinh a :=
      mul_le_mul_of_nonneg_right hp hs
    have heq : Real.cosh a - Real.tanh a * Real.sinh a = 1 / Real.cosh a := by
      rw [htanh]
      field_simp
      have := Real.cosh_sq a
      nlinarith [this]
    linarith
  have ha2 : a ^ 2 ≤ 1 := by nlinarith
  exact h1.trans (inv_cosh_le ha2)

/-- `tanh a ≤ 2p - 1` when `p = 1/(1 + e^{-ℓ})` and `ℓ ≥ 2a`, i.e. `2p - 1 = tanh(ℓ/2) ≥ tanh a`. -/
lemma tanh_le_logit {a ℓ : ℝ} (hℓ : 2 * a ≤ ℓ) :
    Real.tanh a ≤ 2 * (1 / (1 + Real.exp (-ℓ))) - 1 := by
  set X := Real.exp a with hX
  set Y := Real.exp (-ℓ) with hY
  have hXpos : 0 < X := Real.exp_pos a
  have hYpos : 0 < Y := Real.exp_pos _
  have hXinv : Real.exp (-a) = X⁻¹ := Real.exp_neg a
  have hXY : X ^ 2 * Y ≤ 1 := by
    have : X ^ 2 * Y = Real.exp (2 * a - ℓ) := by
      rw [hX, hY, sq, ← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [this, Real.exp_le_one_iff]; linarith
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, hXinv]
  have h1 : 0 < X + X⁻¹ := by positivity
  rw [div_div_div_cancel_right₀ (two_ne_zero), div_le_iff₀ h1]
  have hX1 : X * X⁻¹ = 1 := mul_inv_cancel₀ hXpos.ne'
  have hYp : (0 : ℝ) < 1 + Y := by linarith
  field_simp
  rw [show Real.exp a = X from rfl]
  nlinarith [hXY, hYpos, hXpos]

/-- **Lemma C, logit form.** If `0 ≤ a ≤ 1` and `p = 1/(1 + e^{-ℓ})` with `ℓ ≥ 2a`, then
`p e^{-a} + (1 - p) e^{a} ≤ e^{-a²/3}`. -/
theorem step_bound_logit {a ℓ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hℓ : 2 * a ≤ ℓ) :
    (1 / (1 + Real.exp (-ℓ))) * Real.exp (-a) + (1 - 1 / (1 + Real.exp (-ℓ))) * Real.exp a ≤
      Real.exp (-a ^ 2 / 3) :=
  step_bound ha0 ha1 (tanh_le_logit hℓ)

end Staircase.StepIneq
