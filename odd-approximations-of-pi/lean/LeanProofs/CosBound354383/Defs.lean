import Mathlib

/-!
# MO 354383: definitions

`cos_+ = max(cos, 0)`, `f = cos_+²`, the Birkhoff sum `D n θ = ∑_{k=1}^n (f(k+θ) - 1/4)` of
`φ = f - 1/4` along the rotation by one radian, and the complex sum `Z n x = ∑_{k=1}^n x_k e^{ik}`
of the question.
-/

open Real Finset

namespace CosBound354383

noncomputable section

/-- `cos_+ x = max (cos x) 0`. -/
def cosPlus (x : ℝ) : ℝ := max (cos x) 0

/-- `f = cos_+²`. -/
def f (x : ℝ) : ℝ := cosPlus x ^ 2

/-- The Birkhoff sum `D_n(θ) = ∑_{k=1}^n (f(k+θ) - 1/4)`; `E_n = sup_θ D_n(θ)`. -/
def D (n : ℕ) (θ : ℝ) : ℝ := ∑ k ∈ Icc 1 n, (f (k + θ) - 1 / 4)

/-- The question's complex sum `∑_{k=1}^n x_k e^{ik}`; its squared modulus is the left side. -/
def Z (n : ℕ) (x : ℕ → ℝ) : ℂ := ∑ k ∈ Icc 1 n, (x k : ℂ) * Complex.exp (k * Complex.I)

lemma cosPlus_nonneg (x : ℝ) : 0 ≤ cosPlus x := le_max_right _ _

lemma cos_le_cosPlus (x : ℝ) : cos x ≤ cosPlus x := le_max_left _ _

lemma cosPlus_mul_cos (x : ℝ) : cosPlus x * cos x = f x := by
  unfold f cosPlus
  rcases le_total (cos x) 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_left h, sq]

lemma f_nonneg (x : ℝ) : 0 ≤ f x := sq_nonneg _

lemma continuous_cosPlus : Continuous cosPlus := continuous_cos.max continuous_const

lemma continuous_f : Continuous f := continuous_cosPlus.pow 2

lemma f_periodic : Function.Periodic f (2 * π) := by
  intro x; simp [f, cosPlus, cos_add_two_pi]

/-- `f x + f (x + π) = cos² x`. -/
lemma f_add_f_add_pi (x : ℝ) : f x + f (x + π) = cos x ^ 2 := by
  unfold f cosPlus
  rw [cos_add_pi]
  rcases le_total (cos x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma f_eq_cos_sq_of_cos_nonneg {x : ℝ} (h : 0 ≤ cos x) : f x = cos x ^ 2 := by
  simp [f, cosPlus, max_eq_left h]

lemma f_eq_zero_of_cos_nonpos {x : ℝ} (h : cos x ≤ 0) : f x = 0 := by
  simp [f, cosPlus, max_eq_right h]

lemma D_eq (n : ℕ) (θ : ℝ) : D n θ = (∑ k ∈ Icc 1 n, f (k + θ)) - n / 4 := by
  simp [D, sum_sub_distrib]; ring

/-- `Re (e^{-i arg z} z) = |z|`. -/
lemma re_exp_neg_arg_mul (z : ℂ) :
    (Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * z).re = ‖z‖ := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have e : Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
      Complex.exp (Complex.arg z * Complex.I) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  calc _ = (Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp (Complex.arg z * Complex.I))).re := by rw [h]
    _ = ((‖z‖ : ℂ) * (Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) *
          Complex.exp (Complex.arg z * Complex.I))).re := by ring_nf
    _ = ‖z‖ := by rw [e, mul_one, Complex.ofReal_re]

lemma continuous_D (n : ℕ) : Continuous (D n) := by
  exact continuous_finsetSum _ fun k _ =>
    (continuous_f.comp (continuous_const.add continuous_id)).sub continuous_const

end

end CosBound354383
