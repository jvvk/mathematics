/-
Staircase unimodality, step (4.1): Fourier inversion for a finitely supported sequence and the
adjacent-difference bound.
For D : ℤ → ℂ supported in a finite set S, put Ψ(θ) = Σ_{j ∈ S} D_j e^{ijθ}. We prove
 (a) (1/(2π)) ∫_{-π}^{π} Ψ(θ) e^{-ijθ} dθ = D_j for every integer j;
 (b) ‖D_{j+1} - D_j‖ ≤ (1/(2π)) ∫_{-π}^{π} |θ| ‖Ψ(θ)‖ dθ,
the latter from D_{j+1} - D_j = (1/(2π)) ∫ Ψ(θ) e^{-ijθ} (e^{-iθ} - 1) dθ and ‖e^{-iθ} - 1‖ ≤ |θ|.
-/
import Mathlib

open Complex MeasureTheory intervalIntegral
open Real (pi)

namespace Staircase.Fourier

/-- The trigonometric polynomial `Ψ(θ) = Σ_{j ∈ S} D_j e^{ijθ}`. -/
noncomputable def Ψ (S : Finset ℤ) (D : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ j ∈ S, D j * Complex.exp (I * ((j : ℂ) * (θ : ℂ)))

lemma continuous_Ψ (S : Finset ℤ) (D : ℤ → ℂ) : Continuous (Ψ S D) := by
  unfold Ψ
  fun_prop

/-- Orthogonality: `∫_{-π}^{π} e^{ikθ} dθ = 2π` if `k = 0` and `0` otherwise. -/
lemma integral_exp_int (k : ℤ) :
    ∫ θ in (-pi)..pi, Complex.exp (I * ((k : ℂ) * (θ : ℂ))) =
      if k = 0 then 2 * (pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
    ring
  · have hc : I * (k : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hk)
    have h1 : (fun θ : ℝ => Complex.exp (I * ((k : ℂ) * (θ : ℂ)))) =
        fun θ : ℝ => Complex.exp ((I * (k : ℂ)) * (θ : ℂ)) := by
      funext θ; ring_nf
    rw [h1, integral_exp_mul_complex hc]
    have h2 : Complex.exp (I * (k : ℂ) * ((pi : ℝ) : ℂ)) =
        Complex.exp (I * (k : ℂ) * ((-pi : ℝ) : ℂ)) := by
      have : I * (k : ℂ) * ((pi : ℝ) : ℂ) =
          I * (k : ℂ) * ((-pi : ℝ) : ℂ) + (k : ℂ) * (2 * (pi : ℂ) * I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]

/-- The integrand of the inversion formula, expanded as a finite sum of characters. -/
lemma Ψ_mul_exp (S : Finset ℤ) (D : ℤ → ℂ) (j : ℤ) (θ : ℝ) :
    Ψ S D θ * Complex.exp (-(I * ((j : ℂ) * (θ : ℂ)))) =
      ∑ m ∈ S, D m * Complex.exp (I * (((m - j : ℤ) : ℂ) * (θ : ℂ))) := by
  unfold Ψ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **Fourier inversion (step (4.1)(a)).** For `D` supported in the finite set `S`,
`(1/(2π)) ∫_{-π}^{π} Ψ(θ) e^{-ijθ} dθ = D_j` for every integer `j`. -/
theorem fourier_inversion (S : Finset ℤ) (D : ℤ → ℂ) (hD : ∀ j ∉ S, D j = 0) (j : ℤ) :
    (1 / (2 * (pi : ℂ))) * ∫ θ in (-pi)..pi, Ψ S D θ * Complex.exp (-(I * ((j : ℂ) * (θ : ℂ)))) =
      D j := by
  simp_rw [Ψ_mul_exp]
  rw [integral_finsetSum (fun m _ => (by fun_prop : Continuous fun θ : ℝ =>
    D m * Complex.exp (I * (((m - j : ℤ) : ℂ) * (θ : ℂ)))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int, sub_eq_zero]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
  have hpi : (2 * (pi : ℂ)) ≠ 0 := by
    have : (pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact mul_ne_zero two_ne_zero this
  split_ifs with hj
  · field_simp
  · rw [hD j hj]

/-- `‖e^{-iθ} - 1‖ ≤ |θ|`. -/
lemma norm_exp_neg_sub_one_le (θ : ℝ) : ‖Complex.exp (-(I * (θ : ℂ))) - 1‖ ≤ |θ| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)
  rw [Real.norm_eq_abs, abs_neg] at h
  simpa [Complex.ofReal_neg, mul_neg] using h

/-- **Adjacent-difference bound (step (4.1)(b)).** For `D` supported in the finite set `S`,
`‖D_{j+1} - D_j‖ ≤ (1/(2π)) ∫_{-π}^{π} |θ| ‖Ψ(θ)‖ dθ`. -/
theorem adjacent_diff_le (S : Finset ℤ) (D : ℤ → ℂ) (hD : ∀ j ∉ S, D j = 0) (j : ℤ) :
    ‖D (j + 1) - D j‖ ≤ (1 / (2 * pi)) * ∫ θ in (-pi)..pi, |θ| * ‖Ψ S D θ‖ := by
  have hΨ := continuous_Ψ S D
  set g : ℝ → ℂ := fun θ =>
    Ψ S D θ * (Complex.exp (-(I * (((j + 1 : ℤ) : ℂ) * (θ : ℂ)))) -
      Complex.exp (-(I * ((j : ℂ) * (θ : ℂ))))) with hg
  have hrep : D (j + 1) - D j = (1 / (2 * (pi : ℂ))) * ∫ θ in (-pi)..pi, g θ := by
    rw [← fourier_inversion S D hD (j + 1), ← fourier_inversion S D hD j, ← mul_sub,
      ← intervalIntegral.integral_sub]
    · congr 1
      refine intervalIntegral.integral_congr fun θ _ => ?_
      simp only [hg]
      ring
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        Ψ S D θ * Complex.exp (-(I * (((j + 1 : ℤ) : ℂ) * (θ : ℂ))))).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        Ψ S D θ * Complex.exp (-(I * ((j : ℂ) * (θ : ℂ))))).intervalIntegrable _ _
  have hpt : ∀ θ : ℝ, ‖g θ‖ ≤ |θ| * ‖Ψ S D θ‖ := by
    intro θ
    have hfac : Complex.exp (-(I * (((j + 1 : ℤ) : ℂ) * (θ : ℂ)))) -
        Complex.exp (-(I * ((j : ℂ) * (θ : ℂ)))) =
        Complex.exp (-(I * ((j : ℂ) * (θ : ℂ)))) * (Complex.exp (-(I * (θ : ℂ))) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hunit : ‖Complex.exp (-(I * ((j : ℂ) * (θ : ℂ))))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    simp only [hg]
    rw [hfac, norm_mul, norm_mul, hunit, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_exp_neg_sub_one_le θ) (norm_nonneg _)
  have hgc : Continuous g := by
    simp only [hg]
    fun_prop
  have hle : (-pi) ≤ pi := by linarith [Real.pi_pos]
  rw [hrep, norm_mul]
  have hc : ‖(1 / (2 * (pi : ℂ)))‖ = 1 / (2 * pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  rw [hc]
  gcongr
  calc ‖∫ θ in (-pi)..pi, g θ‖ ≤ ∫ θ in (-pi)..pi, ‖g θ‖ :=
        intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ θ in (-pi)..pi, |θ| * ‖Ψ S D θ‖ :=
        intervalIntegral.integral_mono hle (hgc.norm.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun θ : ℝ => |θ| * ‖Ψ S D θ‖).intervalIntegrable _ _) hpt

end Staircase.Fourier
