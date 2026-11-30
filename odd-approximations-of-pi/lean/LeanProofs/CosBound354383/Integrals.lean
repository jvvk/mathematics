import LeanProofs.CosBound354383.Defs

/-!
# MO 354383: integrals and finite trigonometric sums

* `integral_cos_sq_mul_cos`:
  `∫_{-π/2}^{π/2} cos² u cos(j u + α) du = -4 sin(jπ/2) cos α / (j(j²-4))` for real `j ∉ {0, ±2}`;
  with `sin_odd_mul_pi_div_two` this is the odd Fourier coefficient of `f`.
* `integral_f_mul_cos`: the same integral of `f = cos_+²` over a full period `[-π/2, 3π/2]`.
* `integral_abs_cos_period`: `∫_0^{2π} |cos(j θ + ψ)| dθ = 4` for every natural `j ≥ 1`.
* `norm_geom_mul_abs_sin`: `|∑_{k=1}^n e^{ijk}| · |sin(j/2)| = |sin(nj/2)|`.
* `sum_cos_four_pi`: `∑_{v<j} cos(a + 4πv/j) = 0` for `j ≥ 3`.
-/

open Real Finset intervalIntegral

namespace CosBound354383

noncomputable section

/-- `sin(jπ/2) = ±1` for odd `j`. -/
lemma sin_odd_mul_pi_div_two {j : ℕ} (hj : Odd j) : |sin (j * π / 2)| = 1 := by
  obtain ⟨m, rfl⟩ := hj
  have : ((2 * m + 1 : ℕ) : ℝ) * π / 2 = (m : ℝ) * π + π / 2 := by push_cast; ring
  rw [this, sin_add_pi_div_two, cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]

lemma sin_even_mul_pi_div_two (m : ℤ) : sin ((2 * m : ℤ) * π / 2) = 0 := by
  have : ((2 * m : ℤ) : ℝ) * π / 2 = (m : ℝ) * π := by push_cast; ring
  rw [this, sin_int_mul_pi]

/-- Antiderivative of `cos² u · cos(j u + α)`. -/
lemma integral_cos_sq_mul_cos (j α : ℝ) (h0 : j ≠ 0) (h2 : j - 2 ≠ 0) (h2' : j + 2 ≠ 0) :
    ∫ u in (-(π / 2))..(π / 2), cos u ^ 2 * cos (j * u + α) =
      -4 * sin (j * π / 2) * cos α / (j * (j ^ 2 - 4)) := by
  set F : ℝ → ℝ := fun u => sin (j * u + α) / (2 * j) + sin ((j + 2) * u + α) / (4 * (j + 2)) +
    sin ((j - 2) * u + α) / (4 * (j - 2)) with hF
  have hderiv : ∀ u ∈ Set.uIcc (-(π / 2)) (π / 2),
      HasDerivAt F (cos u ^ 2 * cos (j * u + α)) u := by
    intro u _
    have d1 := (((hasDerivAt_id u).const_mul j).add_const α).sin.div_const (2 * j)
    have d2 := (((hasDerivAt_id u).const_mul (j + 2)).add_const α).sin.div_const (4 * (j + 2))
    have d3 := (((hasDerivAt_id u).const_mul (j - 2)).add_const α).sin.div_const (4 * (j - 2))
    convert (d1.add d2).add d3 using 1
    · funext x; simp [hF]
    simp only [id]
    have e1 : cos ((j + 2) * u + α) =
        cos (j * u + α) * cos (2 * u) - sin (j * u + α) * sin (2 * u) := by
      rw [← cos_add]; ring_nf
    have e2 : cos ((j - 2) * u + α) =
        cos (j * u + α) * cos (2 * u) + sin (j * u + α) * sin (2 * u) := by
      rw [← cos_sub]; ring_nf
    rw [e1, e2, cos_two_mul]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u => cos u ^ 2 * cos (j * u + α)).intervalIntegrable _ _)]
  have s1 : sin ((j + 2) * (π / 2) + α) = -sin (j * (π / 2) + α) := by
    rw [show (j + 2) * (π / 2) + α = j * (π / 2) + α + π by ring, sin_add_pi]
  have s2 : sin ((j + 2) * -(π / 2) + α) = -sin (j * -(π / 2) + α) := by
    rw [show (j + 2) * -(π / 2) + α = j * -(π / 2) + α - π by ring, sin_sub_pi]
  have s3 : sin ((j - 2) * (π / 2) + α) = -sin (j * (π / 2) + α) := by
    rw [show (j - 2) * (π / 2) + α = j * (π / 2) + α - π by ring, sin_sub_pi]
  have s4 : sin ((j - 2) * -(π / 2) + α) = -sin (j * -(π / 2) + α) := by
    rw [show (j - 2) * -(π / 2) + α = j * -(π / 2) + α + π by ring, sin_add_pi]
  have s5 : sin (j * (π / 2) + α) - sin (j * -(π / 2) + α) = 2 * sin (j * π / 2) * cos α := by
    rw [show j * -(π / 2) + α = -(j * (π / 2)) + α by ring, sin_add, sin_add, sin_neg, cos_neg,
      show j * (π / 2) = j * π / 2 by ring]
    ring
  simp only [hF]
  rw [s1, s2, s3, s4]
  have : ∀ a b c d e : ℝ, a / (2 * j) + -b / (4 * (j + 2)) + -b / (4 * (j - 2)) -
      (c / (2 * j) + -d / (4 * (j + 2)) + -d / (4 * (j - 2))) =
      (a - c) / (2 * j) - (b - d) / (4 * (j + 2)) - (b - d) / (4 * (j - 2)) + 0 * e := by
    intros; ring
  rw [show sin (j * (π / 2) + α) / (2 * j) + -sin (j * (π / 2) + α) / (4 * (j + 2)) +
      -sin (j * (π / 2) + α) / (4 * (j - 2)) -
      (sin (j * -(π / 2) + α) / (2 * j) + -sin (j * -(π / 2) + α) / (4 * (j + 2)) +
        -sin (j * -(π / 2) + α) / (4 * (j - 2))) =
      (sin (j * (π / 2) + α) - sin (j * -(π / 2) + α)) *
        (1 / (2 * j) - 1 / (4 * (j + 2)) - 1 / (4 * (j - 2))) by ring, s5]
  have h3 : j ^ 2 - 4 ≠ 0 := by
    rw [show j ^ 2 - 4 = (j - 2) * (j + 2) by ring]; exact mul_ne_zero h2 h2'
  field_simp
  ring

/-- `f = cos_+²` vanishes on `[π/2, 3π/2]` and equals `cos²` on `[-π/2, π/2]`, so its integral
against a continuous `g` over the period `[-π/2, 3π/2]` is that of `cos² · g` over `[-π/2, π/2]`. -/
lemma integral_f_mul_period (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ u in (-(π / 2))..(-(π / 2) + 2 * π), f u * g u =
      ∫ u in (-(π / 2))..(π / 2), cos u ^ 2 * g u := by
  have hc : Continuous fun u => f u * g u := continuous_f.mul hg
  rw [← integral_add_adjacent_intervals (b := π / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (-(π / 2))..(π / 2), f u * g u =
      ∫ u in (-(π / 2))..(π / 2), cos u ^ 2 * g u := by
    refine integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hu
    rw [f_eq_cos_sq_of_cos_nonneg (cos_nonneg_of_mem_Icc hu)]
  have h2 : ∫ u in (π / 2)..(-(π / 2) + 2 * π), f u * g u = 0 := by
    rw [← integral_zero (a := π / 2) (b := -(π / 2) + 2 * π)]
    refine integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hu
    rw [f_eq_zero_of_cos_nonpos (cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2])),
      zero_mul]
  rw [h1, h2, add_zero]

/-- The odd Fourier integral of `f` against `cos(j u + α)` over a full period. -/
lemma integral_f_mul_cos (j : ℝ) (α : ℝ) (h0 : j ≠ 0) (h2 : j - 2 ≠ 0) (h2' : j + 2 ≠ 0) :
    ∫ u in (-(π / 2))..(-(π / 2) + 2 * π), f u * cos (j * u + α) =
      -4 * sin (j * π / 2) * cos α / (j * (j ^ 2 - 4)) := by
  rw [integral_f_mul_period _ (by fun_prop), integral_cos_sq_mul_cos j α h0 h2 h2']

/-- `∫_0^{2π} cos(j θ + ψ) dθ = 0` for natural `j ≥ 1`. -/
lemma integral_cos_mul_add (j : ℕ) (hj : 1 ≤ j) (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), cos (j * θ + ψ) = 0 := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  rw [integral_comp_mul_add (f := cos) hj0, integral_cos, mul_zero, zero_add,
    show (j : ℝ) * (2 * π) + ψ = ψ + j * (2 * π) by ring, sin_add_nat_mul_two_pi, sub_self,
    smul_zero]

lemma integral_abs_cos_base : ∫ u in (-(π / 2))..(-(π / 2) + 2 * π), |cos u| = 4 := by
  have hc : Continuous fun u => |cos u| := by fun_prop
  rw [← integral_add_adjacent_intervals (b := π / 2) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ u in (-(π / 2))..(π / 2), |cos u| = ∫ u in (-(π / 2))..(π / 2), cos u := by
    refine integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hu
    exact abs_of_nonneg (cos_nonneg_of_mem_Icc hu)
  have h2 : ∫ u in (π / 2)..(-(π / 2) + 2 * π), |cos u| =
      ∫ u in (π / 2)..(-(π / 2) + 2 * π), -cos u := by
    refine integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hu
    exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hu.1 (by linarith [hu.2]))
  rw [h1, h2, integral_neg, integral_cos, integral_cos,
    show -(π / 2) + 2 * π = π / 2 + π by ring, sin_add_pi, sin_neg, sin_pi_div_two]
  ring

/-- `∫_0^{2π} |cos(j θ + ψ)| dθ = 4` for natural `j ≥ 1`. -/
lemma integral_abs_cos_period (j : ℕ) (hj : 1 ≤ j) (ψ : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), |cos (j * θ + ψ)| = 4 := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hper : Function.Periodic (fun u => |cos u|) (2 * π) := fun u => by simp [cos_add_two_pi]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => |cos u|) MeasureTheory.volume a b :=
    fun a b => (by fun_prop : Continuous fun u => |cos u|).intervalIntegrable a b
  rw [integral_comp_mul_add (f := fun u => |cos u|) hj0, mul_zero, zero_add,
    show (j : ℝ) * (2 * π) + ψ = ψ + (j : ℤ) • (2 * π) by push_cast [zsmul_eq_mul]; ring,
    hper.intervalIntegral_add_zsmul_eq (j : ℤ) ψ hint, hper.intervalIntegral_add_eq ψ (-(π / 2)),
    integral_abs_cos_base]
  simp only [zsmul_eq_mul, Int.cast_natCast, smul_eq_mul]
  field_simp

/-- `(∑_{k=1}^n w^k)(w - 1) = w^{n+1} - w`. -/
lemma geom_Icc_mul (w : ℂ) (n : ℕ) :
    (∑ k ∈ Icc 1 n, w ^ k) * (w - 1) = w ^ (n + 1) - w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), add_mul, ih]; ring

/-- `|∑_{k=1}^n e^{ijk}| · |sin(j/2)| = |sin(nj/2)|` (no condition on `sin(j/2)`). -/
lemma norm_geom_mul_abs_sin (n : ℕ) (j : ℝ) :
    ‖∑ k ∈ Icc 1 n, Complex.exp ((j * k : ℝ) * Complex.I)‖ * |sin (j / 2)| =
      |sin (n * j / 2)| := by
  set w := Complex.exp (j * Complex.I)
  have hw : ∀ k : ℕ, Complex.exp ((j * k : ℝ) * Complex.I) = w ^ k := fun k => by
    rw [← Complex.exp_nat_mul]; push_cast; ring_nf
  simp_rw [hw]
  have h1 : ‖w - 1‖ = 2 * |sin (j / 2)| := by
    rw [show w = Complex.exp (Complex.I * j) by rw [mul_comm],
      Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two]
  have h2 : ‖w ^ n - 1‖ = 2 * |sin (n * j / 2)| := by
    rw [← Complex.exp_nat_mul, show (n : ℂ) * (j * Complex.I) = Complex.I * ((n * j : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_two]
  have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I j
  have key := congrArg norm (geom_Icc_mul w n)
  rw [norm_mul, show w ^ (n + 1) - w = w * (w ^ n - 1) by ring, norm_mul, hwn, one_mul, h1,
    h2] at key
  linarith

/-- `∑_{v<j} cos(a + 4πv/j) = 0` for `j ≥ 3`. -/
lemma sum_cos_four_pi (j : ℕ) (hj : 3 ≤ j) (a : ℝ) :
    ∑ v ∈ range j, cos (a + 4 * π * v / j) = 0 := by
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  set ζ := Complex.exp ((4 * π / j : ℝ) * Complex.I)
  have hterm : ∀ v : ℕ, cos (a + 4 * π * v / j) =
      (Complex.exp (a * Complex.I) * ζ ^ v).re := fun v => by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add,
      show (a : ℂ) * Complex.I + v * ((4 * π / j : ℝ) * Complex.I) =
        ((a + 4 * π * v / j : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← mul_sum]
  have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
  have hζj : ζ ^ j = 1 := by
    rw [← Complex.exp_nat_mul, show (j : ℂ) * ((4 * π / j : ℝ) * Complex.I) =
      (2 : ℤ) * (2 * π * Complex.I) by push_cast; field_simp; ring]
    exact Complex.exp_int_mul_two_pi_mul_I 2
  have hζ1 : ζ ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
    have := congrArg Complex.im hm
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, Complex.mul_im, Complex.div_natCast_re, Complex.mul_re,
      Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.I_im, mul_one, Complex.div_natCast_im, zero_mul, add_zero, zero_div, Complex.I_re,
      Complex.intCast_re, Complex.intCast_im, sub_self] at this
    have h2 : (2 : ℝ) = m * j := by
      field_simp at this; nlinarith [pi_pos]
    have h2' : (2 : ℤ) = m * j := by exact_mod_cast h2
    rcases le_or_gt m 0 with hm0 | hm0
    · nlinarith
    · nlinarith
  rw [geom_sum_eq hζ1, hζj, sub_self, zero_div, mul_zero, Complex.zero_re]

end

end CosBound354383
