import LeanProofs.CosBound354383.Integrals

/-!
# MO 354383, Section 2: the Fourier expansion of `f = cos_+²`

`f(x) = 1/4 + (1/4) cos 2x + ∑_{j odd} c_j cos jx` with `c_j = -4 sin(jπ/2) / (π j (j² - 4))`,
so `|c_j| = 4/(π j |j² - 4|)` (the draft's `β_j/2`, `|β_j| = 8/(π j |j² - 4|)`); every other even
coefficient vanishes. Proved from Mathlib's theorem that a continuous function on the circle with
summable Fourier coefficients is the pointwise sum of its Fourier series
(`has_pointwise_sum_fourier_series_of_summable`); the coefficients are computed by antiderivatives.
-/

open Real Finset intervalIntegral

namespace CosBound354383

noncomputable section

/-- `R m = ∫_{-π/2}^{π/2} cos² u cos(m u) du`, so that `f̂(m) = R m / (2π)`. -/
def R (m : ℝ) : ℝ := ∫ u in (-(π / 2))..(π / 2), cos u ^ 2 * cos (m * u)

/-- The cosine coefficients of `f - 1/4`, as the draft states them. -/
def coeff (m : ℕ) : ℝ :=
  if m = 2 then 1 / 4
  else if Odd m then -4 * sin (m * π / 2) / (π * m * ((m : ℝ) ^ 2 - 4)) else 0

lemma R_eq (m : ℝ) (h0 : m ≠ 0) (h2 : m - 2 ≠ 0) (h2' : m + 2 ≠ 0) :
    R m = -4 * sin (m * π / 2) / (m * (m ^ 2 - 4)) := by
  have := integral_cos_sq_mul_cos m 0 h0 h2 h2'
  simp only [add_zero, cos_zero, mul_one] at this
  exact this

lemma R_zero : R 0 = π / 2 := by
  simp only [R, zero_mul, cos_zero, mul_one]
  rw [integral_cos_sq]
  simp only [cos_pi_div_two, cos_neg, zero_mul, sub_zero]
  ring

lemma R_two : R 2 = π / 4 := by
  unfold R
  have hderiv : ∀ u ∈ Set.uIcc (-(π / 2)) (π / 2),
      HasDerivAt (fun u => sin (2 * u) / 4 + u / 4 + sin (4 * u) / 16)
        (cos u ^ 2 * cos (2 * u)) u := by
    intro u _
    have d1 := ((hasDerivAt_id u).const_mul 2).sin.div_const 4
    have d2 := (hasDerivAt_id u).div_const 4
    have d3 := ((hasDerivAt_id u).const_mul 4).sin.div_const 16
    convert (d1.add d2).add d3 using 1
    · funext y; simp
    simp only [id]
    rw [show (4 : ℝ) * u = 2 * (2 * u) by ring, cos_two_mul (2 * u), cos_two_mul u]
    ring
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun u => cos u ^ 2 * cos (2 * u)).intervalIntegrable _ _)]
  rw [show 2 * (π / 2) = π by ring, show 4 * (π / 2) = 2 * π by ring,
    show 2 * -(π / 2) = -π by ring, show 4 * -(π / 2) = -(2 * π) by ring,
    sin_neg, sin_neg, sin_pi, sin_two_pi]
  ring

lemma R_neg (m : ℝ) : R (-m) = R m := by
  simp only [R, neg_mul, cos_neg]

/-- `|R m| ≤ 8/|m|³` for every nonzero integer `m`. -/
lemma abs_R_le (m : ℤ) (hm : m ≠ 0) : |R m| ≤ 8 / |(m : ℝ)| ^ 3 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  have habs : 0 < |(m : ℝ)| := abs_pos.2 hm'
  rcases (show m = 2 ∨ m = -2 ∨ (m ≠ 2 ∧ m ≠ -2) by omega) with h | h | ⟨h2, h2'⟩
  · subst h; norm_num [R_two]; rw [abs_of_pos (by positivity)]; linarith [pi_lt_four]
  · subst h; push_cast; rw [R_neg, R_two, abs_neg]; norm_num
    rw [abs_of_pos (by positivity)]; linarith [pi_lt_four]
  · have e2 : (m : ℝ) - 2 ≠ 0 := fun h => h2 (by exact_mod_cast (sub_eq_zero.1 h))
    have e2' : (m : ℝ) + 2 ≠ 0 := fun h => h2' (by exact_mod_cast (eq_neg_of_add_eq_zero_left h))
    have hsq : (m : ℝ) ^ 2 / 2 ≤ |(m : ℝ) ^ 2 - 4| := by
      have : m * m = 1 ∨ 9 ≤ m * m := by
        rcases (show m ≤ -3 ∨ m = -1 ∨ m = 1 ∨ 3 ≤ m by omega) with h | h | h | h
        · right; nlinarith
        · left; subst h; norm_num
        · left; subst h; norm_num
        · right; nlinarith
      rcases this with h | h
      · have : (m : ℝ) ^ 2 = 1 := by rw [sq]; exact_mod_cast h
        rw [this]; norm_num
      · have : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by rw [sq]; exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [R_eq _ hm' e2 e2', abs_div, abs_mul, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hsin := abs_sin_le_one ((m : ℝ) * π / 2)
    have hden : 0 < |(m : ℝ)| * |(m : ℝ) ^ 2 - 4| := by
      have : (m : ℝ) ^ 2 - 4 ≠ 0 := by
        rw [show (m : ℝ) ^ 2 - 4 = (m - 2) * (m + 2) by ring]; exact mul_ne_zero e2 e2'
      positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    have h3 : |(m : ℝ)| ^ 3 = |(m : ℝ)| * (m : ℝ) ^ 2 := by rw [← sq_abs (m : ℝ)]; ring
    calc 4 * |sin ((m : ℝ) * π / 2)| * |(m : ℝ)| ^ 3 ≤ 4 * 1 * |(m : ℝ)| ^ 3 := by gcongr
      _ = 8 * (|(m : ℝ)| * ((m : ℝ) ^ 2 / 2)) := by rw [h3]; ring
      _ ≤ 8 * (|(m : ℝ)| * |(m : ℝ) ^ 2 - 4|) := by gcongr

/-- `R m / π` equals the stated coefficient for `m ≥ 1`. -/
lemma coeff_eq (m : ℕ) (hm : m ≠ 0) : coeff m = R m / π := by
  unfold coeff
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  split_ifs with h2 hodd
  · subst h2; push_cast; rw [R_two]; field_simp
  · have e2 : (m : ℝ) - 2 ≠ 0 := fun h => h2 (by exact_mod_cast (sub_eq_zero.1 h))
    have e2' : (m : ℝ) + 2 ≠ 0 := by positivity
    rw [R_eq _ hm' e2 e2']; field_simp
  · have e2 : (m : ℝ) - 2 ≠ 0 := fun h => h2 (by exact_mod_cast (sub_eq_zero.1 h))
    have e2' : (m : ℝ) + 2 ≠ 0 := by positivity
    obtain ⟨l, hl⟩ := Nat.not_odd_iff_even.1 hodd
    have : sin (m * π / 2) = 0 := by
      rw [show (m : ℝ) * π / 2 = (l : ℝ) * π by rw [hl]; push_cast; ring, sin_nat_mul_pi]
    rw [R_eq _ hm' e2 e2', this]; simp

instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- `f` as a continuous function on the circle `ℝ/2πℤ`. -/
def fC : C(AddCircle (2 * π), ℂ) :=
  ⟨AddCircle.liftIco (2 * π) 0 (fun x => (f x : ℂ)),
    AddCircle.liftIco_zero_continuous (by
      rw [show (2 * π) = 0 + 2 * π by ring, f_periodic])
      (Complex.continuous_ofReal.comp continuous_f).continuousOn⟩

lemma fC_coe (x : ℝ) : fC (x : AddCircle (2 * π)) = f x := by
  have h := toIcoMod_add_toIcoDiv_zsmul two_pi_pos 0 x
  set y := toIcoMod two_pi_pos 0 x
  have hy : y ∈ Set.Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hx : (x : AddCircle (2 * π)) = (y : AddCircle (2 * π)) := by
    rw [← h, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  change AddCircle.liftIco (2 * π) 0 (fun x => (f x : ℂ)) x = f x
  rw [hx, AddCircle.liftIco_coe_apply hy]
  congr 1
  conv_rhs => rw [← h]
  exact ((f_periodic.zsmul _) y).symm

/-- `∫_{-π/2}^{π/2} cos² u sin(m u) du = 0` (odd integrand). -/
lemma integral_cos_sq_mul_sin (m : ℝ) :
    ∫ u in (-(π / 2))..(π / 2), cos u ^ 2 * sin (m * u) = 0 := by
  have h := integral_comp_neg (a := -(π / 2)) (b := π / 2) (fun u => cos u ^ 2 * sin (m * u))
  simp only [cos_neg, mul_neg, sin_neg, neg_neg, integral_neg] at h
  linarith

/-- The Fourier coefficients: `f̂(m) = R m / (2π)`. -/
lemma fourierCoeff_fC (m : ℤ) : fourierCoeff fC m = ((R m / (2 * π) : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(π / 2))]
  have hint : ∀ x : ℝ, fourier (-m) (x : AddCircle (2 * π)) • fC x =
      ((f x * cos (m * x) : ℝ) : ℂ) - ((f x * sin (m * x) : ℝ) : ℂ) * Complex.I := by
    intro x
    rw [fourier_coe_apply, fC_coe, smul_eq_mul]
    have : 2 * (π : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * x / ((2 * π : ℝ) : ℂ) =
        ((-(m * x) : ℝ) : ℂ) * Complex.I := by
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
      push_cast; field_simp
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast; ring
  rw [integral_congr fun x _ => hint x]
  have hf := continuous_f
  have hc : Continuous fun x => ((f x * cos (m * x) : ℝ) : ℂ) := by fun_prop
  have hs : Continuous fun x => ((f x * sin (m * x) : ℝ) : ℂ) * Complex.I := by fun_prop
  rw [integral_sub (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    integral_mul_const, intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    integral_f_mul_period (fun x => cos (m * x)) (by fun_prop),
    integral_f_mul_period (fun x => sin (m * x)) (by fun_prop), integral_cos_sq_mul_sin]
  simp only [R, Complex.ofReal_zero, zero_mul, sub_zero, Complex.real_smul]
  push_cast
  ring

lemma summable_fourierCoeff_fC : Summable (fourierCoeff fC) := by
  rw [show fourierCoeff fC = fun m : ℤ => ((R m / (2 * π) : ℝ) : ℂ) from funext fourierCoeff_fC]
  refine Summable.of_norm_bounded (g := fun m : ℤ =>
    8 / (2 * π) * |1 / (m : ℝ) ^ 3| + (if m = 0 then 1 else 0)) ?_ fun m => ?_
  · exact ((Real.summable_one_div_int_pow.2 (by norm_num)).abs.mul_left _).add
      (hasSum_ite_eq 0 1).summable
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos two_pi_pos]
    by_cases hm : m = 0
    · subst hm
      rw [Int.cast_zero, R_zero, abs_of_pos (by positivity)]
      have : π / 2 / (2 * π) = 1 / 4 := by field_simp; ring
      rw [this]; norm_num
    · simp only [hm, ↓reduceIte, add_zero]
      rw [abs_div, abs_one, abs_pow, div_le_iff₀ two_pi_pos]
      calc |R m| ≤ 8 / |(m : ℝ)| ^ 3 := abs_R_le m hm
        _ = _ := by field_simp

/-- **Fourier expansion of `cos_+²`.** For every real `x`,
`f x - 1/4 = ∑_{m ≥ 1} coeff m · cos(m x)`, i.e.
`cos_+² x = 1/4 + (1/4) cos 2x + ∑_{j odd} (-4 sin(jπ/2) / (π j (j² - 4))) cos jx`. -/
theorem hasSum_f (x : ℝ) : HasSum (fun m : ℕ => coeff m * cos (m * x)) (f x - 1 / 4) := by
  have h := has_pointwise_sum_fourier_series_of_summable summable_fourierCoeff_fC
    (x : AddCircle (2 * π))
  rw [fC_coe] at h
  have h2 := h.nat_add_neg
  have hterm : ∀ m : ℤ, fourierCoeff fC m • fourier m (x : AddCircle (2 * π)) =
      ((R m / (2 * π) : ℝ) : ℂ) * Complex.exp (((m * x : ℝ) : ℂ) * Complex.I) := by
    intro m
    rw [fourierCoeff_fC, fourier_coe_apply, smul_eq_mul]
    congr 2
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    push_cast; field_simp
  simp_rw [hterm] at h2
  have h3 : HasSum (fun n : ℕ => ((R n / π * cos (n * x) : ℝ) : ℂ)) ((f x + 1 / 4 : ℝ) : ℂ) := by
    convert h2 using 1
    · funext n
      push_cast
      rw [R_neg, Complex.cos]
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
      field_simp
    · simp only [Int.cast_zero, R_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
      push_cast
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
      field_simp
      ring
  rw [Complex.hasSum_ofReal] at h3
  have h4 := h3.update 0 0
  convert h4 using 1
  · funext m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp [coeff]
    · rw [Function.update_of_ne hm.ne', coeff_eq m hm.ne']
  · simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one, R_zero]
    field_simp
    ring

end

end CosBound354383
