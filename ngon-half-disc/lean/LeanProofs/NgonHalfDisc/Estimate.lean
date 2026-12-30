import LeanProofs.NgonHalfDisc.Identity
/-! Deterministic bounds (1) of section 3. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k} {r : ℝ}

private theorem chord {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 3 * π / 5) :
    x / 2 ≤ sin x ∧ (0 < x → x / 2 < sin x) := by
  let a := 3 * π / 5
  have ha : 0 < a := by unfold a; positivity
  have hl : a / 2 < sin a := by
    rw [show sin a = cos (π / 10) by
      rw [show a = π / 2 + π / 10 by unfold a; ring,sin_add,sin_pi_div_two,cos_pi_div_two]; ring]
    unfold a
    nlinarith [one_sub_sq_div_two_le_cos (x := π / 10), pi_lt_d4, pi_pos]
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 π from ⟨le_rfl,pi_pos.le⟩)
    (show a ∈ Icc 0 π from ⟨ha.le,by unfold a; linarith [pi_pos]⟩)
    (sub_nonneg.mpr ((div_le_one ha).mpr hu)) (div_nonneg hx ha.le) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,sin_zero,div_mul_cancel₀ _ ha.ne'] at h
  have e : x / 2 = x / a * (a / 2) := by field_simp
  rw [e]
  exact ⟨(mul_le_mul_of_nonneg_left hl.le (div_nonneg hx ha.le)).trans h,
    fun hp => (mul_lt_mul_of_pos_left hl (div_pos hp ha)).trans_le h⟩

theorem radial_bound (hy : y ∈ simplex k) (hr : 1 ≤ r) (hr' : r ≤ R y) :
    r < 7 / 5 := by
  have h0 := zero_le_one.trans hr
  obtain ⟨hcap,hfail⟩ := (R_iff hy h0).mp hr'
  have hmax := (largest_iff hy h0).mpr hcap
  have hT := sub_pos.mpr (hcap.trans_lt (cap_range hy).2)
  by_contra! h
  have hp := pi_pos
  have hT' : π * (2 - r) ≤ 3 * π / 5 := by nlinarith
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    (chord (mul_nonneg (mul_nonneg hp.le h0) (X_nonneg hy i)) ((hmax i).trans hT')).1
  rw [← Finset.sum_div,← Finset.mul_sum,X_sum,mul_one] at hs
  have hl := (chord (mul_pos hp hT).le hT').2 (mul_pos hp hT)
  rw [show π * (2 - r) = 2 * π - π * r by ring, sin_two_pi_sub] at hl
  unfold radial at hfail; linarith

theorem radial_cube_strict (hy : y ∈ simplex k) (hr : 1 < r) (hr' : r ≤ R y) :
    r - 1 < r ^ 3 * Z y ^ 2 := by
  have hstrict := hr
  replace hr := hr.le
  have hp := pi_pos
  have h0 := zero_le_one.trans hr
  have hfail := ((R_iff hy h0).mp hr').2
  have hs := radial_bound hy hr hr'
  have low (i : Fin (k + 1)) : π * r * X y i -
      ((π * r)^3 * Z y ^ 2 / 6) * X y i ≤ sin (π * r * X y i) := by
    have hi := X_nonneg hy i
    apply le_trans _ (sin_ge_sub_cube (mul_nonneg (mul_nonneg hp.le h0) hi))
    rw [mul_pow]
    have he : X y i ^ 3 ≤ Z y ^ 2 * X y i := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi (X_le y i) 2) hi
    linarith [mul_le_mul_of_nonneg_left he (pow_nonneg (mul_nonneg hp.le h0) 3)]
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => low i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,X_sum,mul_one,mul_one] at sum
  have hsin := sin_ge_sub_cube (mul_nonneg hp.le (sub_nonneg.mpr hr))
  rw [show π * (r - 1) = π * r - π by ring, sin_sub_pi] at hsin
  unfold radial at hfail
  have hp2 : π^2 < 10 := by nlinarith [pi_lt_d4]
  have hsq : (r - 1)^2 ≤ 4 / 25 := by nlinarith
  have hcoef : π^2 * (1 + (r - 1)^2) < 12 := by
    nlinarith [mul_le_mul_of_nonneg_right hp2.le (sq_nonneg (r - 1))]
  have hb := mul_lt_mul_of_pos_right hcoef (mul_pos hp (sub_pos.mpr hstrict))
  apply lt_of_mul_lt_mul_left _ (pow_pos hp 3).le
  linarith

theorem radial_cube (hy : y ∈ simplex k) (hr : 1 ≤ r) (hr' : r ≤ R y) :
    r - 1 ≤ r ^ 3 * Z y ^ 2 := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp [sq_nonneg]
  · exact (radial_cube_strict hy h hr').le

theorem radial_pair (hy : y ∈ simplex k) (hr : 1 ≤ r) (hr' : r ≤ R y) :
    r * (1 - Z y) ≤ 1 - Z y / 4 := by
  have h := radial_cube hy hr hr'
  have hu := radial_bound hy hr hr'
  have hz := (Z_range hy).1
  have hp : 0 ≤ r * Z y := by positivity
  have hsq : (r - 1)^2 ≤ (3 / 4 * (r * Z y))^2 := by
    have h₁ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)
    have h₂ : (r - 1) * r ≤ (3 / 4 : ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (r * Z y))]
  have he : r - 1 ≤ 3 / 4 * (r * Z y) := le_of_sq_le_sq hsq (by positivity)
  nlinarith

theorem key_estimate (hy : y ∈ simplex k) (hr : 1 ≤ r) (hr' : r ≤ R y) :
    (0 ≤ r - 1 ∧ r - 1 < 2 / 5) ∧ r - 1 ≤ r ^ 3 * Z y ^ 2 ∧
      r * (1 - Z y) ≤ 1 - Z y / 4 :=
  ⟨⟨sub_nonneg.mpr hr, by linarith [radial_bound hy hr hr']⟩,
    radial_cube hy hr hr',radial_pair hy hr hr'⟩

end Ngon
