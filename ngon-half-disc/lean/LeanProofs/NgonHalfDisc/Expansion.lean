import LeanProofs.NgonHalfDisc.Moments

/-! Uniform first-order approximation, also covering capped rays. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k} {x : ℝ}

private lemma cos_upper (hx : 0 ≤ x) (hu : x ≤ 8) :
    cos x ≤ 1 - x^2 / 2 + x^3 := by
  let f := fun t : ℝ => 1 - t^2 / 2 + t^3 - cos t
  have h : MonotoneOn f (Icc 0 8) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -t+3*t^2+sin t)
      (convex_Icc _ _) (by unfold f; fun_prop) ?_ ?_
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      unfold f
      convert (((((hasDerivAt_pow 2 t).div_const 2).const_sub 1).add
        (hasDerivAt_pow 3 t)).sub (Real.hasDerivAt_cos t)) using 1
      norm_num
    · intro t ht
      rw [interior_Icc] at ht
      linarith [sin_ge_sub_cube ht.1.le,mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg t),
        sq_nonneg t]
  have := h (show 0 ∈ Icc (0:ℝ) 8 by norm_num) ⟨hx,hu⟩ hx
  norm_num [f] at this; linarith

lemma sin_upper (hx : 0 ≤ x) (hu : x ≤ 8) :
    sin x ≤ x - x^3 / 6 + x^4 := by
  let f := fun t : ℝ => t - t^3 / 6 + t^4 - sin t
  have h : MonotoneOn f (Icc 0 8) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => 1-t^2/2+4*t^3-cos t)
      (convex_Icc _ _) (by unfold f; fun_prop) ?_ ?_
    · intro t _
      apply HasDerivAt.hasDerivWithinAt
      unfold f
      convert ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        (hasDerivAt_pow 4 t)).sub (Real.hasDerivAt_sin t)) using 1
      norm_num; ring
    · intro t ht
      rw [interior_Icc] at ht
      linarith [cos_upper ht.1.le ht.2.le,pow_nonneg ht.1.le 3]
  have := h (show 0 ∈ Icc (0:ℝ) 8 by norm_num) ⟨hx,hu⟩ hx
  norm_num [f] at this; linarith

lemma S_nonneg (hy : y ∈ simplex k) (j : ℕ) : 0 ≤ S j y :=
  Finset.sum_nonneg fun i _ => pow_nonneg (X_nonneg hy i) j

lemma S3_le (hy : y ∈ simplex k) : S 3 y ≤ Z y ^ 2 := by
  calc
    _ ≤ ∑ i, Z y ^ 2 * X y i := by
      apply Finset.sum_le_sum; intro i _
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (X_nonneg hy i) (X_le y i) 2)
        (X_nonneg hy i)
    _ = _ := by rw [← Finset.mul_sum,X_sum,mul_one]

lemma Z4_le (y : Vec k) : Z y ^ 4 ≤ S 4 y := by
  obtain ⟨i,hi⟩ := Z_attained y
  rw [← hi]
  exact Finset.single_le_sum (f := fun j => X y j ^ 4) (fun j _ => by positivity)
    (Finset.mem_univ i)

lemma cubic_ineq (hy : y ∈ simplex k) :
    12 * (R y - 1) ≤ π^2 * ((R y - 1)^3 + R y ^ 3 * S 3 y) := by
  have hr := R_ge y
  have hp := pi_pos
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    sin_ge_sub_cube (mul_nonneg (mul_nonneg hp.le (zero_le_one.trans hr)) (X_nonneg hy i)))
  simp_rw [mul_pow (π * R y)] at h
  rw [Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,← Finset.mul_sum,X_sum,
    mul_one] at h
  have hs := sin_ge_sub_cube (mul_nonneg hp.le (sub_nonneg.mpr hr))
  rw [show π * (R y - 1) = π * R y - π by ring,sin_sub_pi] at hs
  have hf := (R_spec hy).2.1
  unfold radial at hf
  apply le_of_mul_le_mul_left _ hp
  unfold S; linarith

theorem radius_upper (hy : y ∈ simplex k) :
    R y - 1 ≤ π^2 / 12 * S 3 y + 40 * S 4 y := by
  let s := R y - 1
  have hs : 0 ≤ s := sub_nonneg.mpr (R_ge y)
  have hr := radial_bound hy (R_ge _) le_rfl
  have hr0 := R_ge y
  have he : R y ^ 3 - 1 ≤ 6 * s := by
    have h : R y ^ 2 + R y + 1 ≤ 6 := by nlinarith
    unfold s at *; linarith [mul_le_mul_of_nonneg_right h hs]
  have hu : s ≤ 3 * Z y ^ 2 := by
    apply (radial_cube hy hr0 le_rfl).trans
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) hr.le 3).trans
      (by norm_num)) (sq_nonneg _)
  have h₁ : s^3 ≤ 9 * Z y ^ 4 := by
    have h₂ := pow_le_pow_left₀ hs hu 2
    have h₃ : s ≤ 1 := by unfold s; linarith
    linarith [mul_le_mul_of_nonneg_right h₃ (sq_nonneg s)]
  have h₂ := mul_le_mul_of_nonneg_right he (S_nonneg hy 3)
  have h₃ := mul_le_mul_of_nonneg_left (S3_le hy) hs
  have h₄ := mul_le_mul_of_nonneg_right hu (sq_nonneg (Z y))
  have h₅ : s^3 + R y ^ 3 * S 3 y ≤ S 3 y + 27 * S 4 y := by
    linarith [Z4_le y]
  have h₆ : π^2 ≤ 10 := by nlinarith [pi_pos,pi_lt_d4]
  unfold s at *
  linarith [cubic_ineq hy,mul_le_mul_of_nonneg_left h₅ (sq_nonneg π),
    mul_le_mul_of_nonneg_right h₆ (S_nonneg hy 4),S_nonneg hy 4]

theorem radius_lower (hy : y ∈ simplex k) :
    π^2 / 12 * S 3 y - 480 * S 4 y ≤ R y - 1 := by
  have hr := R_ge y
  have hp := pi_pos
  have ht := radial_bound hy hr le_rfl
  have hz := Z_range hy
  rcases (R_spec hy).2.2 with hc|he
  · have h : 3/7 < Z y := by
      rw [hc,cap,div_lt_iff₀ (by linarith [hz.1] : 0 < 1+Z y)] at ht
      linarith
    have hl := (pow_le_pow_left₀ (by norm_num) h.le 4).trans (Z4_le y)
    have h₁ : π^2 ≤ 10 := by nlinarith [pi_lt_d4]
    have h₂ := (S3_le hy).trans (pow_le_one₀ hz.1.le hz.2)
    linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg π)]
  · have ht' : π * R y ≤ 8 := by nlinarith [pi_lt_four]
    have ht0 : π ≤ π * R y := by nlinarith
    have h (i : Fin (k+1)) : sin (π * R y * X y i) ≤ π * R y * X y i -
        π^3 * X y i ^ 3 / 6 + (2*π)^4 * X y i ^ 4 := by
      obtain ⟨hi,hi'⟩ := X_unit hy i
      apply (sin_upper (mul_nonneg (by linarith) hi)
        ((mul_le_of_le_one_right (by linarith) hi').trans ht')).trans
      rw [mul_pow,mul_pow]
      have h₁ := pow_le_pow_left₀ hp.le ht0 3
      have h₂ := pow_le_pow_left₀ (by linarith : 0 ≤ π * R y)
        (by nlinarith : π * R y ≤ 2*π) 4
      linarith [mul_le_mul_of_nonneg_right h₁ (pow_nonneg hi 3),
        mul_le_mul_of_nonneg_right h₂ (pow_nonneg hi 4)]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,
      ← Finset.mul_sum,← Finset.mul_sum,X_sum,mul_one] at hs
    have hsin := sin_le (mul_nonneg hp.le (sub_nonneg.mpr hr))
    rw [show π * (R y - 1) = π * R y - π by ring,sin_sub_pi] at hsin
    unfold radial at he
    have hπ : π^3 ≤ 60 := (pow_le_pow_left₀ hp.le pi_lt_d4.le 3).trans (by norm_num)
    have hmul := mul_le_mul_of_nonneg_right hπ (mul_nonneg hp.le (S_nonneg hy 4))
    apply le_of_mul_le_mul_left _ hp
    unfold S at *
    linarith
end Ngon
