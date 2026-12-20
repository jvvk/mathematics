import HeightBand
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
theorem square_lower (p q : Bias) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ R : ℕ in atTop,
      b ≤ tailProb p q (R^2) * (R:ℝ)^alpha := by
  obtain ⟨c,x,l⟩ := height_lower p q
  obtain ⟨C,y,e⟩ := overflow_bound p q
  obtain ⟨L,a,m⟩ := choose_height x y
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  obtain ⟨N,u⟩ := eventually_atTop.mp l
  refine ⟨c/(2*(L:ℝ)^alpha),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with R k r
  have rp : 0 < (R:ℝ) := by positivity
  let H := (L:ℝ)*R/4
  have t : 4 ≤ L*R := by nlinarith
  have h : 2*H+2 ≤ ↑(L*R) := by
    have j : (4:ℝ) ≤ ↑(L*R) := by exact_mod_cast t
    unfold H; push_cast at *; linarith
  have d := u (L*R) (by nlinarith)
  have f : (law p q).real (heightBand (L*R)) ≤
      tailProb p q (R^2) + (law p q).real (overflow (R^2) H) :=
    (measureReal_mono (tall_cover h) (measure_ne_top (law p q) _)).trans (measureReal_union_le _ _)
  rw [Nat.cast_mul,Real.mul_rpow lp.le rp.le] at d
  have j := d.trans (mul_le_mul_of_nonneg_right f (by positivity))
  have z := e R r H (by unfold H; positivity)
  have s : (law p q).real (overflow (R^2) H)*(R:ℝ)^alpha * L ≤ 4*C := by
    apply le_of_mul_le_mul_right _ rp
    unfold H at z; linarith
  have g : 2*(law p q).real (overflow (R^2) H)*(R:ℝ)^alpha*(L:ℝ)^alpha ≤ c := by
    apply le_of_mul_le_mul_right _ lp
    linarith [mul_le_mul_of_nonneg_right s (show 0 ≤ (L:ℝ)^alpha by positivity)]
  rw [div_le_iff₀ (by positivity)]
  linarith
#print axioms square_lower
end Corner.Bands

