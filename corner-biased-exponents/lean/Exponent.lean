import Bootstrap
open Filter
noncomputable section
namespace Corner
variable {w : ℕ → ℝ}

def surfaceOrder (w : ℕ → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)^2*w n ≤ B
lemma defect_bdd (h : Rec w) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, |defect w n| ≤ B := by
  obtain ⟨C,hc,e⟩ := h.estimate
  refine ⟨C*33,by positivity,?_⟩
  filter_upwards [e,eventually_gt_atTop 0] with n hn h0
  exact hn.trans (mul_le_mul_of_nonneg_left (by
    linarith [(running_bound h n).2.2,budget_bound h n h0]) hc.le)

lemma fast_implies_surface (h : Rec w) (h' : linearDecay (massSum w)) : surfaceOrder w := by
  obtain ⟨C,hc,e⟩ := h'
  obtain ⟨B,hb,b⟩ := defect_bdd h
  refine ⟨B+4/15*C,by positivity,?_⟩
  filter_upwards [e,b,eventually_gt_atTop 0] with n hn bn h0
  have eq := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp ((le_abs_self _).trans hn)
  have t := (le_abs_self _).trans bn
  unfold defect at t; linarith
lemma slow_implies_scale (h : Rec w) (h' : slowLower (massSum w)) :
    Scale w (-(1+alpha)) (fun _ => True) := by
  obtain ⟨c,hc,lo⟩ := h'
  obtain ⟨K,hk,hi⟩ := first_w h
  obtain ⟨B,hb,b⟩ := defect_bdd h
  have p : 0 < 1-alpha := by linarith [alpha_bounds.2]
  have limit : Tendsto (fun n : ℕ => (n:ℝ)^(1-alpha)) atTop atTop :=
    (tendsto_rpow_atTop p).comp tendsto_natCast_atTop_atTop
  refine ⟨2/15*c,K,by positivity,hk,?_⟩
  filter_upwards [lo,hi,b,limit.eventually (eventually_ge_atTop (B/(2/15*c))),
    eventually_gt_atTop 0] with n l u t e h0
  intro _
  have hn : 0 < (n:ℝ) := by positivity
  have s := (running_bound h n).2.1
  rw [abs_of_nonneg s] at l
  rw [Real.rpow_sub hn,Real.rpow_one] at e
  have el := (div_le_iff₀ (by positivity : 0 < 2/15*c)).mp e
  have ll := mul_le_mul_of_nonneg_left l hn.le
  have bb := (abs_le.mp t).1
  unfold defect at bb
  rw [Real.rpow_neg hn.le, Real.rpow_add hn,Real.rpow_one]
  constructor
  · rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    field_simp at el ll
    nlinarith [mul_le_mul_of_nonneg_right bb (show 0 ≤ (n:ℝ)^alpha by positivity)]
  · rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at u
    linarith
theorem height_exponent (h : Rec w) (geometric : ¬ surfaceOrder w) :
    Scale w (-(1+alpha)) (fun _ => True) := by
  rcases recurrence_alternative h with a|a
  · exact (geometric (fast_implies_surface h a)).elim
  · exact slow_implies_scale h a
#print axioms height_exponent
end Corner

