import LeanProofs.TestTrace.Growth

/-!
# The size of the component of a typical infective

`wt k = ∫ exp(-αt) k P_k(t) dt`. Its ratios increase with `b` and decrease with `α` when `α ≥ 0`.
-/

open Real MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace TestTrace

noncomputable section

def wt (b γ δ α : ℝ) (k : ℕ) : ℝ := ∫ t in Ioi 0, exp (-α * t) * (k * prob b γ δ k t)

variable {b γ δ t α : ℝ}

lemma measurable_prob (b γ δ : ℝ) (k : ℕ) : Measurable (prob b γ δ k) := by
  have h1 := measurable_rr b γ δ
  have h2 := measurable_amp b γ δ
  rcases k with _ | k
  · unfold prob dn; fun_prop
  · unfold prob; fun_prop

section facts

variable (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb hγ hδ

lemma prob_succ_le (k : ℕ) (ht : 0 ≤ t) :
    prob b γ δ (k + 1) t ≤ exp (-disc b γ δ * t) * rinf b γ δ ^ k := by
  have h1 := amp_le hb hγ hδ ht
  have h2 := rr_le_rinf hb hγ hδ ht
  have h3 := rr_nonneg hb hγ hδ ht
  have h4 := (amp_pos hb hγ hδ ht).le
  change amp b γ δ t * rr b γ δ t ^ k ≤ _
  gcongr

lemma integrable_prob (hα : -disc b γ δ < α) (k : ℕ) :
    IntegrableOn (fun t ↦ exp (-α * t) * prob b γ δ (k + 1) t) (Ioi 0) := by
  have h1 : IntegrableOn (fun t ↦ exp (-(α + disc b γ δ) * t) * rinf b γ δ ^ k)
      (Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by linarith)).mul_const _
  refine h1.mono' ((by fun_prop : Measurable fun t : ℝ ↦ exp (-α * t)).mul
      (measurable_prob b γ δ _)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := le_of_lt ht
  rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (prob_nonneg hb hγ hδ _ ht'))]
  calc _ ≤ exp (-α * t) * (exp (-disc b γ δ * t) * rinf b γ δ ^ k) := by
        gcongr; exact prob_succ_le hb hγ hδ k ht'
    _ = _ := by
        rw [show -(α + disc b γ δ) * t = -α * t + -disc b γ δ * t by ring, exp_add]; ring

lemma wt_succ (k : ℕ) : wt b γ δ α (k + 1)
    = (k + 1) * ∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1) t := by
  unfold wt
  rw [← integral_const_mul]
  congr 1; funext t; push_cast; ring

lemma wt_nonneg (k : ℕ) : 0 ≤ wt b γ δ α k :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have := prob_nonneg hb hγ hδ k (le_of_lt ht); positivity

omit hb hγ hδ in
lemma wt_zero : wt b γ δ α 0 = 0 := by simp [wt]

lemma wt_pos (hb' : 0 < b) (hα : -disc b γ δ < α) (k : ℕ) : 0 < wt b γ δ α (k + 1) := by
  rw [wt_succ hb hγ hδ]
  have : 0 < ∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1) t := by
    have h := integral_lt_of_lt (f := fun _ ↦ 0) integrableOn_zero
      (integrable_prob hb hγ hδ hα k) ?_
    · simpa using h
    intro t ht
    have h1 : 0 < rr b γ δ t := by
      apply div_pos (mul_pos (by linarith) (sub_pos.2 _)) (dn_pos hb hγ hδ ht.le)
      exact exp_lt_one_iff.2 (by nlinarith [mul_pos (disc_pos hb hγ hδ) ht])
    have := amp_pos hb hγ hδ ht.le
    unfold prob; positivity
  positivity

lemma wt_bound (hα : -disc b γ δ < α) (k : ℕ) :
    wt b γ δ α (k + 1) ≤ (1 / (α + disc b γ δ)) * ((k + 1) * rinf b γ δ ^ k) := by
  have h0 : 0 < α + disc b γ δ := by linarith
  rw [wt_succ hb hγ hδ]
  have h1 : ∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1) t
      ≤ ∫ t in Ioi 0, exp (-(α + disc b γ δ) * t) * rinf b γ δ ^ k := by
    apply setIntegral_mono_on (integrable_prob hb hγ hδ hα k)
      ((exp_neg_integrableOn_Ioi 0 h0).mul_const _) measurableSet_Ioi
    intro t ht
    calc _ ≤ exp (-α * t) * (exp (-disc b γ δ * t) * rinf b γ δ ^ k) := by
          gcongr; exact prob_succ_le hb hγ hδ k (le_of_lt ht)
      _ = _ := by
          rw [show -(α + disc b γ δ) * t = -α * t + -disc b γ δ * t by ring, exp_add]; ring
  have h2 : ∫ t in Ioi 0, exp (-(α + disc b γ δ) * t) = 1 / (α + disc b γ δ) := by
    have := integral_exp_mul_Ioi (a := -(α + disc b γ δ)) (by linarith) 0
    rw [this, mul_zero, exp_zero, neg_div_neg_eq]
  rw [integral_mul_const, h2] at h1
  calc _ ≤ (k + 1 : ℝ) * (1 / (α + disc b γ δ) * rinf b γ δ ^ k) := by gcongr
    _ = _ := by ring

/-- `a_{k+2} ≤ (k+2)/(k+1) · rinf · a_{k+1}`. -/
lemma wt_ratio (hα : -disc b γ δ < α) (k : ℕ) :
    (k + 1) * wt b γ δ α (k + 2) ≤ (k + 2) * (rinf b γ δ * wt b γ δ α (k + 1)) := by
  rw [wt_succ hb hγ hδ k, wt_succ hb hγ hδ (k + 1)]
  have h1 : ∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1 + 1) t
      ≤ rinf b γ δ * ∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1) t := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (integrable_prob hb hγ hδ hα (k + 1))
      ((integrable_prob hb hγ hδ hα k).const_mul _) measurableSet_Ioi
    intro t ht
    have ht' : 0 ≤ t := le_of_lt ht
    have h2 := rr_le_rinf hb hγ hδ ht'
    have h3 := prob_nonneg hb hγ hδ (k + 1) ht'
    have h4 : prob b γ δ (k + 1 + 1) t = rr b γ δ t * prob b γ δ (k + 1) t := by
      unfold prob; ring
    rw [h4]
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg (exp_pos (-α * t)).le h3)
    linarith
  push_cast
  have h5 : (0 : ℝ) ≤ (k + 1) * (k + 2) := by positivity
  have := mul_le_mul_of_nonneg_left h1 h5
  linarith

/-- The recursion from the forward equations. -/
lemma wt_rec (hα : -disc b γ δ < α) (k : ℕ) :
    (α / (k + 2) + (b + γ + δ)) * wt b γ δ α (k + 2)
      = b * wt b γ δ α (k + 1) + γ * wt b γ δ α (k + 3) := by
  have i1 := integrable_prob hb hγ hδ hα k
  have i2 := integrable_prob hb hγ hδ hα (k + 1)
  have i3 := integrable_prob hb hγ hδ hα (k + 2)
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ exp (-α * t) * prob b γ δ (k + 1 + 1) t)
      (b * (k + 1) * (exp (-α * t) * prob b γ δ (k + 1) t)
        - (α + (k + 2) * (b + γ + δ)) * (exp (-α * t) * prob b γ δ (k + 1 + 1) t)
        + γ * (k + 3) * (exp (-α * t) * prob b γ δ (k + 2 + 1) t)) t := by
    intro t ht
    have hE : HasDerivAt (fun t ↦ exp (-α * t)) (-α * exp (-α * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-α)).exp
      simpa [mul_comm] using this
    refine (hE.mul (forward_succ hb hγ hδ (k + 1) ht)).congr_deriv ?_
    push_cast; ring
  have hint : IntegrableOn (fun t ↦ b * (k + 1) * (exp (-α * t) * prob b γ δ (k + 1) t)
        - (α + (k + 2) * (b + γ + δ)) * (exp (-α * t) * prob b γ δ (k + 1 + 1) t)
        + γ * (k + 3) * (exp (-α * t) * prob b γ δ (k + 2 + 1) t)) (Ioi 0) :=
    ((i1.const_mul _).sub (i2.const_mul _)).add (i3.const_mul _)
  have hlim : Tendsto (fun t ↦ exp (-α * t) * prob b γ δ (k + 1 + 1) t) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ exp (-(α + disc b γ δ) * t) * rinf b γ δ ^ (k + 1)) atTop
        (𝓝 (0 * rinf b γ δ ^ (k + 1))) := by
      apply Tendsto.mul_const
      exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    rw [zero_mul] at h0
    apply squeeze_zero' _ _ h0
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (exp_pos _).le (prob_nonneg hb hγ hδ _ ht)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      calc _ ≤ exp (-α * t) * (exp (-disc b γ δ * t) * rinf b γ δ ^ (k + 1)) := by
            gcongr; exact prob_succ_le hb hγ hδ (k + 1) ht
        _ = _ := by
            rw [show -(α + disc b γ δ) * t = -α * t + -disc b γ δ * t by ring, exp_add]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have i12 : IntegrableOn (fun t ↦ b * (k + 1) * (exp (-α * t) * prob b γ δ (k + 1) t)
        - (α + (k + 2) * (b + γ + δ)) * (exp (-α * t) * prob b γ δ (k + 1 + 1) t)) (Ioi 0) :=
    (i1.const_mul _).sub (i2.const_mul _)
  rw [integral_add i12 (i3.const_mul _), integral_sub (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, prob_zero_right hb hγ hδ] at h
  simp only [show k + 1 + 1 ≠ 1 by omega, ite_false, mul_zero, sub_zero] at h
  rw [wt_succ hb hγ hδ k, wt_succ hb hγ hδ (k + 1), wt_succ hb hγ hδ (k + 2)]
  push_cast
  have : (k + 2 : ℝ) ≠ 0 := by positivity
  clear hd hint hlim i1 i2 i3 i12
  generalize (∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1) t) = I₁ at *
  generalize (∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 1 + 1) t) = I₂ at *
  generalize (∫ t in Ioi 0, exp (-α * t) * prob b γ δ (k + 2 + 1) t) = I₃ at *
  field_simp
  linear_combination (-(k + 2 : ℝ)) * h

/-- For `α ≥ 0` the weights are nonincreasing. -/
lemma wt_anti (hα : 0 ≤ α) (k : ℕ) : wt b γ δ α (k + 2) ≤ wt b γ δ α (k + 1) := by
  have hα' : -disc b γ δ < α := by linarith [disc_pos hb hγ hδ]
  have hr := rinf_lt_one hb hγ hδ
  have hr0 := rinf_nonneg hb hγ hδ
  -- true for large `k`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 1 / (1 - rinf b γ δ) ≤ N := exists_nat_ge _
  have hbig : ∀ k, N ≤ k → wt b γ δ α (k + 2) ≤ wt b γ δ α (k + 1) := by
    intro k hk
    have h1 := wt_ratio hb hγ hδ hα' k
    have h2 := wt_nonneg hb hγ hδ (α := α) (k + 1)
    have h3 : 1 ≤ (1 - rinf b γ δ) * (k + 2) := by
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_le_iff₀ (by linarith)] at hN
      nlinarith
    have h4 : ((k : ℝ) + 1) * wt b γ δ α (k + 2) ≤ (k + 1) * wt b γ δ α (k + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 h3) h2]
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hstep : ∀ k, wt b γ δ α (k + 3) ≤ wt b γ δ α (k + 2) →
      wt b γ δ α (k + 2) ≤ wt b γ δ α (k + 1) := by
    intro k hk
    have h1 := wt_rec hb hγ hδ hα' k
    have h2 := wt_nonneg hb hγ hδ (α := α) (k + 2)
    rcases hb.eq_or_lt with rfl | hb'
    · have h5 : wt 0 γ δ α (k + 2) = 0 := by
        have h6 : rinf 0 γ δ = 0 := by simp [rinf]
        have h7 := wt_bound hb hγ hδ hα' (k + 1)
        rw [h6] at h7
        have : wt 0 γ δ α (k + 2) ≤ 0 := by simpa using h7
        linarith
      rw [h5]; exact wt_nonneg hb hγ hδ _
    · have h3 : 0 ≤ α / (k + 2) * wt b γ δ α (k + 2) := by positivity
      have h4 : b * wt b γ δ α (k + 2) ≤ b * wt b γ δ α (k + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hk hγ, mul_nonneg hδ.le h2]
      exact le_of_mul_le_mul_left h4 hb'
  have hall : ∀ n k, N ≤ k + n → wt b γ δ α (k + 2) ≤ wt b γ δ α (k + 1) := by
    intro n
    induction n with
    | zero => exact fun k hk ↦ hbig k hk
    | succ n ih => exact fun k hk ↦ hstep k (ih (k + 1) (by omega))
  exact hall N k (by omega)

end facts

section two

variable {b₁ b₂ α₁ α₂ : ℝ} (hb₁ : 0 < b₁) (hbb : b₁ ≤ b₂) (hγ : 0 ≤ γ) (hδ : 0 < δ)
  (hα₂ : 0 ≤ α₂) (hαα : α₂ ≤ α₁)
include hb₁ hbb hγ hδ

lemma rinf_mono : rinf b₁ γ δ ≤ rinf b₂ γ δ := by
  have hb₂ := hb₁.trans_le hbb
  have r1 := rinf_root hb₁.le hγ hδ
  have r2 := rinf_root hb₂.le hγ hδ
  have l1 := rinf_lt_one hb₁.le hγ hδ
  have l2 := rinf_lt_one hb₂.le hγ hδ
  have p1 := rinf_nonneg hb₁.le hγ hδ
  have p2 := rinf_nonneg hb₂.le hγ hδ
  set x := rinf b₁ γ δ
  set y := rinf b₂ γ δ
  by_contra h
  push Not at h
  -- subtract the two equations
  have h1 : (x - y) * (b₂ + γ + δ - γ * (x + y)) = (b₂ - b₁) * (x - 1) := by
    linear_combination r2 - r1
  have h2 : (b₂ - b₁) * (x - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  -- the second factor is positive
  have h3 : y * (b₂ + γ + δ - γ * (x + y)) = b₂ - γ * x * y := by
    linear_combination -r2
  have hy0 : 0 < y := rinf_pos hb₂.le hγ hδ hb₂
  have h4 : 0 < b₂ + γ + δ - γ * (x + y) := by
    have h5 : γ * y ^ 2 < b₂ := by
      have h6 : (b₂ + γ + δ) * y < 2 * b₂ := by
        have h7 := sum_pos' hb₂.le hγ hδ
        have h8 : y * (disc b₂ γ δ + (b₂ + γ + δ)) = 2 * b₂ := by
          simp only [y, rinf]; field_simp
        nlinarith [mul_pos hy0 (disc_pos hb₂.le hγ hδ)]
      linarith
    -- at `x`, use the first equation
    have h9 : γ * x ^ 2 < b₁ := by
      have h7 := sum_pos' hb₁.le hγ hδ
      have h8 : x * (disc b₁ γ δ + (b₁ + γ + δ)) = 2 * b₁ := by
        simp only [x, rinf]; field_simp
      nlinarith [mul_pos (hy0.trans h) (disc_pos hb₁.le hγ hδ)]
    have h10 : γ * x * y < b₂ := by nlinarith [mul_nonneg hγ (sq_nonneg (x - y))]
    by_contra hn
    push Not at hn
    nlinarith
  nlinarith [mul_pos (sub_pos.2 h) h4]

include hα₂ hαα

/-- **Likelihood ratio order.** -/
theorem wt_lr (k : ℕ) :
    wt b₁ γ δ α₁ (k + 2) * wt b₂ γ δ α₂ (k + 1) ≤ wt b₂ γ δ α₂ (k + 2) * wt b₁ γ δ α₁ (k + 1) := by
  have hb₂ := hb₁.trans_le hbb
  have hα₁ := hα₂.trans hαα
  have a1 : -disc b₁ γ δ < α₁ := by linarith [disc_pos hb₁.le hγ hδ]
  have a2 : -disc b₂ γ δ < α₂ := by linarith [disc_pos hb₂.le hγ hδ]
  let W : ℕ → ℝ := fun k ↦ wt b₂ γ δ α₂ (k + 2) * wt b₁ γ δ α₁ (k + 1)
    - wt b₂ γ δ α₂ (k + 1) * wt b₁ γ δ α₁ (k + 2)
  have hstep : ∀ k, γ / b₂ * W (k + 1) ≤ W k := by
    intro k
    have r1 := wt_rec hb₁.le hγ hδ a1 k
    have r2 := wt_rec hb₂.le hγ hδ a2 k
    have m1 := wt_anti hb₁.le hγ hδ hα₁ (k + 1)
    have p1 := wt_nonneg hb₁.le hγ hδ (α := α₁) (k + 2)
    have p2 := wt_nonneg hb₂.le hγ hδ (α := α₂) (k + 2)
    have p3 := wt_nonneg hb₁.le hγ hδ (α := α₁) (k + 3)
    have key : b₁ * b₂ * W k = b₁ * (γ * W (k + 1))
        + wt b₂ γ δ α₂ (k + 2) * ((b₂ - b₁) * (γ * (wt b₁ γ δ α₁ (k + 2) - wt b₁ γ δ α₁ (k + 3))
          + δ * wt b₁ γ δ α₁ (k + 2)) + (b₂ * α₁ - b₁ * α₂) / (k + 2) * wt b₁ γ δ α₁ (k + 2)) := by
      simp only [W]
      linear_combination (-b₂ * wt b₂ γ δ α₂ (k + 2)) * r1 + (b₁ * wt b₁ γ δ α₁ (k + 2)) * r2
    have h1 : 0 ≤ b₂ * α₁ - b₁ * α₂ := by
      have := mul_le_mul hbb hαα hα₂ hb₂.le
      linarith
    have h2 : 0 ≤ wt b₂ γ δ α₂ (k + 2) * ((b₂ - b₁) * (γ * (wt b₁ γ δ α₁ (k + 2)
          - wt b₁ γ δ α₁ (k + 3)) + δ * wt b₁ γ δ α₁ (k + 2))
          + (b₂ * α₁ - b₁ * α₂) / (k + 2) * wt b₁ γ δ α₁ (k + 2)) := by
      have h3 : 0 ≤ wt b₁ γ δ α₁ (k + 2) - wt b₁ γ δ α₁ (k + 3) := sub_nonneg.2 m1
      have h4 : 0 ≤ b₂ - b₁ := sub_nonneg.2 hbb
      positivity
    have h5 : b₁ * (γ * W (k + 1)) ≤ b₁ * (b₂ * W k) := by linarith
    have h6 := le_of_mul_le_mul_left h5 hb₁
    rw [div_mul_eq_mul_div, div_le_iff₀ hb₂]; linarith
  have hiter : ∀ n k, (γ / b₂) ^ n * W (k + n) ≤ W k := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      calc (γ / b₂) ^ (n + 1) * W (k + (n + 1)) = (γ / b₂) ^ n * (γ / b₂ * W (k + n + 1)) := by
            rw [pow_succ]; ring_nf
        _ ≤ (γ / b₂) ^ n * W (k + n) := by gcongr; exact hstep _
        _ ≤ W k := ih k
  -- the iterated term tends to zero
  set r := rinf b₂ γ δ with hr
  have hr0 : 0 ≤ r := rinf_nonneg hb₂.le hγ hδ
  have hr1 : r < 1 := rinf_lt_one hb₂.le hγ hδ
  have hrr : rinf b₁ γ δ ≤ r := rinf_mono hb₁ hbb hγ hδ
  have hr1' := rinf_nonneg hb₁.le hγ hδ
  have hθ : γ / b₂ * r ^ 2 < 1 := by
    have h8 : r * (disc b₂ γ δ + (b₂ + γ + δ)) = 2 * b₂ := by
      have := sum_pos' hb₂.le hγ hδ
      rw [hr, rinf]; field_simp
    have h9 := rinf_root hb₂.le hγ hδ
    have h10 : 0 < r := rinf_pos hb₂.le hγ hδ hb₂
    rw [div_mul_eq_mul_div, div_lt_one hb₂]
    nlinarith [mul_pos h10 (disc_pos hb₂.le hγ hδ)]
  have hθ0 : 0 ≤ γ / b₂ * r ^ 2 := by positivity
  have hθn : ‖γ / b₂ * r ^ 2‖ < 1 := by rwa [norm_of_nonneg hθ0]
  set C := (1 / (α₂ + disc b₂ γ δ)) * (1 / (α₁ + disc b₁ γ δ)) with hC
  have hC2 : 0 < α₂ + disc b₂ γ δ := by linarith
  have hC1 : 0 < α₁ + disc b₁ γ δ := by linarith
  have hlow : ∀ j, -(C * ((j + 2) ^ 2 * (r ^ 2) ^ j)) ≤ W j := by
    intro j
    have q2 := wt_bound hb₂.le hγ hδ a2 j
    have q1 := wt_bound hb₁.le hγ hδ a1 (j + 1)
    have n1 := wt_nonneg hb₁.le hγ hδ (α := α₁) (j + 2)
    have n2 := wt_nonneg hb₂.le hγ hδ (α := α₂) (j + 1)
    have n3 := mul_nonneg (wt_nonneg hb₂.le hγ hδ (α := α₂) (j + 2))
      (wt_nonneg hb₁.le hγ hδ (α := α₁) (j + 1))
    have s1 : wt b₁ γ δ α₁ (j + 2) ≤ (1 / (α₁ + disc b₁ γ δ)) * ((j + 2) * r ^ j) := by
      refine q1.trans ?_
      push_cast
      have : rinf b₁ γ δ ^ (j + 1) ≤ r ^ j :=
        (pow_le_pow_left₀ hr1' hrr _).trans (pow_le_pow_of_le_one hr0 hr1.le (by omega))
      have e : ((j : ℝ) + 1 + 1) = j + 2 := by ring
      rw [e]
      gcongr
    have s2 : wt b₂ γ δ α₂ (j + 1) ≤ (1 / (α₂ + disc b₂ γ δ)) * ((j + 2) * r ^ j) := by
      refine q2.trans ?_
      gcongr; linarith
    have := mul_le_mul s2 s1 n1 (by positivity)
    simp only [W]
    have e : (1 / (α₂ + disc b₂ γ δ)) * ((j + 2) * r ^ j)
        * ((1 / (α₁ + disc b₁ γ δ)) * ((j + 2) * r ^ j)) = C * ((j + 2) ^ 2 * (r ^ 2) ^ j) := by
      rw [hC, ← pow_mul, mul_comm 2 j, pow_mul]; ring
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ -(C * (r ^ 2) ^ k * (((n : ℝ) + (k + 2)) ^ 2
      * (γ / b₂ * r ^ 2) ^ n))) atTop (𝓝 0) := by
    have l2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hθn
    have l1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hθn
    have l0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hθn
    have := ((l2.add (l1.const_mul (2 * ((k : ℝ) + 2)))).add
      (l0.const_mul (((k : ℝ) + 2) ^ 2))).const_mul (-(C * (r ^ 2) ^ k))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n ↦ ?_
    ring
  have hW : 0 ≤ W k := by
    apply le_of_tendsto' hlim
    intro n
    refine le_trans ?_ (hiter n k)
    have h1 := mul_le_mul_of_nonneg_left (hlow (k + n)) (by positivity : 0 ≤ (γ / b₂) ^ n)
    refine le_trans (le_of_eq ?_) h1
    push_cast
    rw [mul_pow, pow_add (r ^ 2)]; ring
  simp only [W] at hW
  linarith

/-- The order for any two indices. -/
theorem wt_lr' {i j : ℕ} (hij : i ≤ j) :
    wt b₁ γ δ α₁ j * wt b₂ γ δ α₂ i ≤ wt b₂ γ δ α₂ j * wt b₁ γ δ α₁ i := by
  have hb₂ := hb₁.trans_le hbb
  have hα₁ := hα₂.trans hαα
  have a1 : -disc b₁ γ δ < α₁ := by linarith [disc_pos hb₁.le hγ hδ]
  have a2 : -disc b₂ γ δ < α₂ := by linarith [disc_pos hb₂.le hγ hδ]
  rcases i with _ | i
  · simp [wt_zero]
  induction j, hij using Nat.le_induction with
  | base => linarith
  | succ j hj ih =>
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    have h := wt_lr hb₁ hbb hγ hδ hα₂ hαα m
    have p1 := wt_pos hb₁.le hγ hδ hb₁ a1 m
    have p2 := wt_pos hb₂.le hγ hδ hb₂ a2 m
    have p3 := wt_pos hb₁.le hγ hδ hb₁ a1 i
    have p4 := wt_pos hb₂.le hγ hδ hb₂ a2 i
    have h3 := mul_le_mul_of_nonneg_right h p4.le
    have h4 := mul_le_mul_of_nonneg_left ih (wt_nonneg hb₂.le hγ hδ (α := α₂) (m + 2))
    refine le_of_mul_le_mul_right ?_ p2
    linarith

end two

/-- Chebyshev's inequality for two weights in likelihood ratio order. -/
lemma chebyshev {f u v : ℕ → ℝ} (hf : Antitone f) (hu : Summable fun k ↦ ‖u k‖)
    (hv : Summable fun k ↦ ‖v k‖) (hfu : Summable fun k ↦ ‖f k * u k‖)
    (hfv : Summable fun k ↦ ‖f k * v k‖) (h : ∀ i j, i ≤ j → u j * v i ≤ v j * u i) :
    (∑' k, f k * v k) * ∑' k, u k ≤ (∑' k, f k * u k) * ∑' k, v k := by
  have s1 := summable_mul_of_summable_norm hfv hu
  have s2 := summable_mul_of_summable_norm hfu hv
  rw [tsum_mul_tsum_of_summable_norm hfv hu, tsum_mul_tsum_of_summable_norm hfu hv, ← sub_nonneg,
    ← s2.tsum_sub s1]
  have s3 := s2.sub s1
  have hsw : ∑' z : ℕ × ℕ, (f z.1 * u z.1 * v z.2 - f z.1 * v z.1 * u z.2)
      = ∑' z : ℕ × ℕ, (f z.2 * u z.2 * v z.1 - f z.2 * v z.2 * u z.1) :=
    ((Equiv.prodComm ℕ ℕ).tsum_eq
      (fun z : ℕ × ℕ ↦ f z.1 * u z.1 * v z.2 - f z.1 * v z.1 * u z.2)).symm
  have s4 : Summable fun z : ℕ × ℕ ↦ (f z.2 * u z.2 * v z.1 - f z.2 * v z.2 * u z.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.2 s3
  have : 0 ≤ ∑' z : ℕ × ℕ, ((f z.1 * u z.1 * v z.2 - f z.1 * v z.1 * u z.2)
      + (f z.2 * u z.2 * v z.1 - f z.2 * v z.2 * u z.1)) := by
    apply tsum_nonneg
    rintro ⟨i, j⟩
    simp only
    have e : f i * u i * v j - f i * v i * u j + (f j * u j * v i - f j * v j * u i)
        = (f i - f j) * (v j * u i - u j * v i) := by ring
    rw [e]
    rcases le_total i j with hij | hij
    · exact mul_nonneg (sub_nonneg.2 (hf hij)) (sub_nonneg.2 (h i j hij))
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf hij))
      have := h j i hij
      linarith
  rw [s3.tsum_add s4, ← hsw] at this
  linarith

end

end TestTrace
