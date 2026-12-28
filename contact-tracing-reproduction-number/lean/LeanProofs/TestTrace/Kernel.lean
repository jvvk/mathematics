import LeanProofs.TestTrace.Closed

/-!
# The size of a component in continuous time

`prob b γ δ k t` is the probability that a component, started by one infective, has `k` infectives at
time `t` and has not been diagnosed. The explicit family below solves the forward equations.
-/

open Real

set_option linter.unusedSectionVars false

namespace TestTrace

noncomputable section

/-- The common denominator. -/
def dn (b γ δ t : ℝ) : ℝ :=
  (disc b γ δ + (b + γ + δ)) + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t)

/-- Ratio of consecutive probabilities. -/
def rr (b γ δ t : ℝ) : ℝ := 2 * b * (1 - exp (-disc b γ δ * t)) / dn b γ δ t

/-- Probability of exactly one infective. -/
def amp (b γ δ t : ℝ) : ℝ := 4 * disc b γ δ ^ 2 * exp (-disc b γ δ * t) / dn b γ δ t ^ 2

/-- `P(k infectives at time t, no diagnosis so far)`. -/
def prob (b γ δ : ℝ) : ℕ → ℝ → ℝ
  | 0, t => 2 * γ * (1 - exp (-disc b γ δ * t)) / dn b γ δ t
  | k + 1, t => amp b γ δ t * rr b γ δ t ^ k

/-- `P(no diagnosis in the component by time t)`. -/
def noDiag (b γ δ t : ℝ) : ℝ := ∑' k, prob b γ δ k t

/-- Mean number of infectives at time `t`. -/
def meanSize (b γ δ t : ℝ) : ℝ := ∑' k : ℕ, k * prob b γ δ k t

variable {b γ δ t : ℝ}

section facts

variable (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb hγ hδ

lemma exp_mem (ht : 0 ≤ t) : 0 < exp (-disc b γ δ * t) ∧ exp (-disc b γ δ * t) ≤ 1 :=
  ⟨exp_pos _, exp_le_one_iff.2 (by nlinarith [disc_pos hb hγ hδ])⟩

lemma dn_ge (ht : 0 ≤ t) : 2 * disc b γ δ ≤ dn b γ δ t := by
  have h := exp_mem hb hγ hδ ht
  have h1 := disc_le hb hγ hδ
  unfold dn
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h.2)]

lemma dn_pos (ht : 0 ≤ t) : 0 < dn b γ δ t := by
  linarith [dn_ge hb hγ hδ ht, disc_pos hb hγ hδ]

/-- The denominator for `z = 1`. -/
lemma dn_sub_pos (ht : 0 ≤ t) :
    0 < dn b γ δ t - 2 * b * (1 - exp (-disc b γ δ * t)) := by
  have h := exp_mem hb hγ hδ ht
  have h1 := c_add_disc_pos hb hγ hδ
  have h2 := disc_sub_c_nonneg hb hγ hδ
  have : dn b γ δ t - 2 * b * (1 - exp (-disc b γ δ * t))
      = (γ + δ - b + disc b γ δ) + (disc b γ δ - (γ + δ - b)) * exp (-disc b γ δ * t) := by
    unfold dn; ring
  rw [this]
  have := mul_nonneg h2 h.1.le
  linarith

lemma rr_nonneg (ht : 0 ≤ t) : 0 ≤ rr b γ δ t :=
  div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 (exp_mem hb hγ hδ ht).2))
    (dn_pos hb hγ hδ ht).le

lemma one_sub_rr (ht : 0 ≤ t) :
    1 - rr b γ δ t = (dn b γ δ t - 2 * b * (1 - exp (-disc b γ δ * t))) / dn b γ δ t := by
  have := (dn_pos hb hγ hδ ht).ne'
  unfold rr; field_simp

lemma rr_lt_one (ht : 0 ≤ t) : rr b γ δ t < 1 := by
  have := one_sub_rr hb hγ hδ ht
  have h2 := div_pos (dn_sub_pos hb hγ hδ ht) (dn_pos hb hγ hδ ht)
  linarith

lemma amp_pos (ht : 0 ≤ t) : 0 < amp b γ δ t := by
  have := disc_pos hb hγ hδ
  have := dn_pos hb hγ hδ ht
  unfold amp; positivity

lemma prob_nonneg (k : ℕ) (ht : 0 ≤ t) : 0 ≤ prob b γ δ k t := by
  rcases k with _ | k
  · exact div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 (exp_mem hb hγ hδ ht).2))
      (dn_pos hb hγ hδ ht).le
  · exact mul_nonneg (amp_pos hb hγ hδ ht).le (pow_nonneg (rr_nonneg hb hγ hδ ht) _)

omit hb hγ hδ in
lemma hasDerivAt_exp' : HasDerivAt (fun t ↦ exp (-disc b γ δ * t))
    (-disc b γ δ * exp (-disc b γ δ * t)) t := by
  have := ((hasDerivAt_id t).const_mul (-disc b γ δ)).exp
  simpa [mul_comm] using this

omit hb hγ hδ in
lemma hasDerivAt_dn : HasDerivAt (dn b γ δ)
    ((disc b γ δ - (b + γ + δ)) * (-disc b γ δ * exp (-disc b γ δ * t))) t :=
  ((hasDerivAt_exp' (b := b) (γ := γ) (δ := δ) (t := t)).const_mul _).const_add _

/-- `r' = b - (b+γ+δ) r + γ r²`. -/
lemma hasDerivAt_rr (ht : 0 ≤ t) : HasDerivAt (rr b γ δ)
    (b - (b + γ + δ) * rr b γ δ t + γ * rr b γ δ t ^ 2) t := by
  have h0 := (dn_pos hb hγ hδ ht).ne'
  have hD := disc_sq (γ := γ) hb hδ
  have h := (((hasDerivAt_exp' (b := b) (γ := γ) (δ := δ) (t := t)).const_sub 1).const_mul (2 * b)).div
    (hasDerivAt_dn) h0
  refine h.congr_deriv ?_
  clear h
  unfold rr
  have hq : dn b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t) := rfl
  generalize dn b γ δ t = q at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hq
  linear_combination (-b * (1 - E) ^ 2) * hD

/-- `A' = (2γr - (b+γ+δ)) A`. -/
lemma hasDerivAt_amp (ht : 0 ≤ t) : HasDerivAt (amp b γ δ)
    ((2 * γ * rr b γ δ t - (b + γ + δ)) * amp b γ δ t) t := by
  have h0 := (dn_pos hb hγ hδ ht).ne'
  have hD := disc_sq (γ := γ) hb hδ
  have h := ((hasDerivAt_exp' (b := b) (γ := γ) (δ := δ) (t := t)).const_mul (4 * disc b γ δ ^ 2)).div
    ((hasDerivAt_dn).pow 2) (pow_ne_zero 2 h0)
  refine h.congr_deriv ?_
  clear h
  unfold rr amp
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hq : dn b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t) := rfl
  generalize dn b γ δ t = q at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hq
  linear_combination (-(1 - E) * D ^ 2 * E) * hD

lemma prob_zero_right (k : ℕ) : prob b γ δ k 0 = if k = 1 then 1 else 0 := by
  have h := (disc_pos hb hγ hδ).ne'
  have hr : rr b γ δ 0 = 0 := by rw [rr, mul_zero, exp_zero, sub_self, mul_zero, zero_div]
  have ha : amp b γ δ 0 = 1 := by
    rw [amp, dn, mul_zero, exp_zero, mul_one, mul_one, div_eq_one_iff_eq]
    · ring
    · ring_nf; simpa using h
  rcases k with _ | _ | k
  · rw [prob, mul_zero, exp_zero, sub_self, mul_zero, zero_div]; rfl
  · rw [prob, ha, pow_zero, mul_one]; rfl
  · rw [prob, hr, pow_succ, mul_zero, mul_zero, ite_eq_right (by omega)]

/-- Forward equation for the empty component. -/
theorem forward_zero (ht : 0 ≤ t) :
    HasDerivAt (prob b γ δ 0) (γ * prob b γ δ 1 t) t := by
  have h0 := (dn_pos hb hγ hδ ht).ne'
  have h := (((hasDerivAt_exp' (b := b) (γ := γ) (δ := δ) (t := t)).const_sub 1).const_mul (2 * γ)).div
    (hasDerivAt_dn) h0
  refine h.congr_deriv ?_
  clear h
  simp only [prob, amp, pow_zero, mul_one]
  have hq : dn b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t) := rfl
  generalize dn b γ δ t = q at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hq
  ring

/-- Forward equations: births at rate `bk`, recoveries at rate `γk`, diagnosis at rate `δk`. -/
theorem forward_succ (k : ℕ) (ht : 0 ≤ t) :
    HasDerivAt (prob b γ δ (k + 1))
      (b * k * prob b γ δ k t - (k + 1) * (b + γ + δ) * prob b γ δ (k + 1) t
        + γ * (k + 2) * prob b γ δ (k + 2) t) t := by
  have h := (hasDerivAt_amp hb hγ hδ ht).mul ((hasDerivAt_rr hb hγ hδ ht).pow k)
  refine h.congr_deriv ?_
  rcases k with _ | k
  · simp only [prob, Pi.pow_apply, pow_zero]; push_cast; ring
  · simp only [prob, Pi.pow_apply, Nat.add_sub_cancel]; push_cast; ring

end facts

end

end TestTrace
