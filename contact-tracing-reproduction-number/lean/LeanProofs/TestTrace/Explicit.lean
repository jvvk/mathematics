import LeanProofs.TestTrace.Kernel

/-!
# Closed forms for the time-dependent quantities, and the renewal identity
-/

open Real MeasureTheory intervalIntegral

set_option linter.unusedSectionVars false

namespace TestTrace

noncomputable section

/-- `P(a person who joins an otherwise empty component, and whose own later reportable
descendants are not diagnosed, is still infectious after time a)`: they do not recover, are not
diagnosed, and no component started by one of their reportable infections is diagnosed. -/
def surv (b γ δ a : ℝ) : ℝ :=
  exp (-((γ + δ) * a) - b * ∫ s in (0 : ℝ)..a, (1 - noDiag b γ δ s))

/-- `∑ k P_k(t) z^(k-1)`. -/
def slope (b γ δ t z : ℝ) : ℝ := amp b γ δ t / (1 - rr b γ δ t * z) ^ 2

/-- limit of `rr` -/
def rinf (b γ δ : ℝ) : ℝ := 2 * b / (disc b γ δ + (b + γ + δ))

def den1 (b γ δ t : ℝ) : ℝ := dn b γ δ t - 2 * b * (1 - exp (-disc b γ δ * t))

def gC (b γ δ t : ℝ) : ℝ :=
  (2 * γ * (1 - exp (-disc b γ δ * t)) + (disc b γ δ - (b + γ + δ))
    + (disc b γ δ + (b + γ + δ)) * exp (-disc b γ δ * t)) / den1 b γ δ t

def hC (b γ δ t : ℝ) : ℝ :=
  2 * disc b γ δ * exp (-((disc b γ δ + (b + γ + δ)) / 2 * t)) / den1 b γ δ t

variable {b γ δ t : ℝ}

section facts

variable (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb hγ hδ

lemma den1_pos (ht : 0 ≤ t) : 0 < den1 b γ δ t := dn_sub_pos hb hγ hδ ht

lemma sum_pos' : 0 < disc b γ δ + (b + γ + δ) := by
  linarith [disc_pos hb hγ hδ]

lemma rinf_nonneg : 0 ≤ rinf b γ δ := div_nonneg (by linarith) (sum_pos' hb hγ hδ).le

lemma rinf_lt_one : rinf b γ δ < 1 := by
  rw [rinf, div_lt_one (sum_pos' hb hγ hδ)]
  linarith [c_add_disc_pos hb hγ hδ]

lemma rinf_pos (hb' : 0 < b) : 0 < rinf b γ δ := div_pos (by linarith) (sum_pos' hb hγ hδ)

/-- `rinf` is a root of `γ x² - (b+γ+δ) x + b`. -/
lemma rinf_root : γ * rinf b γ δ ^ 2 - (b + γ + δ) * rinf b γ δ + b = 0 := by
  have h := (sum_pos' hb hγ hδ).ne'
  have hD := disc_sq (γ := γ) hb hδ
  unfold rinf
  field_simp
  linear_combination b * hD

lemma rr_le_rinf (ht : 0 ≤ t) : rr b γ δ t ≤ rinf b γ δ := by
  have h := exp_mem hb hγ hδ ht
  have hD := disc_pos hb hγ hδ
  unfold rr rinf
  rw [div_le_div_iff₀ (dn_pos hb hγ hδ ht) (sum_pos' hb hγ hδ)]
  unfold dn
  nlinarith [mul_nonneg hb (mul_nonneg hD.le h.1.le)]

lemma amp_le (ht : 0 ≤ t) : amp b γ δ t ≤ exp (-disc b γ δ * t) := by
  have h := exp_mem hb hγ hδ ht
  have hD := disc_pos hb hγ hδ
  have h2 := dn_ge hb hγ hδ ht
  unfold amp
  rw [div_le_iff₀ (pow_pos (dn_pos hb hγ hδ ht) 2)]
  have : (2 * disc b γ δ) ^ 2 ≤ dn b γ δ t ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
  nlinarith [mul_le_mul_of_nonneg_left this h.1.le]

lemma one_sub_rr_mul_pos (ht : 0 ≤ t) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    1 - rinf b γ δ ≤ 1 - rr b γ δ t * z := by
  have h1 := rr_le_rinf hb hγ hδ ht
  have h2 := mul_le_of_le_one_right (rr_nonneg hb hγ hδ ht) hz1
  linarith

lemma slope_pos (ht : 0 ≤ t) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) : 0 < slope b γ δ t z := by
  have := one_sub_rr_mul_pos hb hγ hδ ht hz hz1
  have := rinf_lt_one hb hγ hδ
  exact div_pos (amp_pos hb hγ hδ ht) (pow_pos (by linarith) 2)

lemma slope_le (ht : 0 ≤ t) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    slope b γ δ t z ≤ exp (-disc b γ δ * t) / (1 - rinf b γ δ) ^ 2 := by
  have h1 := one_sub_rr_mul_pos hb hγ hδ ht hz hz1
  have h2 := rinf_lt_one hb hγ hδ
  have h3 : 0 < 1 - rinf b γ δ := by linarith
  unfold slope
  gcongr
  exact amp_le hb hγ hδ ht

/-- `∑ k P_k(t) z^k`. -/
lemma hasSum_mul_pow (ht : 0 ≤ t) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k : ℕ ↦ k * prob b γ δ k t * z ^ k) (z * slope b γ δ t z) := by
  have h1 := one_sub_rr_mul_pos hb hγ hδ ht hz hz1
  have h2 := rinf_lt_one hb hγ hδ
  have h0 : 0 ≤ rr b γ δ t * z := mul_nonneg (rr_nonneg hb hγ hδ ht) hz
  have h3 : ‖rr b γ δ t * z‖ < 1 := by rw [norm_of_nonneg h0]; linarith
  have h4 := (hasSum_choose_mul_geometric_of_norm_lt_one 1 h3).mul_left (z * amp b γ δ t)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert h4 using 1
  · funext k
    simp only [prob, Nat.choose_one_right]
    push_cast; ring
  · unfold slope; norm_num; ring

lemma meanSize_eq (ht : 0 ≤ t) : meanSize b γ δ t = slope b γ δ t 1 := by
  have := (hasSum_mul_pow hb hγ hδ ht zero_le_one le_rfl).tsum_eq
  simpa [meanSize] using this

lemma noDiag_eq (ht : 0 ≤ t) : noDiag b γ δ t = gC b γ δ t := by
  have h3 : ‖rr b γ δ t‖ < 1 := by
    rw [norm_of_nonneg (rr_nonneg hb hγ hδ ht)]; exact rr_lt_one hb hγ hδ ht
  have h4 := (hasSum_geometric_of_norm_lt_one h3).mul_left (amp b γ δ t)
  have h5 : HasSum (fun k ↦ prob b γ δ k t)
      (amp b γ δ t * (1 - rr b γ δ t)⁻¹ + prob b γ δ 0 t) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [prob] using h4
  rw [noDiag, h5.tsum_eq, one_sub_rr hb hγ hδ ht]
  have hq0 := (dn_pos hb hγ hδ ht).ne'
  have hd0 := (den1_pos hb hγ hδ ht).ne'
  have hD := disc_sq (γ := γ) hb hδ
  have hd : den1 b γ δ t = dn b γ δ t - 2 * b * (1 - exp (-disc b γ δ * t)) := rfl
  rw [← hd]
  unfold gC amp
  simp only [prob]
  have hq : dn b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t) := rfl
  generalize den1 b γ δ t = d at *
  generalize dn b γ δ t = q at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hd
  subst hq
  linear_combination (-(1 - E) ^ 2) * hD

lemma hasDerivAt_den1 : HasDerivAt (den1 b γ δ)
    ((disc b γ δ - (b + γ + δ)) * (-disc b γ δ * exp (-disc b γ δ * t))
      - 2 * b * -(-disc b γ δ * exp (-disc b γ δ * t))) t :=
  hasDerivAt_dn.sub ((hasDerivAt_exp'.const_sub 1).const_mul (2 * b))

/-- `g' = b g² - (b+γ+δ) g + γ`. -/
lemma hasDerivAt_gC (ht : 0 ≤ t) : HasDerivAt (gC b γ δ)
    (b * gC b γ δ t ^ 2 - (b + γ + δ) * gC b γ δ t + γ) t := by
  have h0 := (den1_pos hb hγ hδ ht).ne'
  have hD := disc_sq (γ := γ) hb hδ
  have hE := hasDerivAt_exp' (b := b) (γ := γ) (δ := δ) (t := t)
  have h := ((((hE.const_sub 1).const_mul (2 * γ)).add_const (disc b γ δ - (b + γ + δ))).add
    (hE.const_mul (disc b γ δ + (b + γ + δ)))).div (hasDerivAt_den1 hb hγ hδ) h0
  refine h.congr_deriv ?_
  clear h hE
  unfold gC
  simp only [Pi.add_apply]
  have hd : den1 b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t)
    - 2 * b * (1 - exp (-disc b γ δ * t)) := rfl
  generalize den1 b γ δ t = d at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hd
  linear_combination (δ * (1 - E) ^ 2) * hD

/-- `h' = (b g - (b+γ+δ)) h`. -/
lemma hasDerivAt_hC (ht : 0 ≤ t) : HasDerivAt (hC b γ δ)
    ((b * gC b γ δ t - (b + γ + δ)) * hC b γ δ t) t := by
  have h0 := (den1_pos hb hγ hδ ht).ne'
  have hD := disc_sq (γ := γ) hb hδ
  have hF : HasDerivAt (fun t ↦ exp (-((disc b γ δ + (b + γ + δ)) / 2 * t)))
      (-((disc b γ δ + (b + γ + δ)) / 2) * exp (-((disc b γ δ + (b + γ + δ)) / 2 * t))) t := by
    have := ((hasDerivAt_id t).const_mul ((disc b γ δ + (b + γ + δ)) / 2)).neg.exp
    simpa [mul_comm] using this
  have h := (hF.const_mul (2 * disc b γ δ)).div (hasDerivAt_den1 hb hγ hδ) h0
  refine h.congr_deriv ?_
  clear h hF
  unfold gC hC
  have hd : den1 b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t)
    - 2 * b * (1 - exp (-disc b γ δ * t)) := rfl
  generalize den1 b γ δ t = d at *
  generalize exp (-((disc b γ δ + (b + γ + δ)) / 2 * t)) = F at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hd
  linear_combination (-D * F * (1 - E)) * hD

lemma gC_zero : gC b γ δ 0 = 1 := by
  have := (disc_pos hb hγ hδ).ne'
  simp only [gC, den1, dn, mul_zero, exp_zero, sub_self, add_zero, zero_add, mul_one, sub_zero]
  rw [div_eq_one_iff_eq] <;> [ring; (ring_nf; simpa using this)]

lemma hC_zero : hC b γ δ 0 = 1 := by
  have := (disc_pos hb hγ hδ).ne'
  simp only [hC, den1, dn, mul_zero, neg_zero, exp_zero, sub_self, mul_one, sub_zero]
  rw [div_eq_one_iff_eq] <;> [ring; (ring_nf; simpa using this)]

lemma hC_pos (ht : 0 ≤ t) : 0 < hC b γ δ t := by
  have := disc_pos hb hγ hδ
  have := den1_pos hb hγ hδ ht
  unfold hC; positivity

lemma gC_nonneg (ht : 0 ≤ t) : 0 ≤ gC b γ δ t := by
  rw [← noDiag_eq hb hγ hδ ht]
  exact tsum_nonneg fun k ↦ prob_nonneg hb hγ hδ k ht

lemma one_sub_gC (ht : 0 ≤ t) :
    1 - gC b γ δ t = 2 * δ * (1 - exp (-disc b γ δ * t)) / den1 b γ δ t := by
  have h0 := (den1_pos hb hγ hδ ht).ne'
  unfold gC
  rw [eq_div_iff h0, sub_mul, div_mul_cancel₀ _ h0]
  unfold den1 dn; ring

lemma gC_le_one (ht : 0 ≤ t) : gC b γ δ t ≤ 1 := by
  have h := one_sub_gC hb hγ hδ ht
  have : 0 ≤ 2 * δ * (1 - exp (-disc b γ δ * t)) / den1 b γ δ t :=
    div_nonneg (mul_nonneg (by linarith) (sub_nonneg.2 (exp_mem hb hγ hδ ht).2))
      (den1_pos hb hγ hδ ht).le
  linarith

lemma gC_lt_one (ht : 0 < t) : gC b γ δ t < 1 := by
  have h := one_sub_gC hb hγ hδ ht.le
  have h2 : exp (-disc b γ δ * t) < 1 :=
    exp_lt_one_iff.2 (by nlinarith [mul_pos (disc_pos hb hγ hδ) ht])
  have : 0 < 2 * δ * (1 - exp (-disc b γ δ * t)) / den1 b γ δ t :=
    div_pos (mul_pos (by linarith) (sub_pos.2 h2)) (den1_pos hb hγ hδ ht.le)
  linarith

lemma continuousOn_gC : ContinuousOn (gC b γ δ) (Set.Ici 0) := fun _ ht ↦
  (hasDerivAt_gC hb hγ hδ ht).continuousAt.continuousWithinAt

lemma surv_eq (ht : 0 ≤ t) : surv b γ δ t = hC b γ δ t := by
  have hsub : Set.uIcc 0 t ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self
  have h1 : ∫ s in (0 : ℝ)..t, (1 - noDiag b γ δ s) = ∫ s in (0 : ℝ)..t, (1 - gC b γ δ s) := by
    apply intervalIntegral.integral_congr
    intro s hs
    simp only [noDiag_eq hb hγ hδ (hsub hs)]
  have h2 : ∫ s in (0 : ℝ)..t, (b * gC b γ δ s - (b + γ + δ)) = log (hC b γ δ t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ log (hC b γ δ s)),
      hC_zero hb hγ hδ, log_one, sub_zero]
    · intro s hs
      have h3 := (hC_pos hb hγ hδ (hsub hs)).ne'
      refine ((hasDerivAt_hC hb hγ hδ (hsub hs)).log h3).congr_deriv ?_
      field_simp
    · exact (((continuousOn_gC hb hγ hδ).mono hsub).const_mul b |>.sub
        continuousOn_const).intervalIntegrable
  have hi : IntervalIntegrable (gC b γ δ) volume 0 t :=
    ((continuousOn_gC hb hγ hδ).mono hsub).intervalIntegrable
  have h3 : -((γ + δ) * t) - b * ∫ s in (0 : ℝ)..t, (1 - gC b γ δ s) = log (hC b γ δ t) := by
    rw [← h2, intervalIntegral.integral_sub (hi.const_mul b) intervalIntegrable_const,
      intervalIntegral.integral_sub intervalIntegrable_const hi,
      intervalIntegral.integral_const_mul]
    simp; ring
  rw [surv, h1, h3, exp_log (hC_pos hb hγ hδ ht)]

/-- The derivative behind the renewal identity. -/
lemma hasDerivAt_renewal {τ : ℝ} (ht : 0 ≤ t) (hτ : t ≤ τ) :
    HasDerivAt (fun t ↦ slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))
      (b * (gC b γ δ (τ - t) * slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))) t := by
  have hs : 0 ≤ τ - t := sub_nonneg.2 hτ
  have hT : HasDerivAt (fun t ↦ τ - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub τ
  have hg := (hasDerivAt_gC hb hγ hδ hs).comp t hT
  have hh := (hasDerivAt_hC hb hγ hδ hs).comp t hT
  have hA := hasDerivAt_amp hb hγ hδ ht
  have hr := hasDerivAt_rr hb hγ hδ ht
  have hne : 1 - rr b γ δ t * gC b γ δ (τ - t) ≠ 0 := by
    have := one_sub_rr_mul_pos hb hγ hδ ht (gC_nonneg hb hγ hδ hs) (gC_le_one hb hγ hδ hs)
    have := rinf_lt_one hb hγ hδ
    linarith
  have h := (hA.div (((hr.mul hg).const_sub 1).pow 2) (pow_ne_zero 2 hne)).mul hh
  refine h.congr_deriv ?_
  clear h hg hh hA hr hT
  simp only [slope, Function.comp, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  generalize gC b γ δ (τ - t) = g at *
  generalize hC b γ δ (τ - t) = h at *
  generalize amp b γ δ t = A at *
  generalize rr b γ δ t = r at *
  field_simp
  ring

lemma slope_zero {z : ℝ} : slope b γ δ 0 z = 1 := by
  have h := (disc_pos hb hγ hδ).ne'
  simp only [slope, amp, rr, dn, mul_zero, exp_zero, sub_self, mul_one, zero_div, zero_mul,
    sub_zero, one_pow, div_one]
  rw [div_eq_one_iff_eq] <;> [ring; (ring_nf; simpa using h)]

end facts

end

end TestTrace
