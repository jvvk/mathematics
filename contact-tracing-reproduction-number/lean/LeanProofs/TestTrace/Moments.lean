import LeanProofs.TestTrace.Size

/-!
# Generating function and mean of the size weights
-/

open Real MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace TestTrace

noncomputable section

/-- `∑ k² P_k(t)`. -/
def sq (b γ δ t : ℝ) : ℝ := amp b γ δ t * (1 + rr b γ δ t) / (1 - rr b γ δ t) ^ 3

/-- `∫ exp(-αt) ∑ k P_k(t) z^k dt`. -/
def gen (b γ δ α z : ℝ) : ℝ := ∫ t in Ioi 0, exp (-α * t) * (z * slope b γ δ t z)

def mom (b γ δ α : ℝ) : ℝ := ∫ t in Ioi 0, exp (-α * t) * sq b γ δ t

variable {b γ δ t α : ℝ} (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb hγ hδ

lemma wt_swap (hα : -disc b γ δ < α) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k) (hc1 : ∀ k, c k ≤ k + 1) :
    HasSum (fun k ↦ c k * wt b γ δ α k)
      (∫ t in Ioi 0, exp (-α * t) * ∑' k : ℕ, c k * (k * prob b γ δ k t)) := by
  have hr0 := rinf_nonneg hb hγ hδ
  have hr1 := rinf_lt_one hb hγ hδ
  have h0 : 0 < α + disc b γ δ := by linarith
  have hF : ∀ k : ℕ, IntegrableOn (fun t ↦ c k * (exp (-α * t) * (k * prob b γ δ k t))) (Ioi 0) := by
    intro k
    rcases k with _ | k
    · simp [integrableOn_zero]
    · have := (integrable_prob hb hγ hδ hα k).const_mul (c (k + 1) * (k + 1))
      refine this.congr (.of_forall fun t ↦ ?_)
      push_cast; ring
  have hnorm : ∀ k : ℕ, ∫ t in Ioi 0, ‖c k * (exp (-α * t) * (k * prob b γ δ k t))‖
      = c k * wt b γ δ α k := by
    intro k
    rw [wt, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have := prob_nonneg hb hγ hδ k (le_of_lt ht)
    have := hc k
    exact norm_of_nonneg (by positivity)
  have hsum : Summable fun k : ℕ ↦ c k * wt b γ δ α k := by
    rw [← summable_nat_add_iff 1]
    have hrn : ‖rinf b γ δ‖ < 1 := by rwa [norm_of_nonneg hr0]
    have s2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
    have s1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
    have s0 := summable_pow_mul_geometric_of_norm_lt_one 0 hrn
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (hc _) (wt_nonneg hb hγ hδ _)) (fun k ↦ ?_)
      (((s2.add (s1.mul_left 3)).add (s0.mul_left 2)).mul_left (1 / (α + disc b γ δ)))
    have h1 := wt_bound hb hγ hδ hα k
    have h2 := hc1 (k + 1)
    have h3 := mul_le_mul h2 h1 (wt_nonneg hb hγ hδ _) (by positivity)
    refine h3.trans (le_of_eq ?_)
    push_cast; ring
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0)) hF
    (by simp_rw [hnorm]; exact hsum)
  have e1 : (fun k : ℕ ↦ ∫ t in Ioi 0, c k * (exp (-α * t) * (k * prob b γ δ k t)))
      = fun k ↦ c k * wt b γ δ α k := by
    funext k; rw [integral_const_mul]; rfl
  rw [e1] at h
  convert h using 2
  funext t
  rw [← tsum_mul_left]
  congr 1; funext k; ring

lemma hasSum_gen (hα : -disc b γ δ < α) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    HasSum (fun k ↦ z ^ k * wt b γ δ α k) (gen b γ δ α z) := by
  have h := wt_swap hb hγ hδ hα (c := fun k ↦ z ^ k) (fun k ↦ pow_nonneg hz k)
    (fun k ↦ (pow_le_one₀ hz hz1).trans (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have := (hasSum_mul_pow hb hγ hδ (le_of_lt ht) hz hz1).tsum_eq
  simp only
  rw [← this]
  congr 2; funext k; ring

lemma hasSum_wt (hα : -disc b γ δ < α) : HasSum (wt b γ δ α) (lap b γ δ α) := by
  have h := hasSum_gen hb hγ hδ hα zero_le_one le_rfl
  simpa [gen, lap] using h

lemma hasSum_sq (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * (k * prob b γ δ k t)) (sq b γ δ t) := by
  have hr1 := rr_lt_one hb hγ hδ ht
  have h3 : ‖rr b γ δ t‖ < 1 := by rwa [norm_of_nonneg (rr_nonneg hb hγ hδ ht)]
  have h4 := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 h3).mul_left 2).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 1 h3) |>.mul_left (amp b γ δ t)
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
  convert h4 using 1
  · funext k
    simp only [prob, Nat.choose_one_right]
    rw [Nat.cast_choose_two]
    push_cast; ring
  · have : 1 - rr b γ δ t ≠ 0 := by linarith
    unfold sq; norm_num; field_simp; ring

lemma hasSum_mom (hα : -disc b γ δ < α) :
    HasSum (fun k : ℕ ↦ (k : ℝ) * wt b γ δ α k) (mom b γ δ α) := by
  have h := wt_swap hb hγ hδ hα (c := fun k ↦ (k : ℝ)) (fun k ↦ Nat.cast_nonneg k)
    (fun k ↦ by linarith)
  convert h using 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [(hasSum_sq hb hγ hδ (le_of_lt ht)).tsum_eq]

/-- Summing the forward equations: `1 + (b-γ-α) ∑a_k = δ ∑ k a_k`. -/
lemma moment_identity (hα : -disc b γ δ < α) :
    1 + (b - γ - α) * lap b γ δ α = δ * mom b γ δ α := by
  have hr1 := rinf_lt_one hb hγ hδ
  have i1 := integrable_slope hb hγ hδ hα zero_le_one le_rfl
  have hmsq : Measurable (sq b γ δ) := by
    have h1 := measurable_rr b γ δ
    have h2 := measurable_amp b γ δ
    unfold sq; fun_prop
  have i2 : IntegrableOn (fun t ↦ exp (-α * t) * sq b γ δ t) (Ioi 0) := by
    refine (i1.const_mul (2 / (1 - rinf b γ δ))).mono'
      ((by fun_prop : Measurable fun t : ℝ ↦ exp (-α * t)).mul hmsq).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    have h1 := one_sub_rr_mul_pos hb hγ hδ ht' zero_le_one le_rfl
    rw [mul_one] at h1
    have h2 := rr_nonneg hb hγ hδ ht'
    have h3 := amp_pos hb hγ hδ ht'
    have h4 := rr_lt_one hb hγ hδ ht'
    have h5 : 0 < 1 - rr b γ δ t := by linarith
    have h6 := slope_pos hb hγ hδ ht' zero_le_one le_rfl
    have e : sq b γ δ t = (1 + rr b γ δ t) / (1 - rr b γ δ t) * slope b γ δ t 1 := by
      unfold sq slope; rw [mul_one]; field_simp
    rw [norm_of_nonneg (by unfold sq; positivity), e]
    have h7 : (1 + rr b γ δ t) / (1 - rr b γ δ t) ≤ 2 / (1 - rinf b γ δ) := by
      apply div_le_div₀ <;> linarith
    calc _ ≤ exp (-α * t) * (2 / (1 - rinf b γ δ) * slope b γ δ t 1) := by gcongr
      _ = _ := by ring
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ exp (-α * t) * slope b γ δ t 1)
      ((b - γ - α) * (exp (-α * t) * slope b γ δ t 1) - δ * (exp (-α * t) * sq b γ δ t)) t := by
    intro t ht
    have hE : HasDerivAt (fun t ↦ exp (-α * t)) (-α * exp (-α * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-α)).exp
      simpa [mul_comm] using this
    have h5 : 1 - rr b γ δ t ≠ 0 := by linarith [rr_lt_one hb hγ hδ ht]
    have h6 : HasDerivAt (fun t ↦ slope b γ δ t 1)
        ((b - γ) * slope b γ δ t 1 - δ * sq b γ δ t) t := by
      have h := (hasDerivAt_amp hb hγ hδ ht).div
        (((hasDerivAt_rr hb hγ hδ ht).const_sub 1).pow 2) (pow_ne_zero 2 h5)
      have hfun : (fun t ↦ slope b γ δ t 1) = amp b γ δ / (fun t ↦ 1 - rr b γ δ t) ^ 2 := by
        funext t; simp [slope]
      rw [hfun]
      refine h.congr_deriv ?_
      clear h hfun
      simp only [sq, slope, Pi.pow_apply, mul_one]
      generalize amp b γ δ t = A at *
      generalize rr b γ δ t = r at *
      field_simp
      ring
    refine (hE.mul h6).congr_deriv ?_
    ring
  have hlim : Tendsto (fun t ↦ exp (-α * t) * slope b γ δ t 1) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t ↦ exp (-(α + disc b γ δ) * t) * (1 / (1 - rinf b γ δ) ^ 2)) atTop
        (𝓝 (0 * (1 / (1 - rinf b γ δ) ^ 2))) := by
      apply Tendsto.mul_const
      exact tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    rw [zero_mul] at h0
    apply squeeze_zero' _ _ h0
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (exp_pos _).le (slope_pos hb hγ hδ ht zero_le_one le_rfl).le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      calc _ ≤ exp (-α * t) * (exp (-disc b γ δ * t) / (1 - rinf b γ δ) ^ 2) := by
            gcongr; exact slope_le hb hγ hδ ht zero_le_one le_rfl
        _ = _ := by
            rw [show -(α + disc b γ δ) * t = -α * t + -disc b γ δ * t by ring, exp_add]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd ((i1.const_mul _).sub (i2.const_mul _)) hlim
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    slope_zero hb hγ hδ] at h
  simp only [mul_zero, exp_zero, mul_one, zero_sub] at h
  unfold lap mom
  linarith

lemma lap_le_mom (hα : -disc b γ δ < α) : lap b γ δ α ≤ mom b γ δ α := by
  refine hasSum_le (fun k ↦ ?_) (hasSum_wt hb hγ hδ hα) (hasSum_mom hb hγ hδ hα)
  have h := wt_nonneg hb hγ hδ (α := α) k
  rcases k with _ | k
  · simp [wt_zero]
  · push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) h]

end

end TestTrace
