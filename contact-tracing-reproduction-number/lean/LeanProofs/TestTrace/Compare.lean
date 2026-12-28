import LeanProofs.TestTrace.Growth

/-!
# The two reproduction numbers compared
-/

open Real MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace TestTrace

noncomputable section

variable {b γ δ t α x y a : ℝ}

/-- `J` is the mean of `g^K` for the people infected at time `t`. -/
def Jf (b γ δ g t : ℝ) : ℝ := g * ((1 - rr b γ δ t) / (1 - rr b γ δ t * g)) ^ 2

section facts

variable (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb hγ hδ

lemma rr_mono {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : rr b γ δ s ≤ rr b γ δ t := by
  have ht := hs.trans hst
  have hD := disc_pos hb hγ hδ
  have hE : exp (-disc b γ δ * t) ≤ exp (-disc b γ δ * s) := by
    apply exp_le_exp.2; nlinarith
  unfold rr
  rw [div_le_div_iff₀ (dn_pos hb hγ hδ hs) (dn_pos hb hγ hδ ht)]
  unfold dn
  nlinarith [mul_nonneg hb (mul_nonneg hD.le (sub_nonneg.2 hE))]

lemma Jf_mul {g : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (ht : 0 ≤ t) :
    slope b γ δ t 1 * Jf b γ δ g t = g * slope b γ δ t g := by
  have h1 := one_sub_rr_mul_pos hb hγ hδ ht hg hg1
  have h2 := rinf_lt_one hb hγ hδ
  have h3 : 1 - rr b γ δ t * g ≠ 0 := by linarith
  have h4 : 1 - rr b γ δ t ≠ 0 := by linarith [rr_lt_one hb hγ hδ ht]
  unfold slope Jf
  rw [mul_one]
  field_simp

lemma Jf_anti {g s : ℝ} (hg : 0 ≤ g) (hg1 : g ≤ 1) (hs : 0 ≤ s) (hst : s ≤ t) :
    Jf b γ δ g t ≤ Jf b γ δ g s := by
  have ht := hs.trans hst
  have h2 := rinf_lt_one hb hγ hδ
  have a1 := one_sub_rr_mul_pos hb hγ hδ ht hg hg1
  have a2 := one_sub_rr_mul_pos hb hγ hδ hs hg hg1
  have a3 := rr_lt_one hb hγ hδ ht
  have a4 := rr_mono hb hγ hδ hs hst
  unfold Jf
  have h5 : (1 - rr b γ δ t) / (1 - rr b γ δ t * g) ≤ (1 - rr b γ δ s) / (1 - rr b γ δ s * g) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.2 a4) (sub_nonneg.2 hg1)]
  have h6 : 0 ≤ (1 - rr b γ δ t) / (1 - rr b γ δ t * g) :=
    div_nonneg (by linarith) (by linarith)
  gcongr

lemma Jf_lt_one {g : ℝ} (hg : 0 ≤ g) (hg1 : g < 1) (ht : 0 ≤ t) : Jf b γ δ g t < 1 := by
  have h2 := rinf_lt_one hb hγ hδ
  have a1 := one_sub_rr_mul_pos hb hγ hδ ht hg hg1.le
  have a3 := rr_lt_one hb hγ hδ ht
  have a4 := rr_nonneg hb hγ hδ ht
  have h5 : (1 - rr b γ δ t) / (1 - rr b γ δ t * g) ≤ 1 := by
    rw [div_le_one (by linarith)]
    nlinarith
  have h6 : 0 ≤ (1 - rr b γ δ t) / (1 - rr b γ δ t * g) :=
    div_nonneg (by linarith) (by linarith)
  unfold Jf
  have : ((1 - rr b γ δ t) / (1 - rr b γ δ t * g)) ^ 2 ≤ 1 := pow_le_one₀ h6 h5
  nlinarith

/-- **Faster growth means younger cases**: the survival probability of a typical case increases
strictly with the growth rate used in the average. -/
theorem survive_lt (hb' : 0 < b) (hx : -disc b γ δ < x) (hxy : x < y) (ha : 0 < a) :
    survive b γ δ x a < survive b γ δ y a := by
  have hy := hx.trans hxy
  have hg := gC_nonneg hb hγ hδ ha.le
  have hg1 := gC_lt_one hb hγ hδ ha
  have hMx := lap_pos hb hγ hδ hx
  have hMy := lap_pos hb hγ hδ hy
  have hM := lap_strictAnti hb hγ hδ hx hxy
  rw [survive_eq hb hγ hδ ha.le, survive_eq hb hγ hδ ha.le, div_lt_div_iff₀ (by positivity)
    (by positivity)]
  unfold num
  have hh := hC_pos hb hγ hδ ha.le
  set g := gC b γ δ a
  let I : ℝ → ℝ := fun x ↦ ∫ t in Ioi 0, exp (-x * t) * (g * slope b γ δ t g)
  have hIi : ∀ x, -disc b γ δ < x →
      IntegrableOn (fun t ↦ exp (-x * t) * (g * slope b γ δ t g)) (Ioi 0) := by
    intro x hx
    have := (integrable_slope hb hγ hδ hx hg hg1.le).const_mul g
    refine this.congr (.of_forall fun t ↦ ?_)
    ring
  have hMi := fun x (hx : -disc b γ δ < x) ↦ integrable_slope hb hγ hδ hx zero_le_one le_rfl
  set c := (1 + b * lap b γ δ y) / (1 + b * lap b γ δ x) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c < 1 := by rw [hc, div_lt_one (by positivity)]; gcongr
  have hce : 1 + b * lap b γ δ y = c * (1 + b * lap b γ δ x) := by rw [hc]; field_simp
  set t₀ := -log c / (y - x) with ht₀
  have hyx : 0 < y - x := sub_pos.2 hxy
  have ht₀0 : 0 ≤ t₀ := div_nonneg (by linarith [log_neg hc0 hc1]) hyx.le
  have hct : exp (-(y - x) * t₀) = c := by
    rw [ht₀, show -(y - x) * (-log c / (y - x)) = log c by field_simp, exp_log hc0]
  set j := Jf b γ δ g t₀
  have hj : j < 1 := Jf_lt_one hb hγ hδ hg hg1 ht₀0
  have key : 0 ≤ ∫ t in Ioi 0, ((exp (-y * t) * (g * slope b γ δ t g)
      - c * (exp (-x * t) * (g * slope b γ δ t g)))
      - j * (exp (-y * t) * slope b γ δ t 1 - c * (exp (-x * t) * slope b γ δ t 1))) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht : 0 ≤ t := le_of_lt ht
    have hm := slope_pos hb hγ hδ ht zero_le_one le_rfl
    rw [← Jf_mul hb hγ hδ hg hg1.le ht, ← hct]
    have he : exp (-y * t) = exp (-(y - x) * t) * exp (-x * t) := by rw [← exp_add]; ring_nf
    rw [he]
    have : 0 ≤ (exp (-(y - x) * t) - exp (-(y - x) * t₀)) * (Jf b γ δ g t - j) := by
      rcases le_total t t₀ with h | h
      · apply mul_nonneg
        · rw [sub_nonneg, exp_le_exp]; nlinarith
        · exact sub_nonneg.2 (Jf_anti hb hγ hδ hg hg1.le ht h)
      · apply mul_nonneg_of_nonpos_of_nonpos
        · rw [sub_nonpos, exp_le_exp]; nlinarith
        · exact sub_nonpos.2 (Jf_anti hb hγ hδ hg hg1.le ht₀0 h)
    have h2 := mul_nonneg this (mul_pos (exp_pos (-x * t)) hm).le
    linarith
  have e1 : IntegrableOn (fun t ↦ exp (-y * t) * (g * slope b γ δ t g)
      - c * (exp (-x * t) * (g * slope b γ δ t g))) (Ioi 0) :=
    (hIi y hy).sub ((hIi x hx).const_mul c)
  have e2 : IntegrableOn (fun t ↦ j * (exp (-y * t) * slope b γ δ t 1
      - c * (exp (-x * t) * slope b γ δ t 1))) (Ioi 0) :=
    ((hMi y hy).sub ((hMi x hx).const_mul c)).const_mul j
  rw [integral_sub e1 e2, integral_sub (hIi y hy) ((hIi x hx).const_mul c), integral_const_mul,
    integral_const_mul, integral_sub (hMi y hy) ((hMi x hx).const_mul c), integral_const_mul] at key
  change 0 ≤ I y - c * I x - j * (lap b γ δ y - c * lap b γ δ x) at key
  change hC b γ δ a * (1 + b * I x) * (1 + b * lap b γ δ y)
    < hC b γ δ a * (1 + b * I y) * (1 + b * lap b γ δ x)
  have h3 : c * (1 + b * I x) < 1 + b * I y := by
    have h4 := mul_nonneg hb key
    have h5 : b * (lap b γ δ y - c * lap b γ δ x) = c - 1 := by linarith
    nlinarith [mul_pos (sub_pos.2 hc1) (sub_pos.2 hj)]
  rw [hce]
  have h6 : 0 < hC b γ δ a * (1 + b * lap b γ δ x) := by positivity
  nlinarith [mul_lt_mul_of_pos_left h3 h6]

lemma survive_nonneg (hx : -disc b γ δ < x) (ha : 0 ≤ a) : 0 ≤ survive b γ δ x a := by
  have := lap_pos hb hγ hδ hx
  rw [survive_eq hb hγ hδ ha]
  exact div_nonneg (num_pos hb hγ hδ ha).le (by positivity)

lemma hC_le (ha : 0 ≤ a) : hC b γ δ a ≤ exp (-(γ + δ) * a) := by
  rw [← surv_eq hb hγ hδ ha, surv, exp_le_exp]
  have : 0 ≤ ∫ s in (0 : ℝ)..a, (1 - noDiag b γ δ s) := by
    apply intervalIntegral.integral_nonneg ha
    intro s hs
    rw [noDiag_eq hb hγ hδ hs.1]
    linarith [gC_le_one hb hγ hδ hs.1]
  nlinarith [mul_nonneg hb this]

lemma survive_le (hx : -disc b γ δ < x) (ha : 0 ≤ a) :
    survive b γ δ x a ≤ hC b γ δ a := by
  have hM := lap_pos hb hγ hδ hx
  have hg := gC_nonneg hb hγ hδ ha
  have hg1 := gC_le_one hb hγ hδ ha
  rw [survive_eq hb hγ hδ ha, div_le_iff₀ (by positivity)]
  unfold num
  have hh := (hC_pos hb hγ hδ ha).le
  gcongr
  unfold lap
  apply setIntegral_mono_on _ (integrable_slope hb hγ hδ hx zero_le_one le_rfl) measurableSet_Ioi
  · intro t ht
    have ht : 0 ≤ t := le_of_lt ht
    gcongr
    have h1 := one_sub_rr_mul_pos hb hγ hδ ht zero_le_one le_rfl
    have h2 := rinf_lt_one hb hγ hδ
    have h3 := rr_nonneg hb hγ hδ ht
    have h4 : slope b γ δ t (gC b γ δ a) ≤ slope b γ δ t 1 := by
      unfold slope
      have := (amp_pos hb hγ hδ ht).le
      gcongr
      · apply pow_pos; linarith
      · linarith
    have h5 := (slope_pos hb hγ hδ ht hg hg1).le
    nlinarith
  · have := (integrable_slope hb hγ hδ hx hg hg1).const_mul (gC b γ δ a)
    refine this.congr (.of_forall fun t ↦ ?_)
    ring

lemma integrable_survive (hx : -disc b γ δ < x) : IntegrableOn (survive b γ δ x) (Ioi 0) := by
  have h1 : IntegrableOn (fun a ↦ exp (-(γ + δ) * a)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 (by linarith)
  have h2 : IntegrableOn (fun a ↦ num b γ δ x a / (1 + b * lap b γ δ x)) (Ioi 0) := by
    refine h1.mono' (measurable_num.measurable.div_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    have ha : 0 ≤ a := le_of_lt ha
    rw [← survive_eq hb hγ hδ ha, norm_of_nonneg (survive_nonneg hb hγ hδ hx ha)]
    exact (survive_le hb hγ hδ hx ha).trans (hC_le hb hγ hδ ha)
  exact h2.congr_fun (fun a ha ↦ (survive_eq hb hγ hδ (le_of_lt ha)).symm) measurableSet_Ioi

lemma laplace_survive (hx : -disc b γ δ < x) :
    ∫ a in Ioi 0, exp (-x * a) * survive b γ δ x a = lap b γ δ x / (1 + b * lap b γ δ x) := by
  rw [← (laplace_num hb hγ hδ hx).2, ← integral_div]
  · rw [(laplace_num hb hγ hδ hx).2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    simp only [survive_eq hb hγ hδ (le_of_lt ha)]
    ring

lemma lap_eq_meanSize :
    ∫ t in Ioi 0, exp (-x * t) * meanSize b γ δ t = lap b γ δ x := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [meanSize_eq hb hγ hδ (le_of_lt ht)]

/-- `g' = -δ m`. -/
lemma riccati_eq (ht : 0 ≤ t) :
    b * gC b γ δ t ^ 2 - (b + γ + δ) * gC b γ δ t + γ = -(δ * slope b γ δ t 1) := by
  have h0 := (den1_pos hb hγ hδ ht).ne'
  have hq := (dn_pos hb hγ hδ ht).ne'
  have hD := disc_sq (γ := γ) hb hδ
  have h1 : slope b γ δ t 1 = 4 * disc b γ δ ^ 2 * exp (-disc b γ δ * t) / den1 b γ δ t ^ 2 := by
    unfold slope
    rw [mul_one, one_sub_rr hb hγ hδ ht]
    change _ / (den1 b γ δ t / _) ^ 2 = _
    unfold amp
    field_simp
  rw [h1]
  unfold gC
  have hd : den1 b γ δ t = (disc b γ δ + (b + γ + δ))
    + (disc b γ δ - (b + γ + δ)) * exp (-disc b γ δ * t)
    - 2 * b * (1 - exp (-disc b γ δ * t)) := rfl
  generalize den1 b γ δ t = d at *
  generalize exp (-disc b γ δ * t) = E at *
  generalize disc b γ δ = D at *
  field_simp
  subst hd
  linear_combination (-δ * (1 - E) ^ 2) * hD

/-- Mean total infectious time of a component is `u/δ`. -/
lemma lap_zero : lap b γ δ 0 = uu b γ δ / δ := by
  have hD := disc_pos hb hγ hδ
  have hE : Tendsto (fun t ↦ exp (-disc b γ δ * t)) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    exact tendsto_id.const_mul_atTop_of_neg (by linarith)
  have hlim : Tendsto (fun t ↦ -gC b γ δ t / δ) atTop (𝓝 ((uu b γ δ - 1) / δ)) := by
    have h1 : Tendsto (fun t ↦ 2 * δ * (1 - exp (-disc b γ δ * t)) / den1 b γ δ t) atTop
        (𝓝 (2 * δ * (1 - 0) / (disc b γ δ + (b + γ + δ) + (disc b γ δ - (b + γ + δ)) * 0
          - 2 * b * (1 - 0)))) := by
      apply Tendsto.div
      · exact (hE.const_sub 1).const_mul _
      · exact ((hE.const_mul _).const_add _).sub ((hE.const_sub 1).const_mul _)
      · have := c_add_disc_pos hb hγ hδ
        linarith
    have h2 : 2 * δ * (1 - 0) / (disc b γ δ + (b + γ + δ) + (disc b γ δ - (b + γ + δ)) * 0
          - 2 * b * (1 - 0)) = uu b γ δ := by
      unfold uu; congr 1 <;> ring
    rw [h2] at h1
    refine ((h1.sub_const 1).div_const δ).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← one_sub_gC hb hγ hδ ht]; ring
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (g := fun t ↦ -gC b γ δ t / δ)
    (g' := fun t ↦ slope b γ δ t 1) (l := (uu b γ δ - 1) / δ) ?_ ?_ hlim
  · unfold lap
    simp only [neg_zero, zero_mul, exp_zero, one_mul]
    rw [h, gC_zero hb hγ hδ]; ring
  · intro t ht
    refine ((hasDerivAt_gC hb hγ hδ ht).neg.div_const δ).congr_deriv ?_
    rw [riccati_eq hb hγ hδ ht]; field_simp
  · intro t ht
    exact (slope_pos hb hγ hδ (le_of_lt ht) zero_le_one le_rfl).le

end facts

variable {β p : ℝ}

/-- **Euler-Lotka identity** for the typical case: `1 = β ∫ exp(-α a) S(a) da`. -/
theorem IsGrowthRate.eulerLotka (h : IsGrowthRate β γ δ p α) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hp : 0 ≤ p) :
    β * ∫ a in Ioi 0, exp (-α * a) * survive (β * p) γ δ α a = 1 := by
  have hb : 0 ≤ β * p := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [lap_eq_meanSize hb hγ hδ] at h2
  have hM := lap_pos hb hγ hδ h1
  rw [laplace_survive hb hγ hδ h1]
  have : 1 + β * p * lap (β * p) γ δ α = β * lap (β * p) γ δ α := by linarith
  rw [this]; field_simp

/-- With no discounting the growth-phase average is the individual reproduction number. -/
theorem rStar_zero (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p) :
    rStar β γ δ p 0 = rInd β γ δ p := by
  have hb : 0 ≤ β * p := by positivity
  have hD := disc_pos hb hγ hδ
  have h := laplace_survive hb hγ hδ (x := 0) (by linarith)
  simp only [neg_zero, zero_mul, exp_zero, one_mul] at h
  rw [rStar, h, lap_zero hb hγ hδ, rInd_eq hβ hγ hδ hp]
  have hu := uu_pos hb hγ hδ
  have hr := uu_root hb hγ hδ
  have h3 : 0 < δ + β * p * uu (β * p) γ δ := by positivity
  have h4 : 0 < γ + δ + β * p * uu (β * p) γ δ := by positivity
  field_simp
  linear_combination hr

theorem rStar_strictMono (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 < p)
    (hx : -disc (β * p) γ δ < x) (hxy : x < y) : rStar β γ δ p x < rStar β γ δ p y := by
  have hb : 0 < β * p := by positivity
  unfold rStar
  gcongr
  exact integral_lt_of_lt (integrable_survive hb.le hγ hδ hx)
    (integrable_survive hb.le hγ hδ (hx.trans hxy)) fun a ha ↦
      survive_lt hb.le hγ hδ hb hx hxy ha

/-- The sign of the growth rate and the threshold of `R_ind`. -/
theorem IsGrowthRate.sign (h : IsGrowthRate β γ δ p α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hp : 0 ≤ p) (hp1 : p < 1) : (0 < α ↔ 1 < rInd β γ δ p) ∧ (α = 0 ↔ rInd β γ δ p = 1) := by
  have hb : 0 ≤ β * p := by positivity
  have hD := disc_pos hb hγ hδ
  obtain ⟨h1, h2⟩ := h
  rw [lap_eq_meanSize hb hγ hδ] at h2
  have h0 : -disc (β * p) γ δ < 0 := by linarith
  have hM := lap_pos hb hγ hδ h0
  have he : 0 < β * (1 - p) := mul_pos hβ (by linarith)
  have hR : rInd β γ δ p = β * (lap (β * p) γ δ 0 / (1 + β * p * lap (β * p) γ δ 0)) := by
    rw [← rStar_zero hβ hγ hδ hp, rStar]
    have h := laplace_survive hb hγ hδ h0
    simp only [neg_zero, zero_mul, exp_zero, one_mul] at h
    rw [h]
  have hpos : 0 < 1 + β * p * lap (β * p) γ δ 0 := by positivity
  have hR1 : rInd β γ δ p - 1
      = (β * (1 - p) * lap (β * p) γ δ 0 - 1) / (1 + β * p * lap (β * p) γ δ 0) := by
    rw [hR]; field_simp; ring
  have k1 : 0 < α → 1 < rInd β γ δ p := by
    intro hα
    have := mul_lt_mul_of_pos_left (lap_strictAnti hb hγ hδ h0 hα) he
    have := div_pos (by linarith : 0 < β * (1 - p) * lap (β * p) γ δ 0 - 1) hpos
    linarith
  have k2 : α = 0 → rInd β γ δ p = 1 := by
    rintro rfl
    rw [h2] at hR1; simp at hR1; linarith
  have k3 : α < 0 → rInd β γ δ p < 1 := by
    intro hα
    have := mul_lt_mul_of_pos_left (lap_strictAnti hb hγ hδ h1 hα) he
    have := div_neg_of_neg_of_pos (by linarith : β * (1 - p) * lap (β * p) γ δ 0 - 1 < 0) hpos
    linarith
  rcases lt_trichotomy α 0 with h | h | h
  · have := k3 h; constructor <;> constructor <;> intro <;> linarith
  · have := k2 h; constructor <;> constructor <;> intro <;> linarith
  · have := k1 h; constructor <;> constructor <;> intro <;> linarith

/-- **Theorem.** While cases grow the true average exceeds `R_ind`; at zero growth the two agree;
while cases decline it is smaller. All three numbers have the same threshold. -/
theorem IsGrowthRate.compare (h : IsGrowthRate β γ δ p α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hp : 0 < p) (hp1 : p < 1) :
    (0 < α → 1 < rInd β γ δ p ∧ rInd β γ δ p < rStar β γ δ p α) ∧
    (α = 0 → rInd β γ δ p = 1 ∧ rStar β γ δ p α = 1) ∧
    (α < 0 → rInd β γ δ p < 1 ∧ rStar β γ δ p α < rInd β γ δ p) := by
  have hs := h.sign hβ hγ hδ hp.le hp1
  have hD := disc_pos (b := β * p) (by positivity) hγ hδ
  have h0 := rStar_zero hβ hγ hδ hp.le
  refine ⟨fun hα ↦ ⟨hs.1.1 hα, ?_⟩, fun hα ↦ ⟨hs.2.1 hα, ?_⟩, fun hα ↦ ⟨?_, ?_⟩⟩
  · rw [← h0]; exact rStar_strictMono hβ hγ hδ hp (by linarith) hα
  · rw [hα, h0]; exact hs.2.1 hα
  · rcases lt_trichotomy (rInd β γ δ p) 1 with h | h | h
    · exact h
    · exact absurd (hs.2.2 h) hα.ne
    · exact absurd (hs.1.2 h) hα.le.not_gt
  · rw [← h0]; exact rStar_strictMono hβ hγ hδ hp h.1 hα

end

end TestTrace
