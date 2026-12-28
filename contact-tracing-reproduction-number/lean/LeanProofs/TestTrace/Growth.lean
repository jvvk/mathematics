import LeanProofs.TestTrace.Explicit

/-!
# The growth phase: definitions, the Euler-Lotka identity, and comparison with `R_ind`
-/

open Real MeasureTheory Set Filter Topology

set_option linter.unusedSectionVars false

namespace TestTrace

noncomputable section

/-- Expected sum over the members of a component of `exp(-α s) f k`, where the member is infected
at time `s` and is the `k`-th infective present (himself included). The first member has `s = 0`,
`k = 1`; the others are infected at rate `b k` while there are `k` infectives. -/
def total (b γ δ α : ℝ) (f : ℕ → ℝ) : ℝ :=
  f 1 + b * ∫ t in Ioi 0, exp (-α * t) * ∑' k : ℕ, k * prob b γ δ k t * f (k + 1)

/-- The probability that a typical newly infected person is still infectious a time `a` later, in
a population whose growth rate is `α`. -/
def survive (b γ δ α a : ℝ) : ℝ :=
  total b γ δ α (fun k ↦ surv b γ δ a * noDiag b γ δ a ^ (k - 1)) / total b γ δ α (fun _ ↦ 1)

/-- The growth-phase reproduction number: mean infections made by a typical infected person. -/
def rStar (β γ δ p α : ℝ) : ℝ := β * ∫ a in Ioi 0, survive (β * p) γ δ α a

/-- `α` is the growth rate: components create new components at rate `β(1-p)` per infective. -/
def IsGrowthRate (β γ δ p α : ℝ) : Prop :=
  -disc (β * p) γ δ < α ∧
    β * (1 - p) * ∫ t in Ioi 0, exp (-α * t) * meanSize (β * p) γ δ t = 1

/-- Laplace transform of the mean size. -/
def lap (b γ δ α : ℝ) : ℝ := ∫ t in Ioi 0, exp (-α * t) * slope b γ δ t 1

/-- numerator of `survive` in closed form -/
def num (b γ δ α a : ℝ) : ℝ :=
  hC b γ δ a * (1 + b * ∫ t in Ioi 0,
    exp (-α * t) * (gC b γ δ a * slope b γ δ t (gC b γ δ a)))

lemma measurable_rr (b γ δ : ℝ) : Measurable (rr b γ δ) := by unfold rr dn; fun_prop

lemma measurable_amp (b γ δ : ℝ) : Measurable (amp b γ δ) := by unfold amp dn; fun_prop

lemma measurable_gC (b γ δ : ℝ) : Measurable (gC b γ δ) := by unfold gC den1 dn; fun_prop

lemma measurable_hC (b γ δ : ℝ) : Measurable (hC b γ δ) := by unfold hC den1 dn; fun_prop

lemma measurable_slope (b γ δ : ℝ) : Measurable fun q : ℝ × ℝ ↦ slope b γ δ q.1 q.2 := by
  have h1 := measurable_rr b γ δ
  have h2 := measurable_amp b γ δ
  unfold slope; fun_prop

lemma measurable_slope' (b γ δ z : ℝ) : Measurable fun t ↦ slope b γ δ t z := by
  have h1 := measurable_rr b γ δ
  have h2 := measurable_amp b γ δ
  unfold slope; fun_prop

/-- Strict comparison of integrals over the half-line. -/
lemma integral_lt_of_lt {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (h : ∀ t, 0 < t → f t < g t) : ∫ t in Ioi 0, f t < ∫ t in Ioi 0, g t := by
  rw [← sub_pos, ← integral_sub hg hf]
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun t ↦ g t - f t) ∩ Ioi 0 = Ioi 0 := by
      apply inter_eq_right.2
      intro t ht
      exact (sub_pos.2 (h t ht)).ne'
    rw [this]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (sub_pos.2 (h t ht)).le
  · exact hg.sub hf

variable {b γ δ t α x y a : ℝ}

section facts

variable (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hδ : 0 < δ)
include hb hγ hδ

lemma integrable_slope (hα : -disc b γ δ < α) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    IntegrableOn (fun t ↦ exp (-α * t) * slope b γ δ t z) (Ioi 0) := by
  have h1 : IntegrableOn (fun t ↦ exp (-(α + disc b γ δ) * t) * (1 / (1 - rinf b γ δ) ^ 2))
      (Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by linarith)).mul_const _
  refine h1.mono' ?_ ?_
  · exact ((by fun_prop : Measurable fun t : ℝ ↦ exp (-α * t)).mul
      (measurable_slope' b γ δ z)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (slope_pos hb hγ hδ ht' hz hz1).le)]
    calc _ ≤ exp (-α * t) * (exp (-disc b γ δ * t) / (1 - rinf b γ δ) ^ 2) := by
          gcongr; exact slope_le hb hγ hδ ht' hz hz1
      _ = _ := by
          rw [show -(α + disc b γ δ) * t = -α * t + -disc b γ δ * t by ring, exp_add]; ring

lemma lap_pos (hα : -disc b γ δ < α) : 0 < lap b γ δ α := by
  have := integral_lt_of_lt (f := fun _ ↦ 0) (integrableOn_zero)
    (integrable_slope hb hγ hδ hα zero_le_one le_rfl)
    fun t ht ↦ mul_pos (exp_pos _) (slope_pos hb hγ hδ ht.le zero_le_one le_rfl)
  simpa [lap] using this

lemma lap_strictAnti (hx : -disc b γ δ < x) (hxy : x < y) : lap b γ δ y < lap b γ δ x := by
  apply integral_lt_of_lt (integrable_slope hb hγ hδ (hx.trans hxy) zero_le_one le_rfl)
    (integrable_slope hb hγ hδ hx zero_le_one le_rfl)
  intro t ht
  have := slope_pos hb hγ hδ ht.le zero_le_one le_rfl
  gcongr

lemma total_one : total b γ δ α (fun _ ↦ 1) = 1 + b * lap b γ δ α := by
  unfold total lap
  congr 2
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have h := (hasSum_mul_pow hb hγ hδ (le_of_lt ht) zero_le_one le_rfl).tsum_eq
  simp only [one_pow, one_mul] at h
  simp only [h]

lemma total_num (ha : 0 ≤ a) :
    total b γ δ α (fun k ↦ surv b γ δ a * noDiag b γ δ a ^ (k - 1)) = num b γ δ α a := by
  unfold total num
  rw [surv_eq hb hγ hδ ha, noDiag_eq hb hγ hδ ha]
  have : ∫ t in Ioi 0, exp (-α * t) * ∑' k : ℕ,
      k * prob b γ δ k t * (hC b γ δ a * gC b γ δ a ^ (k + 1 - 1))
      = ∫ t in Ioi 0, hC b γ δ a *
        (exp (-α * t) * (gC b γ δ a * slope b γ δ t (gC b γ δ a))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have h := ((hasSum_mul_pow hb hγ hδ (le_of_lt ht) (gC_nonneg hb hγ hδ ha)
      (gC_le_one hb hγ hδ ha)).mul_left (hC b γ δ a)).tsum_eq
    simp only [Nat.add_sub_cancel]
    rw [show (fun k : ℕ ↦ k * prob b γ δ k t * (hC b γ δ a * gC b γ δ a ^ k))
      = fun k : ℕ ↦ hC b γ δ a * (k * prob b γ δ k t * gC b γ δ a ^ k) from by funext k; ring, h]
    ring
  rw [this, integral_const_mul]
  simp; ring

lemma survive_eq (ha : 0 ≤ a) :
    survive b γ δ α a = num b γ δ α a / (1 + b * lap b γ δ α) := by
  rw [survive, total_num hb hγ hδ ha, total_one hb hγ hδ]

/-- The renewal identity `m(τ) = h(τ) + b ∫₀^τ ...`. -/
lemma renewal {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫⁻ t in Ioc 0 τ, ENNReal.ofReal
      (b * (gC b γ δ (τ - t) * slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t)))
      = ENNReal.ofReal (slope b γ δ τ 1 - hC b γ δ τ) := by
  have hn : ∀ t ∈ Icc 0 τ, 0 ≤
      b * (gC b γ δ (τ - t) * slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t)) := by
    intro t ht
    have hs : 0 ≤ τ - t := sub_nonneg.2 ht.2
    have h1 := gC_nonneg hb hγ hδ hs
    have h2 := slope_pos hb hγ hδ ht.1 h1 (gC_le_one hb hγ hδ hs)
    have h3 := hC_pos hb hγ hδ hs
    positivity
  have hd : ∀ t ∈ uIcc 0 τ, HasDerivAt
      (fun t ↦ slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))
      (b * (gC b γ δ (τ - t) * slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))) t := by
    intro t ht
    rw [uIcc_of_le hτ] at ht
    exact hasDerivAt_renewal hb hγ hδ ht.1 ht.2
  have hint : IntegrableOn (fun t ↦
      b * (gC b γ δ (τ - t) * slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))) (Ioc 0 τ) := by
    apply intervalIntegral.integrableOn_deriv_of_nonneg
      (g := fun t ↦ slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))
    · intro t ht; exact (hd t (by rwa [uIcc_of_le hτ])).continuousAt.continuousWithinAt
    · intro t ht; exact hd t (by rw [uIcc_of_le hτ]; exact Ioo_subset_Icc_self ht)
    · intro t ht; exact hn t (Ioo_subset_Icc_self ht)
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · congr 1
    rw [← intervalIntegral.integral_of_le hτ,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ).2 hint)]
    simp [gC_zero hb hγ hδ, hC_zero hb hγ hδ, slope_zero hb hγ hδ]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hn t (Ioc_subset_Icc_self ht)

/-- The kernel: a member infected at time `t`, still infectious a time `a` later. -/
def ker (b γ δ x t a : ℝ) : ℝ :=
  exp (-x * (t + a)) * (b * (gC b γ δ a * slope b γ δ t (gC b γ δ a) * hC b γ δ a))

omit hb hγ hδ in
lemma measurable_ker : Measurable fun q : ℝ × ℝ ↦ ker b γ δ x q.1 q.2 := by
  have h1 := measurable_gC b γ δ
  have h2 := measurable_hC b γ δ
  have h3 := (measurable_slope b γ δ).comp
    (measurable_fst.prodMk (h1.comp measurable_snd) : Measurable fun q : ℝ × ℝ ↦
      (q.1, gC b γ δ q.2))
  simp only [Function.comp_def] at h3
  unfold ker; fun_prop

/-- Change of variables `τ = t + a`. -/
lemma lintegral_ker :
    ∫⁻ a in Ioi 0, ∫⁻ t in Ioi 0, ENNReal.ofReal (ker b γ δ x t a)
      = ∫⁻ τ in Ioi 0, ENNReal.ofReal (exp (-x * τ) * (slope b γ δ τ 1 - hC b γ δ τ)) := by
  have hm : Measurable fun q : ℝ × ℝ ↦ ENNReal.ofReal (ker b γ δ x q.1 q.2) :=
    measurable_ker.ennreal_ofReal
  have hF : Measurable fun q : ℝ × ℝ ↦
      (Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal (ker b γ δ x q.1 a)) (q.2 - q.1) := by
    have h1 : Measurable fun q : ℝ × ℝ ↦
        ({q : ℝ × ℝ | 0 < q.2}).indicator (fun q ↦ ENNReal.ofReal (ker b γ δ x q.1 q.2)) q :=
      hm.indicator (measurableSet_lt measurable_const measurable_snd)
    exact h1.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  calc ∫⁻ a in Ioi 0, ∫⁻ t in Ioi 0, ENNReal.ofReal (ker b γ δ x t a)
      = ∫⁻ t in Ioi 0, ∫⁻ a in Ioi 0, ENNReal.ofReal (ker b γ δ x t a) :=
        lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ = ∫⁻ t in Ioi 0, ∫⁻ τ,
          (Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal (ker b γ δ x t a)) (τ - t) := by
        congr 1; funext t
        rw [lintegral_sub_right_eq_self
          (fun a ↦ (Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal (ker b γ δ x t a)) a),
          lintegral_indicator measurableSet_Ioi]
    _ = ∫⁻ τ, ∫⁻ t in Ioi 0,
          (Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal (ker b γ δ x t a)) (τ - t) :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ τ, (Ioi (0 : ℝ)).indicator
          (fun τ ↦ ENNReal.ofReal (exp (-x * τ) * (slope b γ δ τ 1 - hC b γ δ τ))) τ := by
        congr 1; funext τ
        rcases le_or_gt τ 0 with hτ | hτ
        · rw [indicator_of_notMem (by simpa using hτ)]
          rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioi, lintegral_zero]
          intro t ht
          have ht' : 0 < t := ht
          exact indicator_of_notMem (by simp; linarith) _
        · rw [indicator_of_mem hτ, ENNReal.ofReal_mul (exp_pos _).le, ← renewal hb hγ hδ hτ.le,
            ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
          apply lintegral_congr_ae
          have h0 : ∀ᵐ t : ℝ, t ≠ τ := by simp [ae_iff]
          filter_upwards [h0] with t htτ
          by_cases h1 : 0 < t
          · by_cases h2 : t < τ
            · have h3 : t ∈ Ioc 0 τ := ⟨h1, h2.le⟩
              have h4 : t ∈ Ioi (0 : ℝ) := h1
              have h5 : τ - t ∈ Ioi (0 : ℝ) := sub_pos.2 h2
              rw [indicator_of_mem h3, indicator_of_mem h4, indicator_of_mem h5,
                ← ENNReal.ofReal_mul (exp_pos _).le]
              unfold ker
              congr 3
              ring_nf
            · have h3 : t ∉ Ioc 0 τ := fun h ↦ h2 (lt_of_le_of_ne h.2 htτ)
              have h4 : t ∈ Ioi (0 : ℝ) := h1
              have h5 : τ - t ∉ Ioi (0 : ℝ) := by simp; linarith
              rw [indicator_of_notMem h3, indicator_of_mem h4, indicator_of_notMem h5]
          · have h3 : t ∉ Ioc 0 τ := fun h ↦ h1 h.1
            have h4 : t ∉ Ioi (0 : ℝ) := h1
            rw [indicator_of_notMem h3, indicator_of_notMem h4]
    _ = _ := lintegral_indicator measurableSet_Ioi _

omit hb hγ hδ in
lemma measurable_num : StronglyMeasurable (num b γ δ x) := by
  have h1 := measurable_gC b γ δ
  have h2 := measurable_hC b γ δ
  have h3 := (measurable_slope b γ δ).comp
    (measurable_snd.prodMk (h1.comp measurable_fst) : Measurable fun q : ℝ × ℝ ↦
      (q.2, gC b γ δ q.1))
  simp only [Function.comp_def] at h3
  have h4 : Measurable fun q : ℝ × ℝ ↦
      exp (-x * q.2) * (gC b γ δ q.1 * slope b γ δ q.2 (gC b γ δ q.1)) := by fun_prop
  exact h2.stronglyMeasurable.mul (stronglyMeasurable_const.add
    ((h4.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi 0))).const_mul b))

lemma num_pos (ha : 0 ≤ a) : 0 < num b γ δ x a := by
  have h1 := hC_pos hb hγ hδ ha
  have hg := gC_nonneg hb hγ hδ ha
  have hg1 := gC_le_one hb hγ hδ ha
  have : 0 ≤ ∫ t in Ioi 0, exp (-x * t) * (gC b γ δ a * slope b γ δ t (gC b γ δ a)) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have := slope_pos hb hγ hδ (le_of_lt ht) hg hg1
      positivity
  unfold num; positivity

/-- **The Laplace identity**: discounting twice gives the mean size. -/
lemma laplace_num (hx : -disc b γ δ < x) :
    IntegrableOn (fun a ↦ exp (-x * a) * num b γ δ x a) (Ioi 0) ∧
      ∫ a in Ioi 0, exp (-x * a) * num b γ δ x a = lap b γ δ x := by
  have hmeas : Measurable fun a ↦ exp (-x * a) * num b γ δ x a :=
    (by fun_prop : Measurable fun a : ℝ ↦ exp (-x * a)).mul measurable_num.measurable
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun a ↦ exp (-x * a) * num b γ δ x a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact mul_nonneg (exp_pos _).le (num_pos hb hγ hδ (le_of_lt ha)).le
  have key : ∫⁻ a in Ioi 0, ENNReal.ofReal (exp (-x * a) * num b γ δ x a)
      = ENNReal.ofReal (lap b γ δ x) := by
    have h1 : ∀ a ∈ Ioi (0 : ℝ), ENNReal.ofReal (exp (-x * a) * num b γ δ x a)
        = ENNReal.ofReal (exp (-x * a) * hC b γ δ a)
          + ∫⁻ t in Ioi 0, ENNReal.ofReal (ker b γ δ x t a) := by
      intro a ha
      have ha' : 0 ≤ a := le_of_lt ha
      have hg := gC_nonneg hb hγ hδ ha'
      have hg1 := gC_le_one hb hγ hδ ha'
      have hh := hC_pos hb hγ hδ ha'
      have hk : ∀ t, ker b γ δ x t a = (exp (-x * a) * b * hC b γ δ a * gC b γ δ a) *
          (exp (-x * t) * slope b γ δ t (gC b γ δ a)) := by
        intro t; unfold ker; rw [mul_add, exp_add]; ring
      have hki : IntegrableOn (fun t ↦ ker b γ δ x t a) (Ioi 0) := by
        simp_rw [hk]; exact (integrable_slope hb hγ hδ hx hg hg1).const_mul _
      have hkn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ ker b γ δ x t a := by
        intro t ht
        have := slope_pos hb hγ hδ (le_of_lt ht) hg hg1
        unfold ker; positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hki
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hkn t ht),
        ← ENNReal.ofReal_add (by positivity) (setIntegral_nonneg measurableSet_Ioi hkn)]
      congr 1
      simp_rw [hk]
      rw [integral_const_mul]
      unfold num
      rw [show (fun t ↦ exp (-x * t) * (gC b γ δ a * slope b γ δ t (gC b γ δ a)))
        = fun t ↦ gC b γ δ a * (exp (-x * t) * slope b γ δ t (gC b γ δ a)) from by
          funext t; ring, integral_const_mul]
      ring
    have hmh : Measurable fun a ↦ ENNReal.ofReal (exp (-x * a) * hC b γ δ a) :=
      ((by fun_prop : Measurable fun a : ℝ ↦ exp (-x * a)).mul
        (measurable_hC b γ δ)).ennreal_ofReal
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_add_left hmh,
      lintegral_ker hb hγ hδ, ← lintegral_add_left hmh]
    rw [lap, ofReal_integral_eq_lintegral_ofReal
      (integrable_slope hb hγ hδ hx zero_le_one le_rfl)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using
        mul_nonneg (exp_pos _).le (slope_pos hb hγ hδ (le_of_lt ht) zero_le_one le_rfl).le)]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro τ hτ
    have hτ' : 0 ≤ τ := le_of_lt hτ
    have h2 : 0 ≤ slope b γ δ τ 1 - hC b γ δ τ := by
      have hd := fun t (ht : t ∈ Icc 0 τ) ↦ hasDerivAt_renewal hb hγ hδ ht.1 ht.2
      have hmono : MonotoneOn (fun t ↦ slope b γ δ t (gC b γ δ (τ - t)) * hC b γ δ (τ - t))
          (Icc 0 τ) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
          (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hd t (interior_subset ht)).hasDerivWithinAt)
        intro t ht
        have ht := interior_subset ht
        have hs : 0 ≤ τ - t := sub_nonneg.2 ht.2
        have h1 := gC_nonneg hb hγ hδ hs
        have h2 := slope_pos hb hγ hδ ht.1 h1 (gC_le_one hb hγ hδ hs)
        have h3 := hC_pos hb hγ hδ hs
        positivity
      have := hmono (left_mem_Icc.2 hτ') (right_mem_Icc.2 hτ') hτ'
      simp only [sub_zero, sub_self, slope_zero hb hγ hδ, gC_zero hb hγ hδ, hC_zero hb hγ hδ,
        one_mul, mul_one] at this
      linarith
    have h3 := hC_pos hb hγ hδ hτ'
    simp only
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  constructor
  · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, key]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas.aestronglyMeasurable, key,
      ENNReal.toReal_ofReal (lap_pos hb hγ hδ hx).le]

end facts

end

end TestTrace
