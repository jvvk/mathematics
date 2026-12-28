import LeanProofs.TestTrace.Compare
import LeanProofs.TestTrace.Moments
import LeanProofs.TestTrace.Order

/-!
# The growth-phase average falls with tracing, up to the critical tracing probability
-/

open Real MeasureTheory Set Filter Topology

namespace TestTrace

noncomputable section

variable {b₁ b₂ γ δ α : ℝ}

/-- `b + 1/M(b,α)` is nondecreasing in `b` for `α ≥ 0`. -/
lemma phi_mono (hb₁ : 0 ≤ b₁) (hbb : b₁ ≤ b₂) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hα : 0 ≤ α) :
    b₁ + 1 / lap b₁ γ δ α ≤ b₂ + 1 / lap b₂ γ δ α := by
  have hb₂ := hb₁.trans hbb
  have a1 : -disc b₁ γ δ < α := by linarith [disc_pos hb₁ hγ hδ]
  have a2 : -disc b₂ γ δ < α := by linarith [disc_pos hb₂ hγ hδ]
  have m1 := lap_pos hb₁ hγ hδ a1
  have m2 := lap_pos hb₂ hγ hδ a2
  have i1 := moment_identity hb₁ hγ hδ a1
  have i2 := moment_identity hb₂ hγ hδ a2
  have e : ∀ b, 0 < lap b γ δ α → 1 + (b - γ - α) * lap b γ δ α = δ * mom b γ δ α →
      b + 1 / lap b γ δ α = α + γ + δ * (mom b γ δ α / lap b γ δ α) := by
    intro b hm h
    field_simp
    linarith
  have key : mom b₁ γ δ α / lap b₁ γ δ α ≤ mom b₂ γ δ α / lap b₂ γ δ α := by
    rw [div_le_div_iff₀ m1 m2]
    rcases hb₁.eq_or_lt with rfl | hb₁'
    · -- without reportable infections every component is a singleton
      have h1 : mom 0 γ δ α = lap 0 γ δ α := by
        have h0 : ∀ t, rr 0 γ δ t = 0 := fun t ↦ by simp [rr]
        unfold mom lap
        congr 1; funext t
        simp [sq, slope, h0]
      rw [h1]
      have := lap_le_mom hb₂ hγ hδ a2
      nlinarith
    · have hn : ∀ {b}, 0 ≤ b → ∀ k, ‖wt b γ δ α k‖ = wt b γ δ α k := fun hb k ↦
        norm_of_nonneg (wt_nonneg hb hγ hδ k)
      have hn' : ∀ {b}, 0 ≤ b → ∀ k : ℕ, ‖(-(k : ℝ)) * wt b γ δ α k‖ = k * wt b γ δ α k :=
        fun hb k ↦ by
          rw [norm_mul, norm_neg, hn hb, norm_of_nonneg (Nat.cast_nonneg k)]
      have h := chebyshev (f := fun k ↦ -(k : ℝ)) (u := wt b₁ γ δ α) (v := wt b₂ γ δ α)
        (fun i j hij ↦ neg_le_neg (by exact_mod_cast hij))
        (by simp_rw [hn hb₁]; exact (hasSum_wt hb₁ hγ hδ a1).summable)
        (by simp_rw [hn hb₂]; exact (hasSum_wt hb₂ hγ hδ a2).summable)
        (by simp_rw [hn' hb₁]; exact (hasSum_mom hb₁ hγ hδ a1).summable)
        (by simp_rw [hn' hb₂]; exact (hasSum_mom hb₂ hγ hδ a2).summable)
        (fun i j hij ↦ wt_lr' hb₁' hbb hγ hδ hα le_rfl hij)
      simp only [neg_mul, tsum_neg] at h
      rw [(hasSum_wt hb₁ hγ hδ a1).tsum_eq, (hasSum_wt hb₂ hγ hδ a2).tsum_eq,
        (hasSum_mom hb₁ hγ hδ a1).tsum_eq, (hasSum_mom hb₂ hγ hδ a2).tsum_eq] at h
      linarith
  rw [e b₁ m1 i1, e b₂ m2 i2]
  gcongr

variable {β p p₁ p₂ α₁ α₂ : ℝ}

lemma IsGrowthRate.eq (h : IsGrowthRate β γ δ p α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hp : 0 ≤ p) : β * p + 1 / lap (β * p) γ δ α = β := by
  have hb : 0 ≤ β * p := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [lap_eq_meanSize hb hγ hδ] at h2
  have := lap_pos hb hγ hδ h1
  field_simp
  linarith

/-- More tracing cannot speed up a growing epidemic. -/
lemma IsGrowthRate.anti (h₁ : IsGrowthRate β γ δ p₁ α₁) (h₂ : IsGrowthRate β γ δ p₂ α₂)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hα : 0 ≤ α₁) :
    α₂ ≤ α₁ := by
  have hb₁ : 0 ≤ β * p₁ := by positivity
  have hbb : β * p₁ ≤ β * p₂ := by gcongr
  have hb₂ := hb₁.trans hbb
  have e1 := h₁.eq hβ hγ hδ hp₁
  have e2 := h₂.eq hβ hγ hδ (hp₁.trans hp)
  by_contra hlt
  push Not at hlt
  have a2 : -disc (β * p₂) γ δ < α₁ := by linarith [disc_pos hb₂ hγ hδ]
  have h3 := phi_mono hb₁ hbb hγ hδ hα
  have h4 := lap_strictAnti hb₂ hγ hδ a2 hlt
  have h5 := one_div_lt_one_div_of_lt (lap_pos hb₂ hγ hδ (a2.trans hlt)) h4
  linarith

/-- `S(a) = h(a) ((1-p) + p E[g(a)^K])`. -/
lemma IsGrowthRate.survive_eq (h : IsGrowthRate β γ δ p α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hp : 0 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    survive (β * p) γ δ α a = hC (β * p) γ δ a *
      ((1 - p) + p * (gen (β * p) γ δ α (gC (β * p) γ δ a) / lap (β * p) γ δ α)) := by
  have hb : 0 ≤ β * p := by positivity
  have e := h.eq hβ hγ hδ hp
  have hM := lap_pos hb hγ hδ h.1
  have e2 : 1 + β * p * lap (β * p) γ δ α = β * lap (β * p) γ δ α := by
    field_simp at e; linarith
  rw [TestTrace.survive_eq hb hγ hδ ha, e2]
  change hC (β * p) γ δ a * (1 + β * p * gen (β * p) γ δ α (gC (β * p) γ δ a)) / _ = _
  have e3 : (1 - p) * (β * lap (β * p) γ δ α) = 1 := by linarith
  field_simp
  linear_combination (-hC (β * p) γ δ a) * e3

lemma gen_lt (hb : 0 ≤ b₁) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hα : -disc b₁ γ δ < α) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z < 1) : gen b₁ γ δ α z < lap b₁ γ δ α := by
  have h1 := hasSum_gen hb hγ hδ hα hz hz1.le
  have h2 := hasSum_wt hb hγ hδ hα
  have hrlt := rinf_lt_one hb hγ hδ
  apply integral_lt_of_lt
  · refine ((integrable_slope hb hγ hδ hα hz hz1.le).const_mul z).congr (.of_forall fun t ↦ ?_)
    ring
  · exact integrable_slope hb hγ hδ hα zero_le_one le_rfl
  intro t ht
  have h3 := slope_pos hb hγ hδ ht.le hz hz1.le
  have h4 : slope b₁ γ δ t z ≤ slope b₁ γ δ t 1 := by
    have a1 := one_sub_rr_mul_pos hb hγ hδ ht.le zero_le_one le_rfl
    have a2 := rr_nonneg hb hγ hδ ht.le
    have a3 := (amp_pos hb hγ hδ ht.le).le
    unfold slope
    gcongr
    · apply pow_pos; linarith
    · linarith
  gcongr
  nlinarith

/-- **Main theorem, pointwise.** For two tracing probabilities at which the epidemic does not
decline in the first, more tracing makes a typical case less likely to be still infectious at
every age. -/
theorem survive_strictAnti (h₁ : IsGrowthRate β γ δ p₁ α₁) (h₂ : IsGrowthRate β γ δ p₂ α₂)
    (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp₁ : 0 ≤ p₁) (hp : p₁ < p₂) (hp₂ : p₂ < 1)
    (hα : 0 ≤ α₂) {a : ℝ} (ha : 0 < a) (hα₁ : 0 ≤ α₁) :
    survive (β * p₂) γ δ α₂ a < survive (β * p₁) γ δ α₁ a := by
  have hαα := h₁.anti h₂ hβ hγ hδ hp₁ hp.le hα₁
  have hb₁ : 0 ≤ β * p₁ := by positivity
  have hbb : β * p₁ ≤ β * p₂ := by gcongr
  have hb₂ := hb₁.trans hbb
  have hp₂0 : 0 < p₂ := hp₁.trans_lt hp
  rw [h₁.survive_eq hβ hγ hδ hp₁ ha.le, h₂.survive_eq hβ hγ hδ hp₂0.le ha.le]
  have g1 := gC_nonneg hb₁ hγ hδ ha.le
  have g1' := gC_lt_one hb₁ hγ hδ ha
  have g2 := gC_nonneg hb₂ hγ hδ ha.le
  have g2' := gC_lt_one hb₂ hγ hδ ha
  have gg := gC_anti hb₁ hbb hγ hδ ha.le
  have hh := hC_anti hb₁ hbb hγ hδ ha.le
  have h2p := hC_pos hb₂ hγ hδ ha.le
  have m1 := lap_pos hb₁ hγ hδ h₁.1
  have m2 := lap_pos hb₂ hγ hδ h₂.1
  have l2 : gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a) / lap (β * p₂) γ δ α₂ < 1 :=
    (div_lt_one m2).2 (gen_lt hb₂ hγ hδ h₂.1 g2 g2')
  have n2 : 0 ≤ gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a) / lap (β * p₂) γ δ α₂ := by
    apply div_nonneg _ m2.le
    exact (hasSum_gen hb₂ hγ hδ h₂.1 g2 g2'.le).nonneg fun k ↦
      mul_nonneg (pow_nonneg g2 k) (wt_nonneg hb₂ hγ hδ k)
  have hbr : (1 - p₂) + p₂ * (gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a) / lap (β * p₂) γ δ α₂)
      < (1 - p₁) + p₁ * (gen (β * p₁) γ δ α₁ (gC (β * p₁) γ δ a) / lap (β * p₁) γ δ α₁) := by
    rcases hp₁.eq_or_lt with rfl | hp₁0
    · nlinarith
    · have hb₁' : 0 < β * p₁ := by positivity
      have hcmp : gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a) / lap (β * p₂) γ δ α₂
          ≤ gen (β * p₁) γ δ α₁ (gC (β * p₁) γ δ a) / lap (β * p₁) γ δ α₁ := by
        have s1 : gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a)
            ≤ gen (β * p₂) γ δ α₂ (gC (β * p₁) γ δ a) := by
          refine hasSum_le (fun k ↦ ?_) (hasSum_gen hb₂ hγ hδ h₂.1 g2 g2'.le)
            (hasSum_gen hb₂ hγ hδ h₂.1 g1 g1'.le)
          have := wt_nonneg hb₂ hγ hδ (α := α₂) k
          gcongr
        refine (div_le_div_of_nonneg_right s1 m2.le).trans ?_
        rw [div_le_div_iff₀ m2 m1]
        have hn : ∀ {b α}, 0 ≤ b → ∀ k, ‖wt b γ δ α k‖ = wt b γ δ α k := fun hb k ↦
          norm_of_nonneg (wt_nonneg hb hγ hδ k)
        have hn' : ∀ {b α}, 0 ≤ b → ∀ k : ℕ, ‖gC (β * p₁) γ δ a ^ k * wt b γ δ α k‖
            = gC (β * p₁) γ δ a ^ k * wt b γ δ α k := fun hb k ↦
          norm_of_nonneg (mul_nonneg (pow_nonneg g1 k) (wt_nonneg hb hγ hδ k))
        have h := chebyshev (f := fun k ↦ gC (β * p₁) γ δ a ^ k)
          (u := wt (β * p₁) γ δ α₁) (v := wt (β * p₂) γ δ α₂)
          (fun i j hij ↦ pow_le_pow_of_le_one g1 g1'.le hij)
          (by simp_rw [hn hb₁]; exact (hasSum_wt hb₁ hγ hδ h₁.1).summable)
          (by simp_rw [hn hb₂]; exact (hasSum_wt hb₂ hγ hδ h₂.1).summable)
          (by simp_rw [hn' hb₁]; exact (hasSum_gen hb₁ hγ hδ h₁.1 g1 g1'.le).summable)
          (by simp_rw [hn' hb₂]; exact (hasSum_gen hb₂ hγ hδ h₂.1 g1 g1'.le).summable)
          (fun i j hij ↦ wt_lr' hb₁' hbb hγ hδ hα hαα hij)
        rwa [(hasSum_wt hb₁ hγ hδ h₁.1).tsum_eq, (hasSum_wt hb₂ hγ hδ h₂.1).tsum_eq,
          (hasSum_gen hb₁ hγ hδ h₁.1 g1 g1'.le).tsum_eq,
          (hasSum_gen hb₂ hγ hδ h₂.1 g1 g1'.le).tsum_eq] at h
      nlinarith
  have hpos : 0 ≤ (1 - p₂)
      + p₂ * (gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a) / lap (β * p₂) γ δ α₂) := by
    have := sub_pos.2 hp₂
    positivity
  calc _ ≤ hC (β * p₁) γ δ a * ((1 - p₂)
        + p₂ * (gen (β * p₂) γ δ α₂ (gC (β * p₂) γ δ a) / lap (β * p₂) γ δ α₂)) := by gcongr
    _ < _ := by
        have := hC_pos hb₁ hγ hδ ha.le
        gcongr

lemma pCrit_lt_one (hγ : 0 ≤ γ) (hδ : 0 < δ) (h : γ + δ < β) : pCrit β γ δ < 1 := by
  rw [pCrit, div_lt_one (by linarith)]; linarith

/-- The epidemic does not decline exactly when `p ≤ p_c`. -/
theorem IsGrowthRate.nonneg_iff (h : IsGrowthRate β γ δ p α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hβ : γ + δ < β) (hp : 0 ≤ p) (hp1 : p < 1) : 0 ≤ α ↔ p ≤ pCrit β γ δ := by
  have hβ0 : 0 < β := by linarith
  have hs := h.sign hβ0 hγ hδ hp hp1
  have hc := rInd_pCrit hγ hδ hβ.le
  have hc0 : 0 ≤ pCrit β γ δ := div_nonneg (by linarith) (by linarith)
  have hanti := rInd_strictAnti_p (γ := γ) (δ := δ) hβ0 hγ hδ
  have h1 : 0 ≤ α ↔ 1 ≤ rInd β γ δ p := by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hs.1, eq_comm, hs.2, eq_comm (a := (1 : ℝ))]
  rw [h1, ← hc]
  exact hanti.le_iff_ge hc0 hp

/-- **Main theorem.** Let `β > γ + δ`. On `[0, p_c]` the growth rate, the probability that a typical
case is still infectious at age `a`, and the growth-phase reproduction number all decrease strictly
in the tracing probability. -/
theorem growth_phase_strictAnti (hγ : 0 ≤ γ) (hδ : 0 < δ) (hβ : γ + δ < β) (hp₁ : 0 ≤ p₁)
    (hp : p₁ < p₂) (hp₂ : p₂ ≤ pCrit β γ δ) (h₁ : IsGrowthRate β γ δ p₁ α₁)
    (h₂ : IsGrowthRate β γ δ p₂ α₂) :
    α₂ < α₁ ∧ (∀ a, 0 < a → survive (β * p₂) γ δ α₂ a < survive (β * p₁) γ δ α₁ a) ∧
      rStar β γ δ p₂ α₂ < rStar β γ δ p₁ α₁ := by
  have hβ0 : 0 < β := by linarith
  have hc1 := pCrit_lt_one hγ hδ hβ
  have hp₂1 : p₂ < 1 := by linarith
  have hp₂0 : 0 ≤ p₂ := hp₁.trans hp.le
  have hα₁ := (h₁.nonneg_iff hγ hδ hβ hp₁ (by linarith)).2 (by linarith)
  have hα₂ := (h₂.nonneg_iff hγ hδ hβ hp₂0 hp₂1).2 hp₂
  have hS := fun a (ha : 0 < a) ↦
    survive_strictAnti h₁ h₂ hβ0 hγ hδ hp₁ hp hp₂1 hα₂ ha hα₁
  have hb₁ : 0 ≤ β * p₁ := by positivity
  have hb₂ : 0 ≤ β * p₂ := by positivity
  have i1 := integrable_survive hb₁ hγ hδ h₁.1
  have i2 := integrable_survive hb₂ hγ hδ h₂.1
  refine ⟨?_, hS, ?_⟩
  · refine lt_of_le_of_ne (h₁.anti h₂ hβ0 hγ hδ hp₁ hp.le hα₁) ?_
    rintro rfl
    have e1 := h₁.eulerLotka hβ0 hγ hδ hp₁
    have e2 := h₂.eulerLotka hβ0 hγ hδ hp₂0
    have hj : ∀ {b}, 0 ≤ b → IntegrableOn (survive b γ δ α₂) (Ioi 0) →
        IntegrableOn (fun a ↦ exp (-α₂ * a) * survive b γ δ α₂ a) (Ioi 0) := by
      intro b hb hi
      refine hi.bdd_mul (c := 1) (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
      have ha : 0 < a := ha
      rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]
      nlinarith
    have := integral_lt_of_lt (hj hb₂ i2) (hj hb₁ i1) fun a ha ↦
      mul_lt_mul_of_pos_left (hS a ha) (exp_pos _)
    have := mul_lt_mul_of_pos_left this hβ0
    linarith
  · unfold rStar
    gcongr
    exact integral_lt_of_lt i2 i1 hS

/-- Beyond the critical tracing probability the growth-phase number is below one. -/
theorem rStar_lt_one (hγ : 0 ≤ γ) (hδ : 0 < δ) (hβ : γ + δ < β) (hp : pCrit β γ δ < p)
    (hp1 : p < 1) (h : IsGrowthRate β γ δ p α) : rStar β γ δ p α < 1 := by
  have hc0 : 0 < pCrit β γ δ := div_pos (by linarith) (by linarith)
  have hp0 : 0 < p := by linarith
  have hα : α < 0 := by
    by_contra hn
    exact hp.not_ge ((h.nonneg_iff hγ hδ hβ hp0.le hp1).1 (not_lt.1 hn))
  have := (h.compare (by linarith) hγ hδ hp0 hp1).2.2 hα
  linarith

/-- **The growth rate exists and is unique.** -/
theorem existsUnique_growthRate (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p)
    (hp1 : p < 1) : ∃! α, IsGrowthRate β γ δ p α := by
  have hb : 0 ≤ β * p := by positivity
  have hD := disc_pos hb hγ hδ
  have he : 0 < β * (1 - p) := mul_pos hβ (by linarith)
  have hiff : ∀ x, IsGrowthRate β γ δ p x ↔
      -disc (β * p) γ δ < x ∧ β * (1 - p) * lap (β * p) γ δ x = 1 := fun x ↦ by
    rw [IsGrowthRate, lap_eq_meanSize hb hγ hδ]
  simp_rw [hiff]
  set b := β * p
  set D := disc b γ δ
  set e := β * (1 - p)
  have hr := rinf_lt_one hb hγ hδ
  set C := 1 / (1 - rinf b γ δ) ^ 2
  have hC : 0 < C := by have := sub_pos.2 hr; positivity
  set c := 4 * D ^ 2 / (D + (b + γ + δ)) ^ 2
  have hsp := sum_pos' hb hγ hδ
  have hc : 0 < c := by positivity
  have hint : ∀ x, -D < x → ∫ t in Ioi 0, exp (-(x + D) * t) = 1 / (x + D) := by
    intro x hx
    have := integral_exp_mul_Ioi (a := -(x + D)) (by linarith) 0
    rw [this, mul_zero, exp_zero, neg_div_neg_eq]
  have hexp : ∀ x t, exp (-(x + D) * t) = exp (-x * t) * exp (-D * t) := fun x t ↦ by
    rw [← exp_add]; ring_nf
  have hup : ∀ x, -D < x → lap b γ δ x ≤ C / (x + D) := by
    intro x hx
    have : lap b γ δ x ≤ ∫ t in Ioi 0, exp (-(x + D) * t) * C := by
      apply setIntegral_mono_on (integrable_slope hb hγ hδ hx zero_le_one le_rfl)
        ((exp_neg_integrableOn_Ioi 0 (by linarith)).mul_const _) measurableSet_Ioi
      intro t ht
      have := slope_le hb hγ hδ (le_of_lt ht) zero_le_one le_rfl
      calc _ ≤ exp (-x * t) * (exp (-D * t) / (1 - rinf b γ δ) ^ 2) := by gcongr
        _ = _ := by rw [hexp]; ring
    rw [integral_mul_const, hint x hx] at this
    rwa [one_div_mul_eq_div] at this
  have hlo : ∀ x, -D < x → c / (x + D) ≤ lap b γ δ x := by
    intro x hx
    have : ∫ t in Ioi 0, exp (-(x + D) * t) * c ≤ lap b γ δ x := by
      apply setIntegral_mono_on ((exp_neg_integrableOn_Ioi 0 (by linarith)).mul_const _)
        (integrable_slope hb hγ hδ hx zero_le_one le_rfl) measurableSet_Ioi
      intro t ht
      have ht' : 0 ≤ t := le_of_lt ht
      have h1 := dn_pos hb hγ hδ ht'
      have h2 : dn b γ δ t ≤ D + (b + γ + δ) := by
        have := disc_le hb hγ hδ
        have := (exp_mem hb hγ hδ ht').1
        unfold dn
        nlinarith
      have h3 := rr_nonneg hb hγ hδ ht'
      have h4 := rr_lt_one hb hγ hδ ht'
      have h5 : exp (-D * t) * c ≤ amp b γ δ t := by
        unfold amp
        have : exp (-D * t) * c = 4 * D ^ 2 * exp (-D * t) / (D + (b + γ + δ)) ^ 2 := by ring
        rw [this]
        gcongr
      have h6 : amp b γ δ t ≤ slope b γ δ t 1 := by
        unfold slope
        rw [mul_one]
        apply le_div_self (amp_pos hb hγ hδ ht').le (pow_pos (by linarith) 2)
        exact pow_le_one₀ (by linarith) (by linarith)
      rw [hexp, mul_assoc]
      gcongr
      exact h5.trans h6
    rw [integral_mul_const, hint x hx] at this
    rwa [one_div_mul_eq_div] at this
  have hcont : ∀ x, -D < x → ContinuousAt (lap b γ δ) x := by
    intro x hx
    set x₁ := (x - D) / 2 with hx₁
    have h1 : -D < x₁ := by rw [hx₁]; linarith
    have h2 : x₁ < x := by rw [hx₁]; linarith
    apply continuousAt_of_dominated (bound := fun t ↦ exp (-x₁ * t) * slope b γ δ t 1)
    · filter_upwards with y
      exact ((by fun_prop : Measurable fun t : ℝ ↦ exp (-y * t)).mul
        (measurable_slope' b γ δ 1)).aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds h2] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht : 0 < t := ht
      have hy : x₁ < y := hy
      have := slope_pos hb hγ hδ ht.le zero_le_one le_rfl
      rw [norm_of_nonneg (by positivity)]
      gcongr
    · exact integrable_slope hb hγ hδ h1 zero_le_one le_rfl
    · filter_upwards with t
      fun_prop
  -- bracket the root
  set lo := -D + e * c / 2 with hlo'
  set hi := -D + 2 * (e * C) with hhi'
  have l1 : -D < lo := by rw [hlo']; linarith [mul_pos he hc]
  have l2 : -D < hi := by rw [hhi']; linarith [mul_pos he hC]
  have v1 : 1 < e * lap b γ δ lo := by
    have h := mul_le_mul_of_nonneg_left (hlo lo l1) he.le
    have : e * (c / (lo + D)) = 2 := by
      rw [hlo', neg_add_eq_sub, sub_add_cancel]; field_simp
    linarith
  have v2 : e * lap b γ δ hi < 1 := by
    have h := mul_le_mul_of_nonneg_left (hup hi l2) he.le
    have : e * (C / (hi + D)) = 1 / 2 := by
      rw [hhi', neg_add_eq_sub, sub_add_cancel]; field_simp
    linarith
  have hlh : lo ≤ hi := by
    by_contra hn
    push Not at hn
    have := mul_lt_mul_of_pos_left (lap_strictAnti hb hγ hδ l2 hn) he
    linarith
  have hco : ContinuousOn (fun x ↦ e * lap b γ δ x) (Icc lo hi) := fun x hx ↦
    (continuousAt_const.mul (hcont x (l1.trans_le hx.1))).continuousWithinAt
  obtain ⟨x, hx, hx1⟩ := intermediate_value_Icc' hlh hco ⟨v2.le, v1.le⟩
  refine ⟨x, ⟨l1.trans_le hx.1, hx1⟩, ?_⟩
  rintro y ⟨hy, hy1⟩
  simp only at hx1
  rcases lt_trichotomy y x with h | h | h
  · have := mul_lt_mul_of_pos_left (lap_strictAnti hb hγ hδ hy h) he
    linarith
  · exact h
  · have := mul_lt_mul_of_pos_left (lap_strictAnti hb hγ hδ (l1.trans_le hx.1) h) he
    linarith

end

end TestTrace
