import LeanProofs.FourColours.RGroup
import LeanProofs.FourColours.LayerCake

/-!
# Lemma R, unit R5: the core (transfer, Kneser and the layer cake, return density)

Let `σ` be a finite measure on `ℚ̂` whose Fourier transform has real part `r`, with `0 ≤ r ≤ β`, the
subadditivity `r d₁ + r d₂ - β ≤ r (d₂ - d₁)`, and `β² ≤ σ{0}`. Then the lower `F_n`-density of `{r > 0}` is at
least `2β` (`lemmaR_core`), for `0 < β ≤ 1/2`, assuming only Kneser's theorem (`KneserOpen`).

* Atoms `Λ = {χ : σ{χ} > 0}` (countable); `F z = ∑_{a ∈ Λ} σ{a} Re e(z_a)` on `K` (unit R4) is continuous and
  even; `r = F ∘ ρ + Re σ̂_c` with `σ_c = σ|Λᶜ` atomless.
* Transfer (`FF_le`, `FF_nonneg`, `FF_sub`): one-variable Weyl plus Wiener. For subadditivity the function
  `H w = ∫ (F w + F z - β - F (z - w))⁺ dz` is continuous with `H (ρ d) ≤ |σ̂_c d|`, so `H ≡ 0`; no Weyl theorem on
  `K × K` is needed.
* `integral_FF`: `∫ F = σ{0}` (Weyl applied to `F`, no interchange of sum and integral).
* `density_ge`: Kneser on the open sublevel sets of `β - F` plus `layer_cake` give `Haar {F > 0} ≥ 2β`.
* `lemmaR_core`: return density, by a continuous minorant of `{F ≥ 2ε}` and continuity from below.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Classical Pointwise

namespace Erdos189Par.RCore

open RDual RHerglotz RWiener RGroup

set_option linter.unusedSectionVars false

/-! ### The only hypothesis: Kneser's theorem -/

/-- **Kneser's theorem** (Kneser 1956), for compact abelian groups with no proper open subgroup (equivalently,
connected): for nonempty open `U, V`, `μ(U + V) ≥ min(1, μ U + μ V)` for the Haar probability `μ`. -/
def KneserOpen : Prop :=
  ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure]
    [IsProbabilityMeasure μ],
    (∀ H : AddSubgroup G, IsOpen (H : Set G) → H = ⊤) →
    ∀ U V : Set G, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      min 1 (μ.real U + μ.real V) ≤ μ.real (U + V)

/-! ### Real Følner averages -/

/-- Real `F_n`-average. -/
noncomputable def avgR (n : ℕ) (f : ℚ → ℝ) : ℝ := (∑ j ∈ JF n, f (pt n j)) / (JF n).card

lemma avgR_mono (n : ℕ) {f g : ℚ → ℝ} (h : ∀ d, f d ≤ g d) : avgR n f ≤ avgR n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => h _) (card_JF_pos n).le

lemma avgR_add (n : ℕ) (f g : ℚ → ℝ) : avgR n (fun d => f d + g d) = avgR n f + avgR n g := by
  unfold avgR; rw [Finset.sum_add_distrib, add_div]

lemma avgR_sub (n : ℕ) (f g : ℚ → ℝ) : avgR n (fun d => f d - g d) = avgR n f - avgR n g := by
  unfold avgR; rw [Finset.sum_sub_distrib, sub_div]

lemma avgR_const (n : ℕ) (a : ℝ) : avgR n (fun _ => a) = a := by
  unfold avgR; rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ (card_JF_pos n).ne']

lemma avgR_smul (n : ℕ) (c : ℝ) (f : ℚ → ℝ) : avgR n (fun d => c * f d) = c * avgR n f := by
  unfold avgR; rw [← Finset.mul_sum, mul_div_assoc]

lemma re_avgF (n : ℕ) (f : ℚ → ℂ) : (avgF n f).re = avgR n fun d => (f d).re := by
  unfold avgF avgR; rw [Complex.div_natCast_re, Complex.re_sum]

lemma tendsto_avgR_of_avgF {f : ℚ → ℝ} {a : ℝ}
    (h : Tendsto (fun n => avgF n fun d => (f d : ℂ)) atTop (𝓝 (a : ℂ))) :
    Tendsto (fun n => avgR n f) atTop (𝓝 a) := by
  have := (Complex.continuous_re.tendsto _).comp h
  simp only [Function.comp_def, re_avgF, Complex.ofReal_re] at this
  exact this

lemma sq_avgR_le (n : ℕ) (u : ℚ → ℝ) : avgR n u ^ 2 ≤ avgR n fun d => u d ^ 2 := by
  have hc := card_JF_pos n
  unfold avgR
  rw [div_pow, div_le_div_iff₀ (by positivity) hc]
  have := sq_sum_le_card_mul_sum_sq (s := JF n) (f := fun j => u (pt n j))
  calc (∑ j ∈ JF n, u (pt n j)) ^ 2 * (JF n).card
      ≤ ((JF n).card * ∑ j ∈ JF n, u (pt n j) ^ 2) * (JF n).card := mul_le_mul_of_nonneg_right this hc.le
    _ = (∑ j ∈ JF n, u (pt n j) ^ 2) * ((JF n).card : ℝ) ^ 2 := by ring

/-- Mean square to mean (Cauchy–Schwarz). -/
lemma tendsto_avgR_of_sq {u : ℚ → ℝ} (hu : ∀ d, 0 ≤ u d)
    (h : Tendsto (fun n => avgR n fun d => u d ^ 2) atTop (𝓝 0)) : Tendsto (fun n => avgR n u) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => Real.sqrt (avgR n fun d => u d ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h
    rw [Real.sqrt_zero] at this; exact this
  refine squeeze_zero (fun n => ?_) (fun n => ?_) hs
  · exact div_nonneg (Finset.sum_nonneg fun j _ => hu _) (card_JF_pos n).le
  · exact (le_abs_self _).trans (Real.abs_le_sqrt (sq_avgR_le n u))

/-! ### Wiener with a shift -/

lemma ec_zero' : ec 0 = 1 := by unfold ec; rw [AddCircle.toCircle_zero]; rfl

lemma avg_shift_eq (n : ℕ) (η : QD) (s : ℚ) :
    (avgF n fun d => ec (η.1 (d + s))) = (avgF n fun d => ec (η.1 d)) * ec (η.1 s) := by
  unfold avgF
  simp only [eval_add, ec_add, ← Finset.sum_mul]
  ring

/-- **Wiener on `ℚ`, shifted.** -/
theorem wiener_shift {σ : Measure QD} [IsFiniteMeasure σ] (hσ : ∀ χ, σ {χ} = 0) (s : ℚ) :
    Tendsto (fun n => avgF n fun d => (((‖∫ χ, ec (χ.1 (d + s)) ∂σ‖ ^ 2 : ℝ)) : ℂ)) atTop (𝓝 0) := by
  have e : ∀ n, (avgF n fun d => (((‖∫ χ, ec (χ.1 (d + s)) ∂σ‖ ^ 2 : ℝ)) : ℂ)) =
      ∫ p, avgF n (fun d => ec ((p.1 - p.2).1 (d + s))) ∂(σ.prod σ) := by
    intro n
    unfold avgF
    simp_rw [sq_fourier]
    rw [integral_div]
    congr 1
    exact (integral_finsetSum _ fun j _ => integrable_ec_diff σ (pt n j + s)).symm
  simp_rw [e]
  refine tendsto_diag hσ (K := fun n η => avgF n fun d => ec (η.1 (d + s))) (fun n => ?_) (fun n η => ?_)
    (fun η => ?_)
  · simp_rw [avg_shift_eq]; exact (continuous_avg_ec n).mul (continuous_ec_eval s)
  · simp only [avg_shift_eq, norm_mul, norm_ec, mul_one]
    exact norm_avgF_le n fun d => (norm_ec _).le
  · simp_rw [avg_shift_eq]
    have h := (tendsto_avg_ec η).mul_const (ec (η.1 s))
    have hval : (if η = 0 then (1 : ℂ) else 0) * ec (η.1 s) = if η = 0 then 1 else 0 := by
      by_cases hη : η = 0
      · subst hη; rw [if_pos rfl, one_mul]; show ec 0 = 1; exact ec_zero'
      · simp [hη]
    rw [hval] at h
    exact h

/-! ### Weyl in real form, and the two transfer devices -/

section Devices

variable {ι : Type} [Countable ι] (ψ : ι → QD)

lemma rhoK_sub (x y : ℚ) : rhoK ψ (x - y) = rhoK ψ x - rhoK ψ y := Subtype.ext ((rho ψ).map_sub x y)

lemma weylR {g : KK ψ → ℝ} (hg : Continuous g) :
    Tendsto (fun n => avgR n fun d => g (rhoK ψ d)) atTop (𝓝 (∫ z, g z ∂haarK ψ)) := by
  apply tendsto_avgR_of_avgF
  have h := weyl ψ ⟨fun z => (g z : ℂ), Complex.continuous_ofReal.comp hg⟩
  unfold Weyl at h
  simp only [ContinuousMap.coe_mk] at h
  rw [integral_complex_ofReal] at h
  exact h

/-- Device A: a pointwise bound along `ρ`, up to terms of mean zero, bounds the Haar integral. -/
lemma integral_le_of_bound {g : KK ψ → ℝ} (hg : Continuous g) {a : ℝ} {v : ℚ → ℝ}
    (hb : ∀ d, g (rhoK ψ d) ≤ a + v d) (hv : Tendsto (fun n => avgR n v) atTop (𝓝 0)) :
    ∫ z, g z ∂haarK ψ ≤ a := by
  have e : ∀ n, avgR n (fun d => a + v d) = a + avgR n v := fun n => by
    rw [avgR_add n (fun _ => a) v, avgR_const]
  have h2 : Tendsto (fun n => avgR n fun d => a + v d) atTop (𝓝 (a + 0)) := by
    simp_rw [e]; exact tendsto_const_nhds.add hv
  rw [add_zero] at h2
  exact le_of_tendsto_of_tendsto' (weylR ψ hg) h2 fun n => avgR_mono n hb

/-- Device B: a continuous nonnegative function with integral `≤ 0` vanishes. -/
lemma eq_zero_of_integral {g : KK ψ → ℝ} (hg : Continuous g) (h0 : ∀ z, 0 ≤ g z)
    (hi : ∫ z, g z ∂haarK ψ ≤ 0) : ∀ z, g z = 0 := by
  have hint : Integrable g (haarK ψ) := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : ∫ z, g z ∂haarK ψ = 0 := le_antisymm hi (integral_nonneg h0)
  have hae := (integral_eq_zero_iff_of_nonneg h0 hint).mp hz
  have := (hg.ae_eq_iff_eq (haarK ψ) continuous_zero).mp hae
  exact fun z => congrFun this z

end Devices

/-! ### Atoms, the function `F`, and the decomposition `r = F ∘ ρ + Re σ̂_c` -/

section Core

variable (σ : Measure QD) [IsFiniteMeasure σ]

/-- The atoms of `σ`. -/
def atoms : Set QD := {χ | 0 < σ {χ}}

lemma countable_atoms : (atoms σ).Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion (μ := σ) (As := fun χ : QD => ({χ} : Set QD))
    (fun _ => measurableSet_singleton _) (fun _ _ h => Set.disjoint_singleton.mpr h)

instance : Countable (atoms σ) := (countable_atoms σ).to_subtype

/-- The atoms, as a family of characters. -/
def ψa : atoms σ → QD := Subtype.val

/-- The atomless part of `σ`. -/
noncomputable def sc : Measure QD := σ.restrict (atoms σ)ᶜ

instance : IsFiniteMeasure (sc σ) := by unfold sc; infer_instance

lemma sc_atomless (χ : QD) : sc σ {χ} = 0 := by
  unfold sc
  rw [Measure.restrict_apply (measurableSet_singleton χ)]
  by_cases h : χ ∈ atoms σ
  · have : {χ} ∩ (atoms σ)ᶜ = ∅ := by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, mem_empty_iff_false, iff_false, not_and,
        not_not]; rintro rfl; exact h
    rw [this, measure_empty]
  · have : {χ} ∩ (atoms σ)ᶜ = {χ} := by
      ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_compl_iff, and_iff_left_iff_imp]; rintro rfl; exact h
    rw [this]
    exact le_antisymm (not_lt.mp h) zero_le

/-- The Fourier transform of the atomless part. -/
noncomputable def cc (d : ℚ) : ℂ := ∫ χ, ec (χ.1 d) ∂sc σ

lemma summable_w : Summable fun a : atoms σ => σ.real {a.1} := by
  have hle := tsum_meas_le_meas_iUnion_of_disjoint σ (As := fun a : atoms σ => ({a.1} : Set QD))
    (fun _ => measurableSet_singleton _) (fun a b hab => Set.disjoint_singleton.mpr fun h => hab (Subtype.ext h))
  exact ENNReal.summable_toReal (ne_top_of_le_ne_top (measure_ne_top σ _) hle)

/-- `F z = ∑_a σ{a} Re e(z_a)`. -/
noncomputable def FF (z : KK (ψa σ)) : ℝ := ∑' a : atoms σ, σ.real {a.1} * (ec (z.1 a)).re

lemma continuous_FF : Continuous (FF σ) := by
  refine continuous_tsum (fun a => continuous_const.mul (Complex.continuous_re.comp
    (continuous_ec.comp ((continuous_apply a).comp continuous_subtype_val)))) (summable_w σ) fun a z => ?_
  rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_eq_abs]
  exact mul_le_of_le_one_right measureReal_nonneg ((Complex.abs_re_le_norm _).trans (norm_ec _).le)

lemma FF_neg (z : KK (ψa σ)) : FF σ (-z) = FF σ z := by
  unfold FF
  congr 1; funext a; congr 1
  show (ec (-(z.1 a))).re = (ec (z.1 a)).re
  rw [← conj_ec, Complex.conj_re]

lemma decomp (d : ℚ) : (∫ χ, ec (χ.1 d) ∂σ).re = FF σ (rhoK (ψa σ) d) + (cc σ d).re := by
  have hmeas : MeasurableSet (atoms σ) := (countable_atoms σ).measurableSet
  have hint := integrable_ec_eval_of σ d
  rw [← integral_add_compl hmeas hint, Complex.add_re]
  congr 1
  rw [setIntegral_countable _ (countable_atoms σ) hint.integrableOn]
  have hs : Summable fun a : atoms σ => σ.real {a.1} • ec (a.1.1 d) :=
    Summable.of_norm_bounded (summable_w σ) fun a => by
      rw [norm_smul, norm_ec, mul_one, Real.norm_of_nonneg measureReal_nonneg]
  rw [Complex.re_tsum hs]
  unfold FF
  congr 1; funext a
  rw [Complex.smul_re, smul_eq_mul]
  rfl

lemma tendsto_wn : Tendsto (fun n => avgR n fun d => ‖cc σ d‖) atTop (𝓝 0) := by
  refine tendsto_avgR_of_sq (fun _ => norm_nonneg _) (tendsto_avgR_of_avgF ?_)
  rw [Complex.ofReal_zero]
  exact wiener_single (sc_atomless σ)

lemma tendsto_wn_shift (s : ℚ) : Tendsto (fun n => avgR n fun d => ‖cc σ (d + s)‖) atTop (𝓝 0) := by
  refine tendsto_avgR_of_sq (fun _ => norm_nonneg _) (tendsto_avgR_of_avgF ?_)
  rw [Complex.ofReal_zero]
  exact wiener_shift (sc_atomless σ) s

/-! ### Transfer to `K` -/

variable {σ} {r : ℚ → ℝ} {β : ℝ}

lemma r_eq (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) (d : ℚ) :
    r d = FF σ (rhoK (ψa σ) d) + (cc σ d).re := by rw [← hr, decomp]

lemma FF_le (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) (hβ : ∀ d, r d ≤ β) (z : KK (ψa σ)) : FF σ z ≤ β := by
  have hg : Continuous fun z => max 0 (FF σ z - β) := continuous_const.max ((continuous_FF σ).sub continuous_const)
  have hb : ∀ d, max 0 (FF σ (rhoK (ψa σ) d) - β) ≤ 0 + ‖cc σ d‖ := fun d => by
    rw [zero_add]
    refine max_le (norm_nonneg _) ?_
    have := r_eq hr d; have := hβ d; have := Complex.abs_re_le_norm (cc σ d); have := neg_abs_le (cc σ d).re
    linarith
  have h := eq_zero_of_integral _ hg (fun z => le_max_left _ _) (integral_le_of_bound _ hg hb (tendsto_wn σ)) z
  have : FF σ z - β ≤ 0 := h ▸ le_max_right _ _
  linarith

lemma FF_nonneg (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) (h0 : ∀ d, 0 ≤ r d) (z : KK (ψa σ)) : 0 ≤ FF σ z := by
  have hg : Continuous fun z => max 0 (-FF σ z) := continuous_const.max (continuous_FF σ).neg
  have hb : ∀ d, max 0 (-FF σ (rhoK (ψa σ) d)) ≤ 0 + ‖cc σ d‖ := fun d => by
    rw [zero_add]
    refine max_le (norm_nonneg _) ?_
    have := r_eq hr d; have := h0 d; have := Complex.abs_re_le_norm (cc σ d); have := le_abs_self (cc σ d).re
    linarith
  have h := eq_zero_of_integral _ hg (fun z => le_max_left _ _) (integral_le_of_bound _ hg hb (tendsto_wn σ)) z
  have : -FF σ z ≤ 0 := h ▸ le_max_right _ _
  linarith

lemma FF_sub (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) (hsub : ∀ d₁ d₂, r d₁ + r d₂ - β ≤ r (d₂ - d₁))
    (w z : KK (ψa σ)) : FF σ w + FF σ z - β ≤ FF σ (z - w) := by
  set h : KK (ψa σ) → KK (ψa σ) → ℝ := fun w z => max 0 (FF σ w + FF σ z - β - FF σ (z - w)) with hh
  have hc : Continuous (Function.uncurry h) :=
    continuous_const.max (((((continuous_FF σ).comp continuous_fst).add ((continuous_FF σ).comp continuous_snd)).sub
      continuous_const).sub ((continuous_FF σ).comp (continuous_snd.sub continuous_fst)))
  have hcw : ∀ w, Continuous (h w) := fun w => hc.comp (continuous_const.prodMk continuous_id)
  -- step 1: `∫ h (ρ d₁) ≤ |σ̂_c d₁|`
  have step1 : ∀ d₁, ∫ z, h (rhoK (ψa σ) d₁) z ∂haarK (ψa σ) ≤ 0 + ‖cc σ d₁‖ := fun d₁ => by
    rw [zero_add]
    refine integral_le_of_bound _ (hcw _) (v := fun d => ‖cc σ d‖ + ‖cc σ (d + -d₁)‖) (fun d => ?_) ?_
    · refine max_le (by positivity) ?_
      rw [← rhoK_sub, ← sub_eq_add_neg]
      have := hsub d₁ d
      have := r_eq hr d₁; have := r_eq hr d; have := r_eq hr (d - d₁)
      have := neg_abs_le (cc σ d₁).re; have := neg_abs_le (cc σ d).re; have := le_abs_self (cc σ (d - d₁)).re
      have := Complex.abs_re_le_norm (cc σ d₁); have := Complex.abs_re_le_norm (cc σ d)
      have := Complex.abs_re_le_norm (cc σ (d - d₁))
      linarith
    · have := (tendsto_wn σ).add (tendsto_wn_shift σ (-d₁))
      rw [add_zero] at this
      simp_rw [← avgR_add] at this
      exact this
  -- step 2: `H w = ∫ h w` vanishes identically
  set H : KK (ψa σ) → ℝ := fun w => ∫ z, h w z ∂haarK (ψa σ)
  have hHc : Continuous H := by
    have := continuous_parametric_integral_of_continuous (μ := haarK (ψa σ)) hc isCompact_univ
    simpa only [Measure.restrict_univ] using this
  have hH0 : ∀ w, 0 ≤ H w := fun w => integral_nonneg fun z => le_max_left _ _
  have hHz := eq_zero_of_integral _ hHc hH0 (integral_le_of_bound _ hHc step1 (tendsto_wn σ))
  -- step 3: each `h w` vanishes
  have hz := eq_zero_of_integral _ (hcw w) (fun z => le_max_left _ _) (hHz w).le z
  have : FF σ w + FF σ z - β - FF σ (z - w) ≤ 0 := hz ▸ le_max_right _ _
  linarith

/-- **The mean.** `∫ F dHaar = σ{0}`. -/
lemma integral_FF (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) :
    ∫ z, FF σ z ∂haarK (ψa σ) = σ.real {0} := by
  have h1 := weylR (ψa σ) (continuous_FF σ)
  have hr' : Tendsto (fun n => avgR n r) atTop (𝓝 (σ.real {0})) := by
    have := (Complex.continuous_re.tendsto _).comp (tendsto_avg_fourier σ)
    simp only [Function.comp_def, re_avgF, hr, Complex.ofReal_re] at this
    exact this
  have hw := tendsto_wn σ
  have hlo : Tendsto (fun n => avgR n r - avgR n fun d => ‖cc σ d‖) atTop (𝓝 (σ.real {0} - 0)) := hr'.sub hw
  have hhi : Tendsto (fun n => avgR n r + avgR n fun d => ‖cc σ d‖) atTop (𝓝 (σ.real {0} + 0)) := hr'.add hw
  rw [sub_zero] at hlo; rw [add_zero] at hhi
  have h2 : Tendsto (fun n => avgR n fun d => FF σ (rhoK (ψa σ) d)) atTop (𝓝 (σ.real {0})) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun n => ?_) (fun n => ?_)
    · rw [← avgR_sub]; refine avgR_mono n fun d => ?_
      have := r_eq hr d; have := Complex.abs_re_le_norm (cc σ d); have := le_abs_self (cc σ d).re; linarith
    · rw [← avgR_add]; refine avgR_mono n fun d => ?_
      have := r_eq hr d; have := Complex.abs_re_le_norm (cc σ d); have := neg_abs_le (cc σ d).re; linarith
  exact tendsto_nhds_unique h1 h2

/-! ### Kneser and the layer cake on `K` -/

theorem density_ge (hK : KneserOpen) (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) (h0 : ∀ d, 0 ≤ r d)
    (hβr : ∀ d, r d ≤ β) (hsub : ∀ d₁ d₂, r d₁ + r d₂ - β ≤ r (d₂ - d₁)) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
    (hmean : β ^ 2 ≤ σ.real {0}) : 2 * β ≤ (haarK (ψa σ)).real {z | 0 < FF σ z} := by
  set μ := haarK (ψa σ)
  have hle : ∀ z, FF σ z ≤ β := FF_le hr hβr
  have hge : ∀ z, 0 ≤ FF σ z := FF_nonneg hr h0
  have hsa : ∀ z w, FF σ z + FF σ w - β ≤ FF σ (z + w) := fun z w => by
    have := FF_sub hr hsub (-w) z
    rwa [FF_neg, sub_neg_eq_add, add_comm (FF σ w)] at this
  set f : ℝ → ℝ := fun t => μ.real {z | β - FF σ z < t} with hf
  have hmono : Monotone f := fun s t hst => measureReal_mono fun z hz => lt_of_lt_of_le hz hst
  have hfβ : f β = μ.real {z | 0 < FF σ z} := by
    simp only [hf]; congr 1; ext z; simp only [mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hopen : ∀ t, IsOpen {z : KK (ψa σ) | β - FF σ z < t} := fun t =>
    isOpen_lt (continuous_const.sub (continuous_FF σ)) continuous_const
  rw [← hfβ]
  refine layer_cake hβ hβ2 (hmono.intervalIntegrable) measureReal_le_one (fun t ht => ?_) ?_
  · have hft : f t = μ.real {z | β - FF σ z < t} := rfl
    have hfs : f (β - t) = μ.real {z | β - FF σ z < β - t} := rfl
    rcases Set.eq_empty_or_nonempty {z : KK (ψa σ) | β - FF σ z < t} with hU | hU
    · rw [hft, hU, measureReal_empty, zero_add]
      exact (min_le_right _ _).trans (hmono (by linarith [ht.1]))
    rcases Set.eq_empty_or_nonempty {z : KK (ψa σ) | β - FF σ z < β - t} with hV | hV
    · rw [hfs, hV, measureReal_empty, add_zero]
      exact (min_le_right _ _).trans (hmono ht.2)
    rw [hft, hfs]
    refine (hK (KK (ψa σ)) μ (no_proper_open (ψa σ)) _ _ (hopen t) (hopen (β - t)) hU hV).trans
      (measureReal_mono ?_)
    rintro _ ⟨z, hz, w, hw, rfl⟩
    simp only [mem_ofPred_eq] at hz hw ⊢
    have := hsa z w
    linarith
  · have hint : Integrable (FF σ) μ :=
      (continuous_FF σ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := hint.integral_eq_integral_meas_lt (Eventually.of_forall hge)
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self ?_] at h1
    · rw [← intervalIntegral.integral_of_le hβ.le, integral_FF hr] at h1
      have h2 := intervalIntegral.integral_comp_sub_left (fun t => μ.real {a | t < FF σ a}) (a := 0) (b := β) β
      simp only [sub_self, sub_zero] at h2
      rw [← h2] at h1
      have h3 : (∫ t in (0 : ℝ)..β, f t) = ∫ t in (0 : ℝ)..β, μ.real {a | β - t < FF σ a} := by
        congr 1; funext t; simp only [hf]; congr 1; ext z; simp only [mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [h3, ← h1]; exact hmean
    · intro t ht
      have htβ : β < t := by
        simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and, not_le] at ht; exact ht.2 ht.1
      have : {a : KK (ψa σ) | t < FF σ a} = ∅ := by
        ext a; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; linarith [hle a]
      rw [this, measureReal_empty]

/-! ### Return density: Lemma R, core form -/

/-- **Lemma R (core).** The lower `F_n`-density of `{d : r d > 0}` is at least `2β`. -/
theorem lemmaR_core (hK : KneserOpen) (hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = r d) (h0 : ∀ d, 0 ≤ r d)
    (hβr : ∀ d, r d ≤ β) (hsub : ∀ d₁ d₂, r d₁ + r d₂ - β ≤ r (d₂ - d₁)) (hβ : 0 < β) (hβ2 : β ≤ 1 / 2)
    (hmean : β ^ 2 ≤ σ.real {0}) :
    ∀ δ > 0, ∀ᶠ n in atTop, 2 * β - δ ≤ avgR n fun d => if 0 < r d then 1 else 0 := by
  intro δ hδ
  have hD := density_ge hK hr h0 hβr hsub hβ hβ2 hmean
  set μ := haarK (ψa σ)
  set A : ℕ → Set (KK (ψa σ)) := fun k => {z | 2 / ((k : ℝ) + 1) ≤ FF σ z} with hA
  have hAm : Monotone A := by
    intro k l hkl z hz
    simp only [hA, mem_ofPred_eq] at hz ⊢
    refine le_trans ?_ hz
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)
  have hAU : (⋃ k, A k) = {z | 0 < FF σ z} := by
    ext z; simp only [hA, mem_iUnion, mem_ofPred_eq]; constructor
    · rintro ⟨k, hk⟩; exact lt_of_lt_of_le (by positivity) hk
    · intro hz
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / FF σ z)
      refine ⟨k, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hz).mp hk
      nlinarith
  have hT := tendsto_measure_iUnion_atTop (μ := μ) hAm
  rw [hAU] at hT
  have hTr : Tendsto (fun k => μ.real (A k)) atTop (𝓝 (μ.real {z | 0 < FF σ z})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hT
  obtain ⟨k, hk⟩ := (hTr.eventually (lt_mem_nhds (show μ.real {z | 0 < FF σ z} - δ / 2 <
    μ.real {z | 0 < FF σ z} by linarith))).exists
  set ε : ℝ := 1 / ((k : ℝ) + 1) with hεdef
  have hε : 0 < ε := by positivity
  set g : KK (ψa σ) → ℝ := fun z => min 1 (max 0 (FF σ z - ε) / ε) with hg
  have hgc : Continuous g :=
    continuous_const.min ((continuous_const.max ((continuous_FF σ).sub continuous_const)).div_const ε)
  have hgA : μ.real (A k) ≤ ∫ z, g z ∂μ := by
    have hAk : MeasurableSet (A k) := (isClosed_le continuous_const (continuous_FF σ)).measurableSet
    rw [← integral_indicator_one hAk]
    refine integral_mono ((integrable_const 1).indicator hAk)
      (hgc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun z => ?_
    by_cases hz : z ∈ A k
    · rw [indicator_of_mem hz, Pi.one_apply]
      simp only [hA, mem_ofPred_eq] at hz
      have h2 : 2 / ((k : ℝ) + 1) = 2 * ε := by rw [hεdef]; ring
      have : 1 ≤ max 0 (FF σ z - ε) / ε := by
        rw [le_div_iff₀ hε]; exact le_max_of_le_right (by linarith)
      exact le_min le_rfl this
    · rw [indicator_of_notMem hz]
      exact le_min zero_le_one (div_nonneg (le_max_left _ _) hε.le)
  have hlow : ∀ n, (avgR n fun d => g (rhoK (ψa σ) d)) - ε⁻¹ * (avgR n fun d => ‖cc σ d‖) ≤
      avgR n fun d => if 0 < r d then 1 else 0 := by
    intro n
    rw [← avgR_smul, ← avgR_sub]
    refine avgR_mono n fun d => ?_
    have hn := mul_nonneg (inv_nonneg.mpr hε.le) (norm_nonneg (cc σ d))
    split_ifs with h
    · have := min_le_left 1 (max 0 (FF σ (rhoK (ψa σ) d) - ε) / ε)
      simp only [hg]; linarith
    · have hrd := not_lt.mp h
      have := r_eq hr d; have := Complex.abs_re_le_norm (cc σ d); have := neg_abs_le (cc σ d).re
      have hm : max 0 (FF σ (rhoK (ψa σ) d) - ε) ≤ ‖cc σ d‖ := max_le (norm_nonneg _) (by linarith)
      have := (min_le_right 1 (max 0 (FF σ (rhoK (ψa σ) d) - ε) / ε)).trans
        (div_le_div_of_nonneg_right hm hε.le)
      rw [div_eq_inv_mul ‖cc σ d‖ ε] at this
      simp only [hg]; linarith
  have hlim := (weylR (ψa σ) hgc).sub ((tendsto_wn σ).const_mul ε⁻¹)
  rw [mul_zero, sub_zero] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds (show ∫ z, g z ∂μ - δ / 2 < ∫ z, g z ∂μ by linarith))] with n hn
  linarith [hlow n]

end Core

end Erdos189Par.RCore
