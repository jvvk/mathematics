import LeanProofs.FourColours.RCore

/-!
# Lemma R, unit R6: measure-preserving `ℚ`-actions

For a measure-preserving action of `ℚ` on a probability space `(X, ν)` and a measurable set `E` with
`ν E = β ≤ 1/2`, the lower `F_n`-density of the return set `{d : ν (E ∩ (d +ᵥ ·)⁻¹ E) > 0}` is at least `2β`
(`lemmaR`). Only Kneser's theorem is assumed. No ergodicity is needed.

* `corr d = ν (E ∩ (d +ᵥ ·)⁻¹ E)` is even, positive definite (a Gram form of indicators) and subadditive.
* The mean: for each `n`, the pair average of `corr` over `F_n²` is `∫ (avg_{F_n} 1_E(d +ᵥ ·))² ≥ β²` (pointwise
  `h² ≥ 2βh - β²`); the pair average of `σ̂` tends to `σ{0}`. Hence `σ{0} ≥ β²`, with no mean ergodic theorem.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Classical

namespace Erdos189Par.RDynamics

open RDual RHerglotz RWiener RGroup RCore

set_option linter.unusedSectionVars false

/-! ### Pair averages of `σ̂` -/

/-- Real pair average over `F_n²` at differences. -/
noncomputable def pairR (n : ℕ) (f : ℚ → ℝ) : ℝ :=
  (∑ i ∈ JF n, ∑ j ∈ JF n, f (pt n i - pt n j)) / ((JF n).card : ℝ) ^ 2

lemma pairAvg_fourier (σ : Measure QD) [IsFiniteMeasure σ] (n : ℕ) :
    pairAvg n (fun d => ∫ χ, ec (χ.1 d) ∂σ) =
      ∫ χ, (((‖avgF n fun d => ec (χ.1 d)‖ ^ 2 : ℝ)) : ℂ) ∂σ := by
  unfold pairAvg
  have h2 : (∑ i ∈ JF n, ∑ j ∈ JF n, ∫ χ, ec (χ.1 (pt n i - pt n j)) ∂σ) =
      ∫ χ, ∑ i ∈ JF n, ∑ j ∈ JF n, ec (χ.1 (pt n i - pt n j)) ∂σ := by
    rw [integral_finsetSum _ fun i _ => integrable_finset_sum _ fun j _ => integrable_ec_eval_of σ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (integral_finsetSum _ fun j _ => integrable_ec_eval_of σ _).symm
  rw [h2, ← integral_div]
  congr 1; funext χ
  simp only [avgF]
  rw [pair_sum_eq, norm_div, Complex.norm_natCast, div_pow]
  push_cast; ring

theorem tendsto_pair_fourier (σ : Measure QD) [IsFiniteMeasure σ] :
    Tendsto (fun n => pairAvg n fun d => ∫ χ, ec (χ.1 d) ∂σ) atTop (𝓝 ((σ.real {0} : ℝ) : ℂ)) := by
  simp_rw [pairAvg_fourier]
  have hlim : ∫ χ, (if χ = 0 then (1 : ℂ) else 0) ∂σ = ((σ.real {0} : ℝ) : ℂ) := by
    have : (fun χ : QD => if χ = 0 then (1 : ℂ) else 0) = ({0} : Set QD).indicator 1 := by
      funext χ; by_cases h : χ = 0 <;> simp [h]
    rw [this, integral_indicator (measurableSet_singleton 0)]
    simp only [Pi.one_apply, setIntegral_const, Complex.real_smul, mul_one]
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (Complex.continuous_ofReal.comp ((continuous_avg_ec n).norm.pow 2)).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun χ => ?_) (Eventually.of_forall fun χ => ?_)
  · simp only [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_one₀ (norm_nonneg _) (norm_avgF_le n fun d => (norm_ec _).le)
  · have h := ((continuous_norm.tendsto _).comp (tendsto_avg_ec χ)).pow 2
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h
    have hval : (((‖(if χ = 0 then (1 : ℂ) else 0)‖ ^ 2 : ℝ)) : ℂ) = if χ = 0 then 1 else 0 := by
      by_cases hχ : χ = 0 <;> simp [hχ]
    rw [hval] at h2
    exact h2

lemma ofReal_pairR (n : ℕ) (f : ℚ → ℝ) : ((pairR n f : ℝ) : ℂ) = pairAvg n fun d => (f d : ℂ) := by
  unfold pairR pairAvg; push_cast; rfl

/-! ### The correlation function of a measure-preserving action -/

section Action

variable {X : Type*} [MeasurableSpace X] [AddAction ℚ X] [MeasurableConstVAdd ℚ X] (ν : Measure X)
  [IsProbabilityMeasure ν] {E : Set X}

/-- `corr d = ν (E ∩ T_d⁻¹ E)`. -/
noncomputable def corr (E : Set X) (d : ℚ) : ℝ := ν.real (E ∩ (fun ω => d +ᵥ ω) ⁻¹' E)

/-- The translate `T_a⁻¹ E`. -/
def tr (E : Set X) (a : ℚ) : Set X := (fun ω => a +ᵥ ω) ⁻¹' E

lemma measurableSet_tr (hE : MeasurableSet E) (a : ℚ) : MeasurableSet (tr E a) := measurable_const_vadd a hE

/-- Pair invariance on the countable family `T_a⁻¹ E` (all that is used of invariance). -/
def PairInv (ν : Measure X) (E : Set X) : Prop := ∀ a b : ℚ, ν.real (tr E a ∩ tr E b) = corr ν E (a - b)

/-- An invariant measure is pair invariant. -/
lemma pairInv_of_invariant [VAddInvariantMeasure ℚ X ν] (hE : MeasurableSet E) : PairInv ν E := by
  intro a b
  have e : tr E a ∩ tr E b = (fun ω => b +ᵥ ω) ⁻¹' ((fun ω => (a - b) +ᵥ ω) ⁻¹' E ∩ E) := by
    ext ω; simp only [tr, mem_inter_iff, mem_preimage, ← add_vadd, sub_add_cancel]
  have hm : MeasurableSet ((fun ω => (a - b) +ᵥ ω) ⁻¹' E ∩ E) := (measurable_const_vadd _ hE).inter hE
  rw [e, measureReal_def, VAddInvariantMeasure.measure_preimage_vadd b hm, ← measureReal_def, inter_comm]
  rfl

variable {ν}

lemma measureReal_tr (hP : PairInv ν E) (a : ℚ) : ν.real (tr E a) = ν.real E := by
  have h := hP a a
  rw [inter_self, sub_self] at h
  rw [h]; simp only [corr, zero_vadd, preimage_id', inter_self]

lemma corr_neg (hP : PairInv ν E) (d : ℚ) : corr ν E (-d) = corr ν E d := by
  have h := hP 0 d
  rw [zero_sub] at h
  rw [← h]
  simp only [corr, tr, zero_vadd, preimage_id']

lemma corr_nonneg (d : ℚ) : 0 ≤ corr ν E d := measureReal_nonneg

lemma corr_le (d : ℚ) : corr ν E d ≤ ν.real E := measureReal_mono inter_subset_left

lemma corr_sub (hE : MeasurableSet E) (hP : PairInv ν E) (d₁ d₂ : ℚ) :
    corr ν E d₁ + corr ν E d₂ - ν.real E ≤ corr ν E (d₂ - d₁) := by
  rw [← hP d₂ d₁]
  have h1 : MeasurableSet (E ∩ tr E d₂) := hE.inter (measurableSet_tr hE d₂)
  have hu := measureReal_union_add_inter (μ := ν) (s := E ∩ tr E d₁) h1
  have hle1 : ν.real ((E ∩ tr E d₁) ∪ (E ∩ tr E d₂)) ≤ ν.real E :=
    measureReal_mono (union_subset inter_subset_left inter_subset_left)
  have hle2 : ν.real ((E ∩ tr E d₁) ∩ (E ∩ tr E d₂)) ≤ ν.real (tr E d₂ ∩ tr E d₁) :=
    measureReal_mono fun ω hω => ⟨hω.2.2, hω.1.2⟩
  have e1 : corr ν E d₁ = ν.real (E ∩ tr E d₁) := rfl
  have e2 : corr ν E d₂ = ν.real (E ∩ tr E d₂) := rfl
  linarith

/-! ### Gram identity -/

/-- `g_a = 1_{T_a⁻¹ E}`. -/
noncomputable def gi (E : Set X) (a : ℚ) : X → ℝ := (tr E a).indicator 1

lemma sq_sum_gi (s : Finset ℤ) (x : ℤ → ℚ) (u : ℤ → ℝ) (ω : X) :
    (∑ i ∈ s, u i * gi E (x i) ω) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, u i * u j * (tr E (x i) ∩ tr E (x j)).indicator 1 ω := by
  rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [inter_indicator_one, Pi.mul_apply]
  simp only [gi]; ring

lemma integrable_ind {S : Set X} (hS : MeasurableSet S) : Integrable (S.indicator (1 : X → ℝ)) ν :=
  (integrable_const (1 : ℝ)).indicator hS

lemma integrable_sq_sum (hE : MeasurableSet E) (s : Finset ℤ) (x : ℤ → ℚ) (u : ℤ → ℝ) :
    Integrable (fun ω => (∑ i ∈ s, u i * gi E (x i) ω) ^ 2) ν := by
  simp_rw [sq_sum_gi]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ =>
    (integrable_ind (ν := ν) ((measurableSet_tr hE _).inter (measurableSet_tr hE _))).const_mul _

lemma integral_sq_sum (hE : MeasurableSet E) (hP : PairInv ν E) (s : Finset ℤ) (x : ℤ → ℚ) (u : ℤ → ℝ) :
    ∫ ω, (∑ i ∈ s, u i * gi E (x i) ω) ^ 2 ∂ν = ∑ i ∈ s, ∑ j ∈ s, u i * u j * corr ν E (x i - x j) := by
  simp_rw [sq_sum_gi]
  have hint : ∀ i j, Integrable (fun ω => u i * u j * (tr E (x i) ∩ tr E (x j)).indicator 1 ω) ν := fun i j =>
    (integrable_ind (ν := ν) ((measurableSet_tr hE _).inter (measurableSet_tr hE _))).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finset_sum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_indicator_one ((measurableSet_tr hE _).inter (measurableSet_tr hE _)),
    hP]

lemma integral_sum_gi (hE : MeasurableSet E) (hP : PairInv ν E) (s : Finset ℤ) (x : ℤ → ℚ) (u : ℤ → ℝ) :
    ∫ ω, ∑ i ∈ s, u i * gi E (x i) ω ∂ν = (∑ i ∈ s, u i) * ν.real E := by
  have hint : ∀ i ∈ s, Integrable (fun ω => u i * gi E (x i) ω) ν := fun i _ =>
    (integrable_ind (ν := ν) (measurableSet_tr hE _)).const_mul _
  rw [integral_finsetSum s hint, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  simp only [gi]
  rw [integral_indicator_one (measurableSet_tr hE _), measureReal_tr hP]

/-- **Positive definiteness.** -/
theorem corr_posDef (hE : MeasurableSet E) (hP : PairInv ν E) : PosDef (corr ν E) := by
  intro s x c
  have hre : (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * (corr ν E (x i - x j) : ℂ)).re =
      (∑ i ∈ s, ∑ j ∈ s, (c i).re * (c j).re * corr ν E (x i - x j)) +
        ∑ i ∈ s, ∑ j ∈ s, (c i).im * (c j).im * corr ν E (x i - x j) := by
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im]
    ring
  rw [hre, ← integral_sq_sum hE hP, ← integral_sq_sum hE hP]
  exact add_nonneg (integral_nonneg fun ω => sq_nonneg _) (integral_nonneg fun ω => sq_nonneg _)

/-- **The mean bound, for each `n`.** -/
lemma pairR_ge (hE : MeasurableSet E) (hP : PairInv ν E) (n : ℕ) : ν.real E ^ 2 ≤ pairR n (corr ν E) := by
  set β := ν.real E
  have hN := card_JF_pos n
  set u : ℤ → ℝ := fun _ => 1 / ((JF n).card : ℝ)
  set h : X → ℝ := fun ω => ∑ i ∈ JF n, u i * gi E (pt n i) ω
  have hsum : (∑ i ∈ JF n, u i) = 1 := by
    simp only [u, Finset.sum_const, nsmul_eq_mul]; field_simp
  have hih : ∫ ω, h ω ∂ν = β := by simp only [h]; rw [integral_sum_gi hE hP, hsum, one_mul]
  have hint_h : Integrable h ν :=
    integrable_finset_sum _ fun i _ => (integrable_ind (ν := ν) (measurableSet_tr hE _)).const_mul _
  have hsq := integral_sq_sum hE hP (JF n) (pt n) u
  have hmono : ∫ ω, (2 * β * h ω - β ^ 2) ∂ν ≤ ∫ ω, h ω ^ 2 ∂ν :=
    integral_mono ((hint_h.const_mul _).sub (integrable_const _)) (integrable_sq_sum (ν := ν) hE (JF n) (pt n) u)
      fun ω => by nlinarith [sq_nonneg (h ω - β)]
  rw [integral_sub (hint_h.const_mul _) (integrable_const _), integral_const_mul, hih, integral_const,
    probReal_univ, one_smul] at hmono
  have e : pairR n (corr ν E) = ∑ i ∈ JF n, ∑ j ∈ JF n, u i * u j * corr ν E (pt n i - pt n j) := by
    unfold pairR
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u]; ring
  rw [e, ← hsq]
  linarith

/-- **Lemma R.** For a measure-preserving `ℚ`-action and `ν E ≤ 1/2`, the return set has lower `F_n`-density at
least `2 ν(E)`. -/
theorem lemmaR (hK : KneserOpen) (hE : MeasurableSet E) (hP : PairInv ν E) (hβ2 : ν.real E ≤ 1 / 2) :
    ∀ δ > 0, ∀ᶠ n in atTop, 2 * ν.real E - δ ≤ avgR n fun d => if 0 < corr ν E d then 1 else 0 := by
  intro δ hδ
  have hnn : ∀ n, 0 ≤ avgR n fun d => if 0 < corr ν E d then 1 else 0 := fun n => by
    have := avgR_mono n (f := fun _ => (0 : ℝ)) (g := fun d => if 0 < corr ν E d then 1 else 0)
      fun d => by split_ifs <;> norm_num
    rwa [avgR_const] at this
  rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ ν.real E) with h0 | hpos
  · exact Eventually.of_forall fun n => by rw [← h0]; linarith [hnn n]
  obtain ⟨σ, hfin, hσ⟩ := herglotz (corr_posDef hE hP) (corr_neg hP)
  have hr : ∀ d, (∫ χ, ec (χ.1 d) ∂σ).re = corr ν E d := fun d => by rw [hσ, Complex.ofReal_re]
  have hmean : ν.real E ^ 2 ≤ σ.real {0} := by
    have hl := (Complex.continuous_re.tendsto _).comp (tendsto_pair_fourier σ)
    have e : ∀ n, (pairAvg n fun d => ∫ χ, ec (χ.1 d) ∂σ).re = pairR n (corr ν E) := fun n => by
      simp_rw [hσ]; rw [← ofReal_pairR, Complex.ofReal_re]
    simp only [Function.comp_def, e, Complex.ofReal_re] at hl
    exact ge_of_tendsto' hl fun n => pairR_ge hE hP n
  exact lemmaR_core hK hr (corr_nonneg (ν := ν) (E := E)) (corr_le (ν := ν) (E := E)) (corr_sub hE hP) hpos hβ2 hmean δ hδ

/-- **Lemma R** for an invariant measure. -/
theorem lemmaR_invariant (ν : Measure X) [IsProbabilityMeasure ν] [VAddInvariantMeasure ℚ X ν] (hK : KneserOpen)
    (hE : MeasurableSet E) (hβ2 : ν.real E ≤ 1 / 2) :
    ∀ δ > 0, ∀ᶠ n in atTop, 2 * ν.real E - δ ≤ avgR n fun d => if 0 < corr ν E d then 1 else 0 :=
  lemmaR hK hE (pairInv_of_invariant ν hE) hβ2

end Action

end Erdos189Par.RDynamics
