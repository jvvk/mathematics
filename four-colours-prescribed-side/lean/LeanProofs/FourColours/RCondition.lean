import LeanProofs.FourColours.RInvariant

/-!
# Lemma R track, unit R7b: conditional measures on the invariant σ-algebra

Replaces the ergodic decomposition. For an invariant probability `μ` of a `ℚ`-action on a standard Borel space,
`cm μ ω = condExpKernel μ I ω` (`I` the σ-algebra of invariant measurable sets) is, for `μ`-a.e. `ω`, pair
invariant on the translates of a measurable `E` (`ae_pairInv`). For invariant sets `B d ⊇ E ∩ T_d⁻¹ E`,
`corr_ω(d) > 0` forces `ω ∈ B d` a.e. (`ae_mem_B`). With Lemma R applied to each `cm μ ω` and dominated
convergence (in place of Fatou), `cond_count` gives

* `liminf avg_{d ∈ F_n} μ(B d) ≥ ∫ min(2 β_ω, 1) dμ`, `β_ω = cm μ ω (E)`, and
* the heavy part: `β_ω > 1/2 ⇒ ω ∈ B d` a.e., for each `d`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace Erdos189Par.RCondition

open RHerglotz RCore RDynamics

variable {X : Type*} [mX : MeasurableSpace X] [AddAction ℚ X] [MeasurableConstVAdd ℚ X]

/-- The σ-algebra of invariant measurable sets. -/
def invSigma (X : Type*) [MeasurableSpace X] [AddAction ℚ X] : MeasurableSpace X where
  MeasurableSet' A := MeasurableSet A ∧ ∀ x : ℚ, (fun ω : X => x +ᵥ ω) ⁻¹' A = A
  measurableSet_empty := ⟨MeasurableSet.empty, fun _ => preimage_empty⟩
  measurableSet_compl A h := ⟨h.1.compl, fun x => by rw [preimage_compl, h.2 x]⟩
  measurableSet_iUnion f h := ⟨MeasurableSet.iUnion fun i => (h i).1, fun x => by
    rw [preimage_iUnion]; exact iUnion_congr fun i => (h i).2 x⟩

lemma invSigma_le : invSigma X ≤ mX := fun _ h => h.1

variable [StandardBorelSpace X] [Nonempty X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Conditional measures on the invariant σ-algebra. -/
noncomputable def cm (ω : X) : Measure X := condExpKernel μ (invSigma X) ω

instance (ω : X) : IsProbabilityMeasure (cm μ ω) := by unfold cm; infer_instance

lemma measurable_cm_real {S : Set X} (hS : MeasurableSet S) : Measurable fun ω => (cm μ ω).real S := by
  simp only [measureReal_def, cm]
  exact ((measurable_condExpKernel hS).mono invSigma_le le_rfl).ennreal_toReal

/-- On an invariant set the conditional measure is its indicator. -/
lemma cm_inv {A : Set X} (hA : MeasurableSet[invSigma X] A) :
    ∀ᵐ ω ∂μ, (cm μ ω).real A = A.indicator (fun _ => (1 : ℝ)) ω := by
  have h := condExpKernel_ae_eq_condExp (μ := μ) (invSigma_le (X := X)) hA.1
  have hsm : StronglyMeasurable[invSigma X] (A.indicator fun _ : X => (1 : ℝ)) :=
    stronglyMeasurable_const.indicator hA
  rw [condExp_of_stronglyMeasurable invSigma_le hsm ((integrable_const 1).indicator hA.1)] at h
  exact h

variable [VAddInvariantMeasure ℚ X μ]

/-- Conditional measures are invariant on each measurable set, a.e. -/
lemma cm_tr {S : Set X} (hS : MeasurableSet S) (x : ℚ) :
    ∀ᵐ ω ∂μ, (cm μ ω).real ((fun ω => x +ᵥ ω) ⁻¹' S) = (cm μ ω).real S := by
  have hS' : MeasurableSet ((fun ω : X => x +ᵥ ω) ⁻¹' S) := measurable_const_vadd x hS
  have h1 := condExpKernel_ae_eq_condExp (μ := μ) (invSigma_le (X := X)) hS'
  have h2 := condExpKernel_ae_eq_condExp (μ := μ) (invSigma_le (X := X)) hS
  have h3 : μ⟦S | invSigma X⟧ =ᵐ[μ] μ⟦(fun ω => x +ᵥ ω) ⁻¹' S | invSigma X⟧ := by
    refine ae_eq_condExp_of_forall_setIntegral_eq invSigma_le ((integrable_const 1).indicator hS')
      (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp invSigma_le ((integrable_const 1).indicator hS) hs, setIntegral_indicator hS,
      setIntegral_indicator hS', setIntegral_const, setIntegral_const]
    have e : s ∩ (fun ω => x +ᵥ ω) ⁻¹' S = (fun ω => x +ᵥ ω) ⁻¹' (s ∩ S) := by rw [preimage_inter, hs.2 x]
    rw [e]
    simp only [measureReal_def]
    rw [VAddInvariantMeasure.measure_preimage_vadd x (hs.1.inter hS)]
  filter_upwards [h1, h2, h3] with ω e1 e2 e3
  simp only [cm] at *
  rw [e1, e2, e3]

variable {E : Set X}

/-- **Pair invariance of the conditional measures**, a.e. -/
lemma ae_pairInv (hE : MeasurableSet E) : ∀ᵐ ω ∂μ, PairInv (cm μ ω) E := by
  have h : ∀ a b : ℚ, ∀ᵐ ω ∂μ, (cm μ ω).real (tr E a ∩ tr E b) = corr (cm μ ω) E (a - b) := by
    intro a b
    have hm : MeasurableSet ((fun ω : X => (a - b) +ᵥ ω) ⁻¹' E ∩ E) := (measurable_const_vadd _ hE).inter hE
    filter_upwards [cm_tr μ hm b] with ω hω
    have e : tr E a ∩ tr E b = (fun ω => b +ᵥ ω) ⁻¹' ((fun ω => (a - b) +ᵥ ω) ⁻¹' E ∩ E) := by
      ext ω; simp only [tr, mem_inter_iff, mem_preimage, ← add_vadd, sub_add_cancel]
    rw [e, hω, inter_comm]; rfl
  have h2 : ∀ a, ∀ᵐ ω ∂μ, ∀ b, (cm μ ω).real (tr E a ∩ tr E b) = corr (cm μ ω) E (a - b) :=
    fun a => ae_all_iff.mpr (h a)
  filter_upwards [ae_all_iff.mpr h2] with ω hω
  exact fun a b => hω a b

/-- Positive conditional measure of a subset of an invariant set forces membership, a.e. -/
lemma ae_mem_B {B : Set X} (hBm : MeasurableSet B) (hBinv : ∀ x : ℚ, (fun ω => x +ᵥ ω) ⁻¹' B = B)
    {S : Set X} (hSB : S ⊆ B) : ∀ᵐ ω ∂μ, 0 < (cm μ ω).real S → ω ∈ B := by
  filter_upwards [cm_inv μ (A := B) ⟨hBm, hBinv⟩] with ω h hpos
  by_contra hω
  rw [indicator_of_notMem hω] at h
  have := measureReal_mono (μ := cm μ ω) hSB
  linarith

/-- **The conditional count.** -/
theorem cond_count (hK : KneserOpen) (hE : MeasurableSet E) (B : ℚ → Set X) (hBm : ∀ d, MeasurableSet (B d))
    (hBinv : ∀ d (x : ℚ), (fun ω => x +ᵥ ω) ⁻¹' B d = B d) (hEB : ∀ d, E ∩ tr E d ⊆ B d) :
    (∀ δ > 0, ∀ᶠ n in atTop, ∫ ω, min (2 * (cm μ ω).real E) 1 ∂μ - δ ≤ avgR n fun d => μ.real (B d)) ∧
      ∀ d, ∀ᵐ ω ∂μ, 1 / 2 < (cm μ ω).real E → ω ∈ B d := by
  have hP := ae_pairInv μ hE
  have hB : ∀ᵐ ω ∂μ, ∀ d, 0 < corr (cm μ ω) E d → ω ∈ B d :=
    ae_all_iff.mpr fun d => ae_mem_B μ (hBm d) (hBinv d) (hEB d)
  have hheavy : ∀ ω, PairInv (cm μ ω) E → 1 / 2 < (cm μ ω).real E → ∀ d, 0 < corr (cm μ ω) E d := by
    intro ω hPω hβ d
    have h1 := measureReal_union_add_inter (μ := cm μ ω) (s := E) (measurableSet_tr hE d)
    have h2 : (cm μ ω).real (E ∪ tr E d) ≤ 1 := measureReal_le_one
    have h3 := measureReal_tr hPω d
    show 0 < (cm μ ω).real (E ∩ tr E d)
    linarith
  refine ⟨fun δ hδ => ?_, fun d => ?_⟩
  swap
  · filter_upwards [hP, hB] with ω hPω hBω hβ using hBω d (hheavy ω hPω hβ d)
  set g : ℕ → X → ℝ := fun n ω => avgR n fun d => if 0 < corr (cm μ ω) E d then 1 else 0 with hg
  set φ : X → ℝ := fun ω => min (2 * (cm μ ω).real E) 1 with hφ
  have hg01 : ∀ n ω, 0 ≤ g n ω ∧ g n ω ≤ 1 := fun n ω => by
    constructor
    · have := avgR_mono n (f := fun _ => (0 : ℝ)) (g := fun d => if 0 < corr (cm μ ω) E d then 1 else 0)
        fun d => by split_ifs <;> norm_num
      rwa [avgR_const] at this
    · have := avgR_mono n (f := fun d => if 0 < corr (cm μ ω) E d then 1 else 0) (g := fun _ => (1 : ℝ))
        fun d => by split_ifs <;> norm_num
      rwa [avgR_const] at this
  have hφ01 : ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1 := fun ω =>
    ⟨le_min (by have := measureReal_nonneg (μ := cm μ ω) (s := E); linarith) zero_le_one, min_le_right _ _⟩
  have hgφ : ∀ᵐ ω ∂μ, ∀ δ > 0, ∀ᶠ n in atTop, φ ω - δ ≤ g n ω := by
    filter_upwards [hP] with ω hPω δ hδ
    by_cases hβ : (cm μ ω).real E ≤ 1 / 2
    · filter_upwards [lemmaR hK hE hPω hβ δ hδ] with n hn
      have : φ ω ≤ 2 * (cm μ ω).real E := min_le_left _ _
      simp only [hg]; linarith
    · push Not at hβ
      refine Eventually.of_forall fun n => ?_
      have e : g n ω = 1 := by
        simp only [hg]
        rw [show (fun d => if 0 < corr (cm μ ω) E d then (1 : ℝ) else 0) = fun _ => 1 from
          funext fun d => if_pos (hheavy ω hPω hβ d), avgR_const]
      have : φ ω ≤ 1 := min_le_right _ _
      linarith
  have hcm : ∀ S, MeasurableSet S → Measurable fun ω => (cm μ ω).real S := fun S hS => measurable_cm_real μ hS
  have hind : ∀ d, Measurable fun ω => if 0 < corr (cm μ ω) E d then (1 : ℝ) else 0 := fun d =>
    Measurable.ite (measurableSet_lt measurable_const (hcm _ (hE.inter (measurable_const_vadd d hE))))
      measurable_const measurable_const
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (Finset.measurable_sum _ fun j _ => hind _).div_const _
  have hφm : Measurable φ := ((hcm E hE).const_mul 2).min measurable_const
  have hbdd : ∀ {f : X → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) → Integrable f μ := fun hf h01 =>
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h01 ω).1, (h01 ω).2])
  have hmin01 : ∀ n ω, 0 ≤ min (g n ω) (φ ω) ∧ min (g n ω) (φ ω) ≤ 1 := fun n ω =>
    ⟨le_min (hg01 n ω).1 (hφ01 ω).1, (min_le_right _ _).trans (hφ01 ω).2⟩
  have hlim : Tendsto (fun n => ∫ ω, min (g n ω) (φ ω) ∂μ) atTop (𝓝 (∫ ω, φ ω ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((hgm n).min hφm).aestronglyMeasurable) (integrable_const 1)
      (fun n => Eventually.of_forall fun ω => ?_) ?_
    · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hmin01 n ω).1, (hmin01 n ω).2]
    · filter_upwards [hgφ] with ω hω
      refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun n =>
        lt_of_le_of_lt (min_le_right _ _) ha⟩
      filter_upwards [hω ((φ ω - a) / 2) (by linarith)] with n hn
      exact lt_min (by linarith) (by linarith)
  have hle : ∀ n, ∫ ω, min (g n ω) (φ ω) ∂μ ≤ avgR n fun d => μ.real (B d) := by
    intro n
    have h1 : ∫ ω, min (g n ω) (φ ω) ∂μ ≤ ∫ ω, g n ω ∂μ :=
      integral_mono (hbdd ((hgm n).min hφm) (hmin01 n)) (hbdd (hgm n) (hg01 n)) fun ω => min_le_left _ _
    have hii : ∀ d, Integrable (fun ω => if 0 < corr (cm μ ω) E d then (1 : ℝ) else 0) μ := fun d =>
      hbdd (hind d) fun ω => by split_ifs <;> norm_num
    have h2 : ∫ ω, g n ω ∂μ = avgR n fun d => ∫ ω, (if 0 < corr (cm μ ω) E d then (1 : ℝ) else 0) ∂μ := by
      simp only [hg, avgR]
      rw [integral_div, integral_finsetSum _ fun j _ => hii _]
    have h3 : ∀ d, ∫ ω, (if 0 < corr (cm μ ω) E d then (1 : ℝ) else 0) ∂μ ≤ μ.real (B d) := by
      intro d
      rw [← integral_indicator_one (hBm d)]
      refine integral_mono_ae (hii d) ((integrable_const 1).indicator (hBm d)) ?_
      filter_upwards [hB] with ω hω
      split_ifs with h
      · rw [indicator_of_mem (hω d h)]; rfl
      · exact indicator_nonneg (fun _ _ => zero_le_one) ω
    rw [h2] at h1
    exact h1.trans (avgR_mono n h3)
  filter_upwards [hlim.eventually (lt_mem_nhds (show ∫ ω, φ ω ∂μ - δ < ∫ ω, φ ω ∂μ by linarith))] with n hn
  linarith [hle n]

end Erdos189Par.RCondition
