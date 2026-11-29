import LeanProofs.FourColours.RDynamics

/-!
# Lemma R track, unit R7a: invariant measures (Krylov–Bogolyubov along `F_n`)

For a continuous action `T` of `ℚ` on a compact metrizable space and a probability measure `ν`, a cluster point
`μ` of the averages `avg_{d ∈ F_n} (T d)_* ν` is `T`-invariant (`kb`). If `ν` is invariant under a continuous
map `S` commuting with every `T d`, so is `μ`. Applied once per coordinate, this gives a measure invariant under
several commuting `ℚ`-actions.

* `tendsto_avg_shift`, `tendsto_avgR_shift`: `F_n`-averages of a bounded function and of its shift by `t` have the
  same limit behaviour (difference `→ 0`), from `norm_shift_sub_le`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace Erdos189Par.RInvariant

open RHerglotz RWiener RCore

/-! ### Følner shift invariance -/

lemma pt_add_shift {t : ℚ} {n : ℕ} (hn : t.den ≤ n + 1) :
    ∃ k : ℤ, (∀ j, pt n (j + k) = pt n j + t) ∧ |(k : ℝ)| = |(t : ℝ)| * bF n := by
  obtain ⟨k, hk, hkabs⟩ := exists_int_mul t hn
  refine ⟨k, fun j => ?_, hkabs⟩
  unfold pt
  have hb : (bF n : ℚ) ≠ 0 := by exact_mod_cast (bF_pos n).ne'
  push_cast; rw [← hk]; field_simp

lemma tendsto_bF : Tendsto (fun n : ℕ => (bF n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (Nat.self_le_factorial (n + 1)).trans' (Nat.le_succ n)

theorem tendsto_avg_shift (t : ℚ) {u : ℚ → ℂ} (hu : ∀ d, ‖u d‖ ≤ 1) :
    Tendsto (fun n => avgF n (fun d => u (d + t)) - avgF n u) atTop (𝓝 0) := by
  have hbound : ∀ n, t.den ≤ n + 1 →
      ‖avgF n (fun d => u (d + t)) - avgF n u‖ ≤ 2 * |(t : ℝ)| / bF n := by
    intro n hn
    obtain ⟨k, hk, hkabs⟩ := pt_add_shift hn
    have h1 := norm_shift_sub_le n k (f := fun j => u (pt n j)) fun j => hu _
    simp only [hk] at h1
    rw [hkabs] at h1
    have hb : (0 : ℝ) < bF n := by exact_mod_cast bF_pos n
    have hcard := card_JF_pos n
    have hJ : (bF n : ℝ) ^ 2 ≤ (JF n).card := by rw [card_JF]; unfold NF; push_cast; nlinarith
    unfold avgF
    rw [← sub_div, norm_div, Complex.norm_natCast, div_le_div_iff₀ hcard hb]
    calc ‖(∑ j ∈ JF n, u (pt n j + t)) - ∑ j ∈ JF n, u (pt n j)‖ * (bF n : ℝ)
        ≤ 2 * (|(t : ℝ)| * bF n) * bF n := by gcongr
      _ = 2 * |(t : ℝ)| * (bF n : ℝ) ^ 2 := by ring
      _ ≤ 2 * |(t : ℝ)| * (JF n).card := by gcongr
  have hlim : Tendsto (fun n : ℕ => 2 * |(t : ℝ)| / bF n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_bF
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop t.den] with n hn
  exact hbound n (by omega)

theorem tendsto_avgR_shift (t : ℚ) {u : ℚ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hu : ∀ d, |u d| ≤ B) :
    Tendsto (fun n => avgR n (fun d => u (d + t)) - avgR n u) atTop (𝓝 0) := by
  set w : ℚ → ℂ := fun d => ((u d / (B + 1) : ℝ) : ℂ)
  have hw : ∀ d, ‖w d‖ ≤ 1 := fun d => by
    simp only [w, Complex.norm_real, Real.norm_eq_abs, abs_div]
    rw [abs_of_pos (by linarith : (0 : ℝ) < B + 1), div_le_one (by linarith)]
    linarith [hu d]
  have h := ((Complex.continuous_re.tendsto 0).comp (tendsto_avg_shift t hw)).const_mul (B + 1)
  simp only [Function.comp_def, Complex.zero_re, mul_zero, Complex.sub_re, re_avgF] at h
  refine h.congr fun n => ?_
  simp only [w, Complex.ofReal_re]
  rw [mul_sub, ← avgR_smul, ← avgR_smul]
  have hB1 : (B + 1) ≠ 0 := by linarith
  congr 1 <;> congr 1 <;> funext d <;> field_simp

/-! ### Krylov–Bogolyubov -/

section KB

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Krylov–Bogolyubov along `F_n`.** -/
theorem kb (T : ℚ → X → X) (hTc : ∀ d, Continuous (T d)) (hTadd : ∀ a b x, T (a + b) x = T a (T b x))
    (ν : Measure X) [IsProbabilityMeasure ν] :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ (∀ d, μ.map (T d) = μ) ∧
      ∀ S : X → X, Continuous S → (∀ d x, S (T d x) = T d (S x)) → ν.map S = ν → μ.map S = μ := by
  set m : ℕ → Measure X := fun n => ((JF n).card : ℝ≥0∞)⁻¹ • ∑ j ∈ JF n, ν.map (T (pt n j)) with hm
  have hcard0 : ∀ n, ((JF n).card : ℝ≥0∞) ≠ 0 := fun n => by
    have := card_JF_pos n; exact_mod_cast this.ne'
  have hmprob : ∀ n, IsProbabilityMeasure (m n) := fun n => by
    constructor
    simp only [hm, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
    simp_rw [Measure.map_apply (hTc _).measurable MeasurableSet.univ, preimage_univ, measure_univ]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (hcard0 n) (ENNReal.natCast_ne_top _)
  set P : ℕ → ProbabilityMeasure X := fun n => ⟨m n, hmprob n⟩
  obtain ⟨μ, -, hμ⟩ := (isCompact_univ (X := ProbabilityMeasure X)).exists_mapClusterPt (f := atTop) (u := P)
    (tendsto_principal.mpr (Eventually.of_forall fun n => mem_univ _))
  have key : ∀ (f : X →ᵇ ℝ) (L : ℝ),
      Tendsto (fun n => ∫ x, f x ∂(P n : Measure X)) atTop (𝓝 L) → ∫ x, f x ∂(μ : Measure X) = L := by
    intro f L hL
    have hcl := hμ.tendsto_comp ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto μ)
    have h3 : (𝓝 (∫ x, f x ∂(μ : Measure X)) ⊓
        map ((fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X)) ∘ P) atTop).NeBot := hcl
    exact eq_of_nhds_neBot (h3.mono (inf_le_inf_left _ hL))
  have hint : ∀ n (g : X → ℝ), Continuous g → ∫ x, g x ∂(P n : Measure X) =
      avgR n (fun d => ∫ x, g (T d x) ∂ν) := by
    intro n g hg
    show ∫ x, g x ∂(m n) = _
    simp only [hm]
    rw [integral_smul_measure, integral_finset_sum_measure fun j _ =>
      hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    unfold avgR
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_map (hTc _).aemeasurable hg.aestronglyMeasurable]
  have hbd : ∀ (f : X →ᵇ ℝ) (d : ℚ), |∫ x, f (T d x) ∂ν| ≤ ‖f‖ := fun f d => by
    have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun x => f (T d x))
      (Eventually.of_forall fun x => f.norm_coe_le_norm (T d x))
    rw [probReal_univ, mul_one] at this
    rwa [← Real.norm_eq_abs]
  have hfi : ∀ (μ' : Measure X) [IsFiniteMeasure μ'] (g : X → ℝ), Continuous g → Integrable g μ' :=
    fun μ' _ g hg => hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : ∀ (μ' : Measure X) [IsFiniteMeasure μ'] (g₁ g₂ : X → ℝ), Continuous g₁ → Continuous g₂ →
      ∫ x, (g₁ x - g₂ x) ∂μ' = ∫ x, g₁ x ∂μ' - ∫ x, g₂ x ∂μ' :=
    fun μ' _ g₁ g₂ h₁ h₂ => integral_sub (hfi μ' g₁ h₁) (hfi μ' g₂ h₂)
  refine ⟨μ, inferInstance, fun d => ?_, fun S hSc hST hSν => ?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map (hTc d).aemeasurable f.continuous.aestronglyMeasurable]
    set g : X →ᵇ ℝ := f.compContinuous ⟨T d, hTc d⟩ - f
    have hgx : ∀ x, g x = f (T d x) - f x := fun x => rfl
    have hg := key g 0 ?_
    · simp_rw [hgx] at hg
      rw [hsub _ (fun x => f (T d x)) (fun x => f x) (f.continuous.comp (hTc d)) f.continuous] at hg
      linarith
    · have e : ∀ n, ∫ x, g x ∂(P n : Measure X) =
          avgR n (fun e => ∫ x, f (T (e + d) x) ∂ν) - avgR n (fun e => ∫ x, f (T e x) ∂ν) := by
        intro n
        rw [hint n g g.continuous, ← avgR_sub]
        congr 1; funext e
        simp_rw [hgx]
        rw [hsub ν (fun x => f (T d (T e x))) (fun x => f (T e x)) (f.continuous.comp ((hTc d).comp (hTc e)))
          (f.continuous.comp (hTc e))]
        have hc : ∀ x, T (e + d) x = T d (T e x) := fun x => by rw [add_comm, hTadd]
        simp_rw [hc]
      simp_rw [e]
      exact tendsto_avgR_shift d (u := fun e => ∫ x, f (T e x) ∂ν) (norm_nonneg f) (hbd f)
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    rw [integral_map hSc.aemeasurable f.continuous.aestronglyMeasurable]
    set g : X →ᵇ ℝ := f.compContinuous ⟨S, hSc⟩ - f
    have hgx : ∀ x, g x = f (S x) - f x := fun x => rfl
    have hg := key g 0 ?_
    · simp_rw [hgx] at hg
      rw [hsub _ (fun x => f (S x)) (fun x => f x) (f.continuous.comp hSc) f.continuous] at hg
      linarith
    · have e : ∀ n, ∫ x, g x ∂(P n : Measure X) = 0 := by
        intro n
        rw [hint n g g.continuous]
        have : (fun e => ∫ x, g (T e x) ∂ν) = fun _ => 0 := by
          funext e
          simp_rw [hgx]
          rw [hsub ν (fun x => f (S (T e x))) (fun x => f (T e x)) (f.continuous.comp (hSc.comp (hTc e)))
            (f.continuous.comp (hTc e))]
          simp_rw [hST e]
          have h1 : ∫ x, f (T e (S x)) ∂ν = ∫ y, f (T e y) ∂(ν.map S) :=
            (integral_map hSc.aemeasurable (f.continuous.comp (hTc e)).aestronglyMeasurable).symm
          rw [h1, hSν, sub_self]
        rw [this, avgR_const]
      simp_rw [e]; exact tendsto_const_nhds

end KB

end Erdos189Par.RInvariant
