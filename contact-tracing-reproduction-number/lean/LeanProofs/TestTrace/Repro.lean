import LeanProofs.TestTrace.Closed
import LeanProofs.TestTrace.Chain

/-!
# The individual reproduction number is the closed form, and the printed formula is not monotone
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TestTrace

/-- Probabilities of the four events. -/
noncomputable def evProb (β γ δ p : ℝ) : Ev → ℝ
  | .trace => β * p / (β + γ + δ)
  | .free => β * (1 - p) / (β + γ + δ)
  | .recover => γ / (β + γ + δ)
  | .diagnose => δ / (β + γ + δ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Ev} {β γ δ p : ℝ}

lemma evProb_nonneg (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Ev) :
    0 ≤ evProb β γ δ p e := by
  have := sub_nonneg.2 hp1
  cases e <;> simp only [evProb] <;> positivity

lemma evProb_sum (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) : ∑ e, evProb β γ δ p e = 1 := by
  rw [sum_ev]; simp only [evProb]; field_simp; ring

/-- The model exists: independent events with these probabilities. -/
theorem exists_chain (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ (μ : Measure (ℕ → Ev)) (_ : IsProbabilityMeasure μ),
      IsChain μ (fun n ω ↦ ω n) (evProb β γ δ p) := by
  classical
  let ν : Measure Ev := ∑ e, ENNReal.ofReal (evProb β γ δ p e) • Measure.dirac e
  have hν : ∀ e, ν {e} = ENNReal.ofReal (evProb β γ δ p e) := by
    intro e
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single e]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  have hprob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ evProb_nonneg hβ hγ hδ hp hp1 e,
      evProb_sum hβ hγ hδ, ENNReal.ofReal_one]⟩
  refine ⟨Measure.infinitePi fun _ ↦ ν, inferInstance, ?_, ?_, ?_⟩
  · intro n; exact measurable_pi_apply n
  · exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ e ↦ e) fun _ ↦ measurable_id
  · intro n e
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) n).measure_preimage
      (measurableSet_singleton e).nullMeasurableSet
    rw [measureReal_def]
    erw [this]
    rw [hν, ENNReal.toReal_ofReal (evProb_nonneg hβ hγ hδ hp hp1 e)]

lemma escape_eq (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p) :
    (1 - evProb β γ δ p .free) * (1 - uu (β * p) γ δ)
      = evProb β γ δ p .trace * (1 - uu (β * p) γ δ) ^ 2 + evProb β γ δ p .recover := by
  have hb : 0 ≤ β * p := by positivity
  have := uu_root hb hγ hδ
  simp only [evProb]
  field_simp
  linear_combination (-1 : ℝ) * this

/-- Mean number of events of each type before the component is removed. -/
theorem IsChain.mean_count (hX : IsChain μ X (evProb β γ δ p)) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (e : Ev) :
    ∫⁻ ω, count e (fun n ↦ X n ω) ∂μ
      = ENNReal.ofReal (evProb β γ δ p e * (β + γ + δ) * (uu (β * p) γ δ / δ)) := by
  have hb : 0 ≤ β * p := by positivity
  rw [hX.lintegral_count (evProb_nonneg hβ hγ hδ hp hp1) (evProb_sum hβ hγ hδ)
    (by simp only [evProb]; positivity) (sub_nonneg.2 (uu_le_one hb hγ hδ))
    (by linarith [uu_pos hb hγ hδ]) (escape_eq hβ hγ hδ hp)]
  congr 1
  simp only [evProb]
  field_simp
  ring

/-- **The probability that a component is ever diagnosed is `u`** (a component has at most one
diagnosis, so this mean is a probability). -/
theorem IsChain.mean_diagnose (hX : IsChain μ X (evProb β γ δ p)) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ ω, count .diagnose (fun n ↦ X n ω) ∂μ = ENNReal.ofReal (uu (β * p) γ δ) := by
  rw [hX.mean_count hβ hγ hδ hp hp1]
  congr 1; simp only [evProb]; field_simp

/-- **The individual reproduction number**: mean infections made per component over mean members
is `2β / (βp+γ+δ+D)`. -/
theorem IsChain.rInd (hX : IsChain μ X (evProb β γ δ p)) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (meanInfections μ X / meanMembers μ X).toReal = rInd β γ δ p := by
  have hb : 0 ≤ β * p := by positivity
  have hu := uu_pos hb hγ hδ
  have hq := evProb_nonneg (p := p) hβ hγ hδ hp hp1
  have hs : 0 < β + γ + δ := by positivity
  have hmeas : Measurable fun ω ↦ count .trace (fun n ↦ X n ω) := by
    unfold count
    refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
    exact (hX.meas_size n measurableSet_Ioi).inter (hX.meas n (measurableSet_singleton _))
  unfold meanInfections meanMembers
  have h1 : 0 ≤ evProb β γ δ p .trace * (β + γ + δ) * (uu (β * p) γ δ / δ) := by
    have := hq .trace; positivity
  have h2 : 0 ≤ evProb β γ δ p .free * (β + γ + δ) * (uu (β * p) γ δ / δ) := by
    have := hq .free; positivity
  rw [lintegral_add_left hmeas, hX.mean_count hβ hγ hδ hp hp1, hX.mean_count hβ hγ hδ hp hp1,
    ← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1,
    ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    rInd_eq hβ hγ hδ hp]
  have hr := uu_root hb hγ hδ
  have h3 : 0 < δ + β * p * uu (β * p) γ δ := by positivity
  have h4 : 0 < γ + δ + β * p * uu (β * p) γ δ := by positivity
  simp only [evProb]
  field_simp
  linear_combination hr

/-- Mean number of jumps of a component, the diagnosis included. -/
noncomputable def meanJumps (β γ δ p : ℝ) : ℝ := (β * p + γ + δ) * (uu (β * p) γ δ / δ)

theorem IsChain.meanJumps (hX : IsChain μ X (evProb β γ δ p)) (hβ : 0 < β) (hγ : 0 ≤ γ)
    (hδ : 0 < δ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫⁻ ω, count .trace (fun n ↦ X n ω) ∂μ + ∫⁻ ω, count .recover (fun n ↦ X n ω) ∂μ
      + ∫⁻ ω, count .diagnose (fun n ↦ X n ω) ∂μ = ENNReal.ofReal (meanJumps β γ δ p) := by
  have hb : 0 ≤ β * p := by positivity
  have hu := uu_pos hb hγ hδ
  have hq := evProb_nonneg (p := p) hβ hγ hδ hp hp1
  have hs : 0 < β + γ + δ := by positivity
  have h : ∀ e, 0 ≤ evProb β γ δ p e * (β + γ + δ) * (uu (β * p) γ δ / δ) := fun e ↦ by
    have := hq e; positivity
  simp only [hX.mean_count hβ hγ hδ hp hp1]
  rw [← ENNReal.ofReal_add (h _) (h _), ← ENNReal.ofReal_add (add_nonneg (h _) (h _)) (h _)]
  congr 1
  simp only [evProb, TestTrace.meanJumps]
  field_simp

/-- Equation (8) of Zhang and Britton as printed. -/
noncomputable def printedMembers (β γ δ p : ℝ) : ℝ := 1 + β * p / (β * p + γ) * meanJumps β γ δ p

/-- Equation (7) of Zhang and Britton with (8) as printed. -/
noncomputable def printedR (β γ δ p : ℝ) : ℝ :=
  1 - 1 / printedMembers β γ δ p
    + β * (1 - p) * (uu (β * p) γ δ / δ) / printedMembers β γ δ p

/-- The same formula with the denominator `βp+γ+δ` gives the individual reproduction number. -/
theorem corrected_eq (hβ : 0 < β) (hγ : 0 ≤ γ) (hδ : 0 < δ) (hp : 0 ≤ p) :
    1 - 1 / (1 + β * p / (β * p + γ + δ) * meanJumps β γ δ p)
      + β * (1 - p) * (uu (β * p) γ δ / δ) / (1 + β * p / (β * p + γ + δ) * meanJumps β γ δ p)
      = rInd β γ δ p := by
  have hb : 0 ≤ β * p := by positivity
  have hu := uu_pos hb hγ hδ
  have hr := uu_root hb hγ hδ
  have h0 : 0 < β * p + γ + δ := by positivity
  have h1 : β * p / (β * p + γ + δ) * meanJumps β γ δ p = β * p * uu (β * p) γ δ / δ := by
    unfold meanJumps; field_simp
  have h3 : 0 < δ + β * p * uu (β * p) γ δ := by positivity
  have h4 : 0 < γ + δ + β * p * uu (β * p) γ δ := by positivity
  rw [h1, rInd_eq hβ hγ hδ hp]
  field_simp
  linear_combination β * hr

/-- **The printed formula is not monotone in the tracing probability**: with all rates equal to
one it is larger at `p = 3/10` than at `p = 1/1000`. -/
theorem printedR_not_antitone : printedR 1 1 1 (1 / 1000) < printedR 1 1 1 (3 / 10) := by
  have e1 : ∀ p : ℝ, 0 ≤ p → uu (1 * p) 1 1 = 2 / (2 - p + √(p ^ 2 + 4)) := by
    intro p _; unfold uu disc; congr 1
    · norm_num
    · rw [show (1 * p + 1 + 1) ^ 2 - 4 * (1 * p) * 1 = p ^ 2 + 4 by ring]; ring
  have a1 : (2 : ℝ) < √((1 / 1000) ^ 2 + 4) := by
    rw [Real.lt_sqrt] <;> norm_num
  have a2 : √((1 / 1000 : ℝ) ^ 2 + 4) < 2.000001 := by
    rw [Real.sqrt_lt'] <;> norm_num
  have b1 : (2.022 : ℝ) < √((3 / 10) ^ 2 + 4) := by
    rw [Real.lt_sqrt] <;> norm_num
  have b2 : √((3 / 10 : ℝ) ^ 2 + 4) < 2.0224 := by
    rw [Real.sqrt_lt'] <;> norm_num
  have l : printedR 1 1 1 (1 / 1000) < 0.505 := by
    unfold printedR printedMembers meanJumps
    rw [e1 _ (by norm_num)]
    generalize √((1 / 1000 : ℝ) ^ 2 + 4) = s at *
    have h : 0 < 2 - 1 / 1000 + s := by linarith
    field_simp
    norm_num
    linarith
  have r : 0.51 < printedR 1 1 1 (3 / 10) := by
    unfold printedR printedMembers meanJumps
    rw [e1 _ (by norm_num)]
    generalize √((3 / 10 : ℝ) ^ 2 + 4) = s at *
    have h : 0 < 2 - 3 / 10 + s := by linarith
    field_simp
    norm_num
    linarith
  linarith

end TestTrace
