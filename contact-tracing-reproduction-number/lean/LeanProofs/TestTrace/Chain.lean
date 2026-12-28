import Mathlib

/-!
# The jump chain of a component

A component starts with one infective. All rates are proportional to the number of infectives, so the
type of each event is independent of the past: a reportable infection (rate `b`), an unreportable
infection (rate `e`), a recovery (rate `γ`), a diagnosis (rate `δ`), which removes everyone.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace TestTrace

/-- The four types of event in a component. -/
inductive Ev
  | trace | free | recover | diagnose
  deriving DecidableEq

instance : Fintype Ev where
  elems := {.trace, .free, .recover, .diagnose}
  complete := by intro x; cases x <;> simp

instance : MeasurableSpace Ev := ⊤
instance : DiscreteMeasurableSpace Ev := ⟨fun _ ↦ trivial⟩

/-- Effect of an event on the number of infectives; an empty component stays empty. -/
def step : ℕ → Ev → ℕ
  | 0, _ => 0
  | k + 1, .trace => k + 2
  | k + 1, .free => k + 1
  | k + 1, .recover => k
  | _ + 1, .diagnose => 0

/-- Number of infectives after `n` events. -/
def size (ω : ℕ → Ev) : ℕ → ℕ
  | 0 => 1
  | n + 1 => step (size ω n) (ω n)

open Classical in
/-- Number of events of type `e` that happen while the component still has an infective. -/
noncomputable def count (e : Ev) (ω : ℕ → Ev) : ℝ≥0∞ :=
  ∑' n, if 0 < size ω n ∧ ω n = e then 1 else 0

/-- Events are independent, with probabilities `q`. -/
structure IsChain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Ev) (q : Ev → ℝ) :
    Prop where
  meas : ∀ n, Measurable (X n)
  indep : iIndepFun X μ
  law : ∀ n e, μ.real (X n ⁻¹' {e}) = q e

/-- Mean number of people ever infected in a component. -/
noncomputable def meanMembers {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Ev) :
    ℝ≥0∞ := 1 + ∫⁻ ω, count .trace (fun n ↦ X n ω) ∂μ

/-- Mean number of infections made by the members of a component. -/
noncomputable def meanInfections {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → Ev) : ℝ≥0∞ :=
  ∫⁻ ω, count .trace (fun n ↦ X n ω) + count .free (fun n ↦ X n ω) ∂μ

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ℕ → Ω → Ev} {q : Ev → ℝ}

lemma size_congr {ω ω' : ℕ → Ev} {n : ℕ} (h : ∀ i < n, ω i = ω' i) : size ω n = size ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [size]
    rw [ih fun i hi ↦ h i (by omega), h n (by omega)]

omit [IsProbabilityMeasure μ] in
lemma IsChain.meas_size (hX : IsChain μ X q) (n : ℕ) :
    Measurable fun ω ↦ size (fun i ↦ X i ω) n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun p : ℕ × Ev ↦ step p.1 p.2)).comp (ih.prodMk (hX.meas n))

omit [IsProbabilityMeasure μ] in
lemma IsChain.indep_size (hX : IsChain μ X q) (n : ℕ) :
    IndepFun (fun ω ↦ size (fun i ↦ X i ω) n) (X n) μ := by
  classical
  have h := hX.indep.indepFun_finset (Finset.range n) {n}
    (by simp) hX.meas
  let φ : ((i : Finset.range n) → Ev) → ℕ := fun v ↦
    size (fun i ↦ if h : i ∈ Finset.range n then v ⟨i, h⟩ else .free) n
  let ψ : ((i : ({n} : Finset ℕ)) → Ev) → Ev := fun v ↦ v ⟨n, by simp⟩
  have h2 := h.comp (φ := φ) (ψ := ψ) (measurable_of_countable _) (measurable_of_countable _)
  have h3 : (fun ω ↦ size (fun i ↦ X i ω) n)
      = φ ∘ fun a (i : Finset.range n) ↦ X i a := by
    funext ω
    apply size_congr
    intro i hi
    simp [hi]
  rw [h3]
  exact h2

/-- `P(size n = k, X n = e) = P(size n = k) q e`. -/
lemma IsChain.joint (hX : IsChain μ X q) (n k : ℕ) (e : Ev) :
    μ.real {ω | size (fun i ↦ X i ω) n = k ∧ X n ω = e}
      = μ.real {ω | size (fun i ↦ X i ω) n = k} * q e := by
  have h := (hX.indep_size n).measure_inter_preimage_eq_mul {k} {e}
    (measurableSet_singleton _) (measurableSet_singleton _)
  rw [← hX.law n e, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg _ h

/-- Probability that the component is alive after `n` events. -/
noncomputable def alive (μ : Measure Ω) (X : ℕ → Ω → Ev) (n : ℕ) : ℝ :=
  μ.real {ω | 0 < size (fun i ↦ X i ω) n}

lemma IsChain.joint_alive (hX : IsChain μ X q) (n : ℕ) (e : Ev) :
    μ.real {ω | 0 < size (fun i ↦ X i ω) n ∧ X n ω = e} = alive μ X n * q e := by
  have h := (hX.indep_size n).measure_inter_preimage_eq_mul (Set.Ioi 0) {e}
    measurableSet_Ioi (measurableSet_singleton _)
  rw [← hX.law n e, alive, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg _ h

/-- One-step identity: the mean of a bounded function of the next state. -/
lemma IsChain.integral_step (hX : IsChain μ X q) (n : ℕ) (V : ℕ → ℝ) (hV : ∀ k, |V k| ≤ 1) :
    ∫ ω, V (size (fun i ↦ X i ω) (n + 1)) ∂μ
      = ∫ ω, ∑ e, q e * V (step (size (fun i ↦ X i ω) n) e) ∂μ := by
  classical
  have hm := hX.meas_size n
  have hint : ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) →
      Integrable (fun ω ↦ f (size (fun i ↦ X i ω) n)) μ := fun f hf ↦
    Integrable.of_bound ((measurable_of_countable f).comp hm).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa using hf _)
  have key : ∀ e, ∫ ω, V (step (size (fun i ↦ X i ω) n) e) * (if X n ω = e then 1 else 0) ∂μ
      = q e * ∫ ω, V (step (size (fun i ↦ X i ω) n) e) ∂μ := by
    intro e
    have hi : IndepFun (fun ω ↦ V (step (size (fun i ↦ X i ω) n) e))
        (fun ω ↦ if X n ω = e then (1 : ℝ) else 0) μ :=
      (hX.indep_size n).comp (φ := fun k ↦ V (step k e)) (ψ := fun x ↦ if x = e then (1 : ℝ) else 0)
        (measurable_of_countable _) (measurable_of_countable _)
    have h1 := hi.integral_mul_eq_mul_integral
      ((measurable_of_countable (fun k ↦ V (step k e))).comp hm).aestronglyMeasurable
      ((measurable_of_countable (fun x ↦ if x = e then (1 : ℝ) else 0)).comp
        (hX.meas n)).aestronglyMeasurable
    have h2 : ∫ ω, (if X n ω = e then (1 : ℝ) else 0) ∂μ = q e := by
      rw [← hX.law n e, ← integral_indicator_one (hX.meas n (measurableSet_singleton e))]
      congr 1; funext ω; by_cases h : X n ω = e <;> simp [h]
    rw [h2] at h1
    rw [mul_comm]
    exact h1
  have hint2 : ∀ e, Integrable (fun ω ↦ V (step (size (fun i ↦ X i ω) n) e)) μ := fun e ↦
    hint (fun k ↦ V (step k e)) fun k ↦ hV _
  calc ∫ ω, V (size (fun i ↦ X i ω) (n + 1)) ∂μ
      = ∫ ω, ∑ e, V (step (size (fun i ↦ X i ω) n) e) * (if X n ω = e then 1 else 0) ∂μ := by
        congr 1; funext ω; simp [size]
    _ = ∑ e, ∫ ω, V (step (size (fun i ↦ X i ω) n) e) * (if X n ω = e then 1 else 0) ∂μ := by
        apply integral_finsetSum
        intro e _
        refine Integrable.of_bound (C := 1) ?_ (.of_forall fun ω ↦ ?_)
        · exact (((measurable_of_countable (fun k ↦ V (step k e))).comp hm).mul
            ((measurable_of_countable (fun x ↦ if x = e then (1 : ℝ) else 0)).comp
              (hX.meas n))).aestronglyMeasurable
        · split_ifs <;> simp [hV]
    _ = ∑ e, ∫ ω, q e * V (step (size (fun i ↦ X i ω) n) e) ∂μ := by
        simp_rw [key, integral_const_mul]
    _ = _ := by
        rw [integral_finsetSum]
        intro e _
        exact (hint2 e).const_mul _

lemma sum_ev (f : Ev → ℝ) : ∑ e, f e = f .trace + f .free + f .recover + f .diagnose := by
  have : (Finset.univ : Finset Ev) = {.trace, .free, .recover, .diagnose} := rfl
  rw [this]; simp [add_assoc]

omit [IsProbabilityMeasure μ] in
lemma alive_nonneg (n : ℕ) : 0 ≤ alive μ X n := measureReal_nonneg

lemma IsChain.alive_eq (hX : IsChain μ X q) (n : ℕ) :
    alive μ X n = ∫ ω, (if 0 < size (fun i ↦ X i ω) n then (1 : ℝ) else 0) ∂μ := by
  have hS : MeasurableSet {ω | 0 < size (fun i ↦ X i ω) n} := hX.meas_size n measurableSet_Ioi
  rw [alive, ← integral_indicator_one hS]
  congr 1; funext ω
  by_cases h : 0 < size (fun i ↦ X i ω) n <;> simp [h]

/-- If `(1 - q free) x = q trace x² + q recover` then the number of events of a component has mean
`(1 - x) / q diagnose`. -/
lemma IsChain.hasSum_alive (hX : IsChain μ X q) (hq : ∀ e, 0 ≤ q e) (hs : ∑ e, q e = 1)
    (hd : 0 < q .diagnose) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : (1 - q .free) * x = q .trace * x ^ 2 + q .recover) :
    HasSum (alive μ X) ((1 - x) / q .diagnose) := by
  have hm := hX.meas_size
  rw [sum_ev] at hs
  have hint : ∀ n, ∀ f : ℕ → ℝ, (∀ k, |f k| ≤ 1) →
      Integrable (fun ω ↦ f (size (fun i ↦ X i ω) n)) μ := fun n f hf ↦
    Integrable.of_bound ((measurable_of_countable f).comp (hm n)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by simpa using hf _)
  let I : ℕ → ℝ := fun k ↦ if 0 < k then 1 else 0
  have hI : ∀ k, |I k| ≤ 1 := fun k ↦ by simp only [I]; split_ifs <;> simp
  have hdec : ∀ n, alive μ X (n + 1) ≤ (1 - q .diagnose) * alive μ X n := by
    intro n
    rw [hX.alive_eq, hX.alive_eq, ← integral_const_mul]
    rw [show ∫ ω, (if 0 < size (fun i ↦ X i ω) (n + 1) then (1 : ℝ) else 0) ∂μ
      = ∫ ω, I (size (fun i ↦ X i ω) (n + 1)) ∂μ from rfl, hX.integral_step n I hI]
    have hb : ∀ k, |∑ e, q e * I (step k e)| ≤ 1 := by
      intro k
      rw [sum_ev]
      have h1 := hq .trace; have h2 := hq .free; have h3 := hq .recover
      have hI' : ∀ k, 0 ≤ I k ∧ I k ≤ 1 := fun k ↦ by simp only [I]; split_ifs <;> simp
      have a1 := hI' (step k .trace); have a2 := hI' (step k .free)
      have a3 := hI' (step k .recover); have a4 := hI' (step k .diagnose)
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg h1 a1.1, mul_nonneg h2 a2.1, mul_nonneg h3 a3.1,
        mul_nonneg hd.le a4.1, mul_nonneg h1 (sub_nonneg.2 a1.2), mul_nonneg h2 (sub_nonneg.2 a2.2),
        mul_nonneg h3 (sub_nonneg.2 a3.2), mul_nonneg hd.le (sub_nonneg.2 a4.2)]
    apply integral_mono (hint n _ hb) ((hint n I hI).const_mul _)
    intro ω
    simp only [sum_ev]
    rcases size (fun i ↦ X i ω) n with _ | k
    · simp [step, I]
    · have h3 := hq .recover
      simp only [step, I]
      rcases k with _ | k
      · simp; linarith
      · simp; linarith
  have hgeo : ∀ n, alive μ X n ≤ (1 - q .diagnose) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]; exact measureReal_le_one
    | succ n ih =>
      calc _ ≤ _ := hdec n
        _ ≤ (1 - q .diagnose) * (1 - q .diagnose) ^ n := by
          apply mul_le_mul_of_nonneg_left ih
          linarith [hq .trace, hq .free, hq .recover]
        _ = _ := by ring
  have hlt : 1 - q .diagnose < 1 := by linarith
  have hge : 0 ≤ 1 - q .diagnose := by linarith [hq .trace, hq .free, hq .recover]
  let V : ℕ → ℝ := fun k ↦ 1 - x ^ k
  have hV' : ∀ k, 0 ≤ V k ∧ V k ≤ I k := by
    intro k
    rcases k with _ | k
    · simp [V, I]
    · have := pow_le_one₀ (n := k + 1) hx0 hx1
      have := pow_nonneg hx0 (k + 1)
      simp only [V, I, Nat.succ_pos, ite_true]; constructor <;> linarith
  have hV : ∀ k, |V k| ≤ 1 := fun k ↦ by
    rw [abs_of_nonneg (hV' k).1]
    exact (hV' k).2.trans (le_of_abs_le (hI k))
  let EV : ℕ → ℝ := fun n ↦ ∫ ω, V (size (fun i ↦ X i ω) n) ∂μ
  have hstep : ∀ n, EV (n + 1) = EV n - q .diagnose * alive μ X n := by
    intro n
    simp only [EV]
    rw [hX.integral_step n V hV, hX.alive_eq, ← integral_const_mul,
      ← integral_sub (hint n V hV) ((hint n I hI).const_mul _)]
    congr 1; funext ω
    simp only [sum_ev]
    rcases size (fun i ↦ X i ω) n with _ | k
    · simp [step, V, I]
    · simp only [step, V, I, Nat.succ_pos, ite_true]
      linear_combination hs + x ^ k * hx
  have h0 : EV 0 = 1 - x := by simp [EV, V, size]
  have hsum : ∀ n, ∑ i ∈ Finset.range n, alive μ X i = (1 - x - EV n) / q .diagnose := by
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih => rw [Finset.sum_range_succ, ih, hstep]; field_simp; ring
  have hEV : Tendsto EV atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n ↦ (1 - q .diagnose) ^ n)
    · intro n; exact integral_nonneg fun ω ↦ (hV' _).1
    · intro n
      refine le_trans ?_ (hgeo n)
      rw [hX.alive_eq]
      exact integral_mono (hint n V hV) (hint n I hI) fun ω ↦ (hV' _).2
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one hge hlt
  rw [hasSum_iff_tendsto_nat_of_nonneg alive_nonneg]
  simp_rw [hsum]
  simpa using (tendsto_const_nhds (x := 1 - x)).sub hEV |>.div_const (q .diagnose)

/-- Mean number of events of type `e`. -/
lemma IsChain.lintegral_count (hX : IsChain μ X q) (hq : ∀ e, 0 ≤ q e) (hs : ∑ e, q e = 1)
    (hd : 0 < q .diagnose) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hx : (1 - q .free) * x = q .trace * x ^ 2 + q .recover) (e : Ev) :
    ∫⁻ ω, count e (fun n ↦ X n ω) ∂μ = ENNReal.ofReal (q e * ((1 - x) / q .diagnose)) := by
  classical
  have hS : ∀ n, MeasurableSet {ω | 0 < size (fun i ↦ X i ω) n ∧ X n ω = e} := fun n ↦
    (hX.meas_size n measurableSet_Ioi).inter (hX.meas n (measurableSet_singleton e))
  have h1 := (hX.hasSum_alive hq hs hd hx0 hx1 hx).mul_left (q e)
  unfold count
  rw [lintegral_tsum]
  · rw [← h1.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg (hq e) (alive_nonneg n)) h1.summable]
    congr 1; funext n
    rw [mul_comm, ← hX.joint_alive n e, ofReal_measureReal, ← lintegral_indicator_one (hS n)]
    congr 1; funext ω
    by_cases h : 0 < size (fun i ↦ X i ω) n ∧ X n ω = e <;> simp [h]
  · intro n
    exact (Measurable.ite (hS n) measurable_const measurable_const).aemeasurable

end TestTrace
