import LeanProofs.FourColours.RCondition

/-!
# Lemma R track, unit R7c: arbitrary 3-colourings of the plane (L23)

**Theorem (`three_colour`).** For every colouring `c : ℝ² → Fin 3` (no measurability) and all `A : Fin 3 → ℝ`, some
colour `k` has a parallelogram `{(x,y), (x+d,y), (x',y'), (x'+d,y')}` with a horizontal side, `d ≠ 0` and
`d (y' - y) = A k`, all four vertices of colour `k`. Only Kneser's theorem is assumed (`KneserOpen`).

Proof (Codex round 12, without the scalings: Fable round 13). Restrict to the countable grid
`ℚ × ℚ³ ∋ (x, q) ↦ (x, ∑ q_i A_i)`: colour-`k` pairs at distance `d` on rows `q` and `q + e_k/d` are forbidden.
The avoiding colourings form a compact metrizable, standard Borel space `Ω`; Krylov–Bogolyubov, once per
coordinate, gives a probability `μ` invariant under all four coordinate shifts. For the pair events `B k d`:
`μ(B k d) ≤ 1/2` (`d ≠ 0`: `B k d` and its shift by `e_k/d` are disjoint), while the conditional count (R7b) gives
`liminf avg μ(B k d) ≥ ∫ min(2β_k, 1)`. Heavy points `β_k > 1/2` are null (translates by `n e_k` are disjoint).
Summing over the three colours: `2 = ∫ ∑_k 2β_k ≤ 3/2`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace Erdos189Par.ThreeColour

open RHerglotz RCore RDynamics RInvariant RCondition

/-- Grid points `(x, q)`, standing for `(x, ∑ q_i A_i)`. -/
abbrev Pt := ℚ × (Fin 3 → ℚ)

/-- Colourings of the grid. -/
abbrev Col := Pt → Fin 3

/-- No colour-`k` pairs at horizontal distance `d` on rows `q` and `q + e_k / d`. -/
def AvoidK (k : Fin 3) (ω : Col) : Prop :=
  ∀ (x x' d : ℚ) (q : Fin 3 → ℚ), d ≠ 0 →
    ¬ (ω (x, q) = k ∧ ω (x + d, q) = k ∧ ω (x', q + Pi.single k d⁻¹) = k ∧ ω (x' + d, q + Pi.single k d⁻¹) = k)

/-- The avoiding colourings. -/
def avoidSet : Set Col := {ω | ∀ k, AvoidK k ω}

lemma isOpen_eval (p : Pt) (k : Fin 3) : IsOpen {ω : Col | ω p = k} := by
  show IsOpen ((fun ω : Col => ω p) ⁻¹' {k})
  exact (isOpen_discrete ({k} : Set (Fin 3))).preimage (continuous_apply (A := fun _ : Pt => Fin 3) p)

lemma isClosed_avoidSet : IsClosed avoidSet := by
  have e : avoidSet = ⋂ (k : Fin 3) (x : ℚ) (x' : ℚ) (d : ℚ) (q : Fin 3 → ℚ) (_ : d ≠ 0),
      ({ω : Col | ω (x, q) = k} ∩ ({ω | ω (x + d, q) = k} ∩ ({ω | ω (x', q + Pi.single k d⁻¹) = k} ∩
        {ω | ω (x' + d, q + Pi.single k d⁻¹) = k})))ᶜ := by
    ext ω
    simp only [avoidSet, AvoidK, mem_iInter, mem_compl_iff, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  refine isClosed_iInter fun k => isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_iInter fun d =>
    isClosed_iInter fun q => isClosed_iInter fun _ => ?_
  exact ((isOpen_eval _ _).inter ((isOpen_eval _ _).inter ((isOpen_eval _ _).inter (isOpen_eval _ _)))).isClosed_compl

/-- The space of avoiding colourings. -/
abbrev Ω := ↥avoidSet

instance : CompactSpace Ω := isCompact_iff_compactSpace.mp isClosed_avoidSet.isCompact

instance : StandardBorelSpace Ω := isClosed_avoidSet.measurableSet.standardBorel

/-! ### Shifts -/

/-- Shift of a colouring. -/
def shc (v : Pt) (ω : Col) : Col := fun p => ω (p + v)

lemma avoid_shc {ω : Col} (h : ω ∈ avoidSet) (v : Pt) : shc v ω ∈ avoidSet := by
  obtain ⟨v₁, v₂⟩ := v
  intro k x x' d q hd ⟨h1, h2, h3, h4⟩
  simp only [shc, Prod.mk_add_mk] at h1 h2 h3 h4
  refine h k (x + v₁) (x' + v₁) d (q + v₂) hd ⟨h1, ?_, ?_, ?_⟩
  · rwa [show x + v₁ + d = x + d + v₁ by ring]
  · rwa [show q + v₂ + Pi.single k d⁻¹ = q + Pi.single k d⁻¹ + v₂ by abel]
  · rwa [show x' + v₁ + d = x' + d + v₁ by ring, show q + v₂ + Pi.single k d⁻¹ = q + Pi.single k d⁻¹ + v₂ by abel]

/-- Shift on `Ω`. -/
def sh (v : Pt) (ω : Ω) : Ω := ⟨shc v ω.1, avoid_shc ω.2 v⟩

lemma sh_val (v : Pt) (ω : Ω) (p : Pt) : (sh v ω).1 p = ω.1 (p + v) := rfl

lemma sh_sh (v w : Pt) (ω : Ω) : sh v (sh w ω) = sh (v + w) ω :=
  Subtype.ext (funext fun p => by show ω.1 (p + v + w) = ω.1 (p + (v + w)); rw [add_assoc])

lemma sh_comm (v w : Pt) (ω : Ω) : sh v (sh w ω) = sh w (sh v ω) := by rw [sh_sh, sh_sh, add_comm]

lemma sh_zero (ω : Ω) : sh 0 ω = ω := Subtype.ext (funext fun p => by show ω.1 (p + 0) = ω.1 p; rw [add_zero])

lemma continuous_sh (v : Pt) : Continuous (sh v) := by
  unfold sh shc
  exact Continuous.subtype_mk (continuous_pi fun p =>
    (continuous_apply (A := fun _ : Pt => Fin 3) (p + v)).comp continuous_subtype_val) _

lemma sh_hor_add (a b : ℚ) (ω : Ω) : sh (a + b, 0) ω = sh (a, 0) (sh (b, 0) ω) := by
  rw [sh_sh, Prod.mk_add_mk, add_zero]

lemma sh_ver_add (i : Fin 3) (a b : ℚ) (ω : Ω) :
    sh (0, Pi.single i (a + b)) ω = sh (0, Pi.single i a) (sh (0, Pi.single i b) ω) := by
  rw [sh_sh, Prod.mk_add_mk, add_zero, Pi.single_add]

/-- The horizontal action. -/
instance : AddAction ℚ Ω where
  vadd d ω := sh (d, 0) ω
  zero_vadd ω := by show sh (0, 0) ω = ω; rw [Prod.mk_zero_zero, sh_zero]
  add_vadd a b ω := sh_hor_add a b ω

lemma vadd_val (d : ℚ) (ω : Ω) (p : Pt) : (d +ᵥ ω).1 p = ω.1 (p + (d, 0)) := rfl

instance : MeasurableConstVAdd ℚ Ω := ⟨fun d => (continuous_sh (d, 0)).measurable⟩

/-! ### An invariant measure -/

theorem exists_inv (ω₀ : Ω) : ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ (∀ d : ℚ, μ.map (sh (d, 0)) = μ) ∧
    ∀ (i : Fin 3) (t : ℚ), μ.map (sh (0, Pi.single i t)) = μ := by
  have hc : ∀ v w : Pt, Continuous (sh v) ∧ ∀ (ω : Ω), sh v (sh w ω) = sh w (sh v ω) :=
    fun v w => ⟨continuous_sh v, sh_comm v w⟩
  obtain ⟨μ₁, h₁p, h₁, -⟩ := kb (fun d => sh (d, 0)) (fun d => continuous_sh _) sh_hor_add (Measure.dirac ω₀)
  obtain ⟨μ₂, h₂p, h₂, h₂S⟩ := kb (fun t => sh (0, Pi.single 0 t)) (fun t => continuous_sh _) (sh_ver_add 0) μ₁
  have h₂h : ∀ d : ℚ, μ₂.map (sh (d, 0)) = μ₂ := fun d =>
    h₂S _ (continuous_sh _) (fun t ω => (sh_comm _ _ ω)) (h₁ d)
  obtain ⟨μ₃, h₃p, h₃, h₃S⟩ := kb (fun t => sh (0, Pi.single 1 t)) (fun t => continuous_sh _) (sh_ver_add 1) μ₂
  have h₃h : ∀ d : ℚ, μ₃.map (sh (d, 0)) = μ₃ := fun d =>
    h₃S _ (continuous_sh _) (fun t ω => (sh_comm _ _ ω)) (h₂h d)
  have h₃0 : ∀ t : ℚ, μ₃.map (sh (0, Pi.single 0 t)) = μ₃ := fun t =>
    h₃S _ (continuous_sh _) (fun s ω => (sh_comm _ _ ω)) (h₂ t)
  obtain ⟨μ₄, h₄p, h₄, h₄S⟩ := kb (fun t => sh (0, Pi.single 2 t)) (fun t => continuous_sh _) (sh_ver_add 2) μ₃
  refine ⟨μ₄, h₄p, fun d => h₄S _ (continuous_sh _) (fun t ω => (sh_comm _ _ ω)) (h₃h d), fun i t => ?_⟩
  fin_cases i
  · exact h₄S _ (continuous_sh _) (fun s ω => (sh_comm _ _ ω)) (h₃0 t)
  · exact h₄S _ (continuous_sh _) (fun s ω => (sh_comm _ _ ω)) (h₃ t)
  · exact h₄ t

/-! ### Events -/

/-- The origin has colour `k`. -/
def E (k : Fin 3) : Set Ω := {ω | ω.1 (0, 0) = k}

/-- A colour-`k` pair at horizontal distance `d` on row `0`. -/
def B (k : Fin 3) (d : ℚ) : Set Ω := {ω | ∃ x : ℚ, ω.1 (x, 0) = k ∧ ω.1 (x + d, 0) = k}

lemma measurable_eval (p : Pt) : Measurable fun ω : Ω => ω.1 p :=
  ((continuous_apply p).comp continuous_subtype_val).measurable

lemma measurableSet_E (k : Fin 3) : MeasurableSet (E k) := measurable_eval _ (measurableSet_singleton k)

lemma measurableSet_B (k : Fin 3) (d : ℚ) : MeasurableSet (B k d) := by
  have e : B k d = ⋃ x : ℚ, ((fun ω : Ω => ω.1 (x, 0)) ⁻¹' {k} ∩ (fun ω : Ω => ω.1 (x + d, 0)) ⁻¹' {k}) := by
    ext ω; simp [B]
  rw [e]
  exact MeasurableSet.iUnion fun x =>
    (measurable_eval _ (measurableSet_singleton k)).inter (measurable_eval _ (measurableSet_singleton k))

lemma B_inv (k : Fin 3) (d y : ℚ) : (fun ω : Ω => y +ᵥ ω) ⁻¹' B k d = B k d := by
  ext ω
  simp only [mem_preimage, B, mem_ofPred_eq, vadd_val, Prod.mk_add_mk, add_zero]
  constructor
  · rintro ⟨x, h1, h2⟩
    exact ⟨x + y, h1, by rwa [show x + y + d = x + d + y by ring]⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨x - y, by rwa [sub_add_cancel], by rwa [show x - y + d + y = x + d by ring]⟩

lemma E_sub_B (k : Fin 3) (d : ℚ) : E k ∩ tr (E k) d ⊆ B k d := by
  rintro ω ⟨h1, h2⟩
  refine ⟨0, h1, ?_⟩
  simp only [tr, E, mem_preimage, mem_ofPred_eq, vadd_val, Prod.mk_add_mk, zero_add, add_zero] at h2
  rwa [zero_add]

/-! ### The two bounds -/

section Bounds

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

lemma B_le_half (hver : ∀ (i : Fin 3) (t : ℚ), μ.map (sh (0, Pi.single i t)) = μ) (k : Fin 3) {d : ℚ}
    (hd : d ≠ 0) : μ.real (B k d) ≤ 1 / 2 := by
  have hdisj : Disjoint (B k d) ((sh (0, Pi.single k d⁻¹)) ⁻¹' B k d) := by
    rw [Set.disjoint_left]
    rintro ω ⟨x, h1, h2⟩ ⟨x', h3, h4⟩
    simp only [sh_val, Prod.mk_add_mk, add_zero, zero_add] at h3 h4
    exact ω.2 k x x' d 0 hd ⟨h1, h2, by rwa [zero_add], by rwa [zero_add]⟩
  have hm : MeasurableSet ((sh (0, Pi.single k d⁻¹)) ⁻¹' B k d) :=
    (continuous_sh _).measurable (measurableSet_B k d)
  have hpre : μ.real ((sh (0, Pi.single k d⁻¹)) ⁻¹' B k d) = μ.real (B k d) := by
    rw [measureReal_def, ← Measure.map_apply (continuous_sh _).measurable (measurableSet_B k d), hver,
      ← measureReal_def]
  have hu := measureReal_union (μ := μ) hdisj hm
  have := measureReal_le_one (μ := μ) (s := B k d ∪ (sh (0, Pi.single k d⁻¹)) ⁻¹' B k d)
  linarith

lemma tendsto_avg_zero : Tendsto (fun n => avgR n fun d => if d = 0 then (1 : ℝ) else 0) atTop (𝓝 0) := by
  have e : ∀ n, (avgR n fun d => if d = 0 then (1 : ℝ) else 0) = 1 / (JF n).card := by
    intro n
    unfold avgR
    congr 1
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [pt]
    · intro j _ hj
      show (if pt n j = 0 then (1 : ℝ) else 0) = 0
      rw [if_neg]
      intro h
      apply hj
      unfold pt at h
      have hb : (bF n : ℚ) ≠ 0 := by exact_mod_cast (bF_pos n).ne'
      rcases div_eq_zero_iff.mp h with h | h
      · exact_mod_cast h
      · exact absurd h hb
    · intro h
      exfalso; apply h
      simp only [JF, Finset.mem_Icc]
      constructor <;> simp [NF]
  simp_rw [e]
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n => ?_) tendsto_bF)
  have hb : (1 : ℝ) ≤ bF n := by exact_mod_cast bF_pos n
  rw [card_JF]; unfold NF; push_cast; nlinarith

variable [Nonempty Ω] [VAddInvariantMeasure ℚ Ω μ]

lemma int_phi_le (hK : KneserOpen) (hver : ∀ (i : Fin 3) (t : ℚ), μ.map (sh (0, Pi.single i t)) = μ)
    (k : Fin 3) : ∫ ω, min (2 * (cm μ ω).real (E k)) 1 ∂μ ≤ 1 / 2 := by
  obtain ⟨hlow, -⟩ := cond_count μ hK (measurableSet_E k) (B k) (measurableSet_B k) (B_inv k) (E_sub_B k)
  have hup : ∀ n, (avgR n fun d => μ.real (B k d)) ≤
      1 / 2 + avgR n (fun d => if d = 0 then (1 : ℝ) else 0) := by
    intro n
    have e : (1 / 2 : ℝ) + avgR n (fun d => if d = 0 then (1 : ℝ) else 0) =
        avgR n fun d => 1 / 2 + if d = 0 then (1 : ℝ) else 0 := by
      rw [avgR_add n (fun _ => (1 / 2 : ℝ)), avgR_const]
    rw [e]
    refine avgR_mono n fun d => ?_
    by_cases hd : d = 0
    · rw [if_pos hd]
      have := measureReal_le_one (μ := μ) (s := B k d)
      linarith
    · rw [if_neg hd, add_zero]; exact B_le_half μ hver k hd
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hlim : Tendsto (fun n => 1 / 2 + avgR n fun d => if d = 0 then (1 : ℝ) else 0) atTop (𝓝 (1 / 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_avg_zero)
  rw [add_zero] at hlim
  have := ge_of_tendsto hlim ((hlow δ hδ).mono fun n hn => hn.trans (hup n))
  linarith

lemma heavy_null (hK : KneserOpen) (hver : ∀ (i : Fin 3) (t : ℚ), μ.map (sh (0, Pi.single i t)) = μ)
    (k : Fin 3) : μ {ω | 1 / 2 < (cm μ ω).real (E k)} = 0 := by
  set H := {ω : Ω | 1 / 2 < (cm μ ω).real (E k)} with hH
  have hHm : MeasurableSet H := measurableSet_lt measurable_const (measurable_cm_real μ (measurableSet_E k))
  obtain ⟨-, hheavy⟩ := cond_count μ hK (measurableSet_E k) (B k) (measurableSet_B k) (B_inv k) (E_sub_B k)
  have hG : ∀ n : ℕ, μ ((sh (0, (Pi.single k (n : ℚ) : Fin 3 → ℚ))) ⁻¹' H) = μ H := fun n => by
    rw [← Measure.map_apply (continuous_sh _).measurable hHm, hver]
  have hdisj : ∀ n m : ℕ, n < m →
      μ ((sh (0, (Pi.single k (n : ℚ) : Fin 3 → ℚ))) ⁻¹' H ∩ (sh (0, (Pi.single k (m : ℚ) : Fin 3 → ℚ))) ⁻¹' H) = 0 := by
    intro n m hnm
    have hmn : (0 : ℚ) < (m : ℚ) - n := by
      have : (n : ℚ) < m := by exact_mod_cast hnm
      linarith
    set d : ℚ := 1 / ((m : ℚ) - n)
    have hd : d ≠ 0 := by positivity
    have hdinv : d⁻¹ = (m : ℚ) - n := by simp [d]
    have a1 := ae_of_ae_map (continuous_sh (0, (Pi.single k (n : ℚ) : Fin 3 → ℚ))).aemeasurable
      (p := fun ω => ω ∈ H → ω ∈ B k d) (by rw [hver]; exact hheavy d)
    have a2 := ae_of_ae_map (continuous_sh (0, (Pi.single k (m : ℚ) : Fin 3 → ℚ))).aemeasurable
      (p := fun ω => ω ∈ H → ω ∈ B k d) (by rw [hver]; exact hheavy d)
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [a1, a2] with ω h1 h2
    rintro ⟨hn, hm⟩
    obtain ⟨x, hx1, hx2⟩ := h1 hn
    obtain ⟨x', hx3, hx4⟩ := h2 hm
    simp only [sh_val, Prod.mk_add_mk, add_zero, zero_add] at hx1 hx2 hx3 hx4
    have hq : (Pi.single k (n : ℚ) : Fin 3 → ℚ) + Pi.single k d⁻¹ = (Pi.single k (m : ℚ) : Fin 3 → ℚ) := by
      rw [hdinv, ← Pi.single_add]; congr 1; ring
    exact ω.2 k x x' d ((Pi.single k (n : ℚ) : Fin 3 → ℚ)) hd ⟨hx1, hx2, by rwa [hq], by rwa [hq]⟩
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * μ H ≤ 1 := by
    intro N
    have hu := measure_biUnion_finset₀ (μ := μ) (s := Finset.range N)
      (f := fun n : ℕ => (sh (0, (Pi.single k (n : ℚ) : Fin 3 → ℚ))) ⁻¹' H) ?_ ?_
    · rw [Finset.sum_congr rfl (fun n _ => hG n), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hu
      rw [← hu]; exact prob_le_one
    · intro n _ m _ hnm
      rcases lt_or_gt_of_ne hnm with h | h
      · exact hdisj n m h
      · show μ (_ ∩ _) = 0
        rw [inter_comm]; exact hdisj m n h
    · intro n _
      exact ((continuous_sh _).measurable hHm).nullMeasurableSet
  by_contra hpos
  obtain ⟨N, hNlt⟩ := ENNReal.exists_nat_mul_gt hpos ENNReal.one_ne_top
  exact absurd (hN N) (not_le.mpr hNlt)

end Bounds

/-- **No invariant measure on the avoiding colourings.** -/
theorem no_invariant (hK : KneserOpen) [Nonempty Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hhor : ∀ d : ℚ, μ.map (sh (d, 0)) = μ) (hver : ∀ (i : Fin 3) (t : ℚ), μ.map (sh (0, Pi.single i t)) = μ) :
    False := by
  have : VAddInvariantMeasure ℚ Ω μ := ⟨fun c s hs => by
    show μ ((sh (c, 0)) ⁻¹' s) = μ s
    rw [← Measure.map_apply (continuous_sh _).measurable hs, hhor]⟩
  set β : Fin 3 → Ω → ℝ := fun k ω => (cm μ ω).real (E k) with hβ
  have hsum : ∀ ω, ∑ k, β k ω = 1 := by
    intro ω
    have hd : (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint E := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro ω' h1 h2
      exact hij (h1.symm.trans h2)
    have h := measureReal_biUnion_finset (μ := cm μ ω) hd (fun k _ => measurableSet_E k)
    have hU : (⋃ k ∈ (Finset.univ : Finset (Fin 3)), E k) = univ := by
      ext ω'; simp [E]
    rw [hU, probReal_univ] at h
    exact h.symm
  have hnull : ∀ k, ∀ᵐ ω ∂μ, β k ω ≤ 1 / 2 := fun k => by
    have h := heavy_null μ hK hver k
    rw [measure_eq_zero_iff_ae_notMem] at h
    filter_upwards [h] with ω hω
    simpa [hβ, not_lt] using hω
  have hae : ∀ᵐ ω ∂μ, ∑ k, min (2 * β k ω) 1 = 2 := by
    filter_upwards [hnull 0, hnull 1, hnull 2] with ω h0 h1 h2
    have hs := hsum ω
    rw [Fin.sum_univ_three] at hs ⊢
    rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith
  have hint : ∀ k, Integrable (fun ω => min (2 * β k ω) 1) μ := fun k =>
    (integrable_const (1 : ℝ)).mono'
      (((measurable_cm_real μ (measurableSet_E k)).const_mul 2).min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        have h0 := measureReal_nonneg (μ := cm μ ω) (s := E k)
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · exact le_trans (by norm_num) (le_min (by simp only [hβ]; linarith) zero_le_one)
        · exact min_le_right _ _)
  have h2 : ∫ ω, ∑ k, min (2 * β k ω) 1 ∂μ = 2 := by
    rw [integral_congr_ae hae]; simp
  rw [integral_finsetSum _ fun k _ => hint k, Fin.sum_univ_three] at h2
  have := int_phi_le μ hK hver
  simp only [hβ] at h2
  linarith [this 0, this 1, this 2]

/-- **Arbitrary 3-colourings (L23).** -/
theorem three_colour (hK : KneserOpen) (c : ℝ × ℝ → Fin 3) (A : Fin 3 → ℝ) :
    ∃ (k : Fin 3) (x y x' y' d : ℝ), d ≠ 0 ∧ d * (y' - y) = A k ∧
      c (x, y) = k ∧ c (x + d, y) = k ∧ c (x', y') = k ∧ c (x' + d, y') = k := by
  by_contra hno
  push Not at hno
  set ω₀ : Col := fun p => c ((p.1 : ℝ), ∑ i, (p.2 i : ℝ) * A i) with hω₀
  have h0 : ω₀ ∈ avoidSet := by
    intro k x x' d q hd ⟨h1, h2, h3, h4⟩
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
    have hA : (d : ℝ) * ((∑ i, (((q + (Pi.single k d⁻¹ : Fin 3 → ℚ)) i : ℚ) : ℝ) * A i) - ∑ i, (q i : ℝ) * A i) = A k := by
      simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, add_sub_cancel_left]
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp)]
      simp only [Pi.single_eq_same, Rat.cast_inv]
      field_simp
    refine hno k x (∑ i, (q i : ℝ) * A i) x' (∑ i, (((q + (Pi.single k d⁻¹ : Fin 3 → ℚ)) i : ℚ) : ℝ) * A i) d hd' hA
      h1 ?_ h3 ?_
    · simpa [hω₀, Rat.cast_add] using h2
    · simpa [hω₀, Rat.cast_add] using h4
  have : Nonempty Ω := ⟨⟨ω₀, h0⟩⟩
  obtain ⟨μ, hμ, hh, hv⟩ := exists_inv ⟨ω₀, h0⟩
  exact no_invariant hK μ hh hv

end Erdos189Par.ThreeColour
