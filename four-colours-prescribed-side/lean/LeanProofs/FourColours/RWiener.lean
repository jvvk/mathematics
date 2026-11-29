import LeanProofs.FourColours.RHerglotz

/-!
# Lemma R, unit R3: Følner averages of characters, the mean, and Wiener's lemma on `ℚ`

* `tendsto_avg_char`: the `F_n`-average of a nontrivial character of `ℚ` tends to `0`.
* `tendsto_avg_fourier`: for a finite measure `σ` on `ℚ̂`, the `F_n`-average of `σ̂` tends to `σ{0}`.
* `wiener_single`, `wiener_pair`: if `σ` has no atoms, the `F_n`-average of `|σ̂(d)|²`, and its average over pairs
  `(d_i, d_j) ∈ F_n²` at `d_i - d_j`, tend to `0`. Both come from one dominated-convergence step on `σ ⊗ σ`, whose
  diagonal is null. (Pair averages replace the difference sets `F_n - F_n` of the prose.)
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Classical

namespace Erdos189Par.RWiener

open RDual RHerglotz

/-- `F_n`-average. -/
noncomputable def avgF (n : ℕ) (f : ℚ → ℂ) : ℂ := (∑ j ∈ JF n, f (pt n j)) / (JF n).card

lemma card_out_le (n : ℕ) (k : ℤ) : (((JF n).filter fun j => j + k ∉ JF n).card : ℝ) ≤ |(k : ℝ)| := by
  have hcompl : ((JF n).filter fun j => j + k ∉ JF n).card ≤ |k|.toNat := by
    rcases le_or_gt 0 k with hk0 | hk0
    · calc ((JF n).filter fun j => j + k ∉ JF n).card ≤ (Finset.Ioc (NF n - k) (NF n)).card := by
            refine Finset.card_le_card fun j hj => ?_
            obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
            simp only [JF, Finset.mem_Icc] at hj1 hj2 ⊢
            simp only [Finset.mem_Ioc]
            constructor
            · by_contra h; push Not at h; exact hj2 ⟨by linarith, by linarith⟩
            · exact hj1.2
        _ = |k|.toNat := by rw [Int.card_Ioc, abs_of_nonneg hk0]; congr 1; ring
    · calc ((JF n).filter fun j => j + k ∉ JF n).card ≤ (Finset.Ico (-NF n) (-NF n - k)).card := by
            refine Finset.card_le_card fun j hj => ?_
            obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
            simp only [JF, Finset.mem_Icc] at hj1 hj2 ⊢
            simp only [Finset.mem_Ico]
            constructor
            · exact hj1.1
            · by_contra h; push Not at h; exact hj2 ⟨by linarith, by linarith⟩
        _ = |k|.toNat := by rw [Int.card_Ico, abs_of_neg hk0]; congr 1; ring
  have h2 : (((JF n).filter fun j => j + k ∉ JF n).card : ℤ) ≤ ((|k|.toNat : ℕ) : ℤ) := by exact_mod_cast hcompl
  rw [Int.toNat_of_nonneg (abs_nonneg k)] at h2
  have : ((((JF n).filter fun j => j + k ∉ JF n).card : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h2
  simpa using this

/-- Shifting the index by `k` moves a sum of terms of norm `≤ 1` by at most `2|k|`. -/
lemma norm_shift_sub_le (n : ℕ) (k : ℤ) {f : ℤ → ℂ} (hf : ∀ j, ‖f j‖ ≤ 1) :
    ‖(∑ j ∈ JF n, f (j + k)) - ∑ j ∈ JF n, f j‖ ≤ 2 * |(k : ℝ)| := by
  have hbij : ∑ j ∈ (JF n).filter (fun j => j + k ∈ JF n), f (j + k) =
      ∑ j ∈ (JF n).filter (fun j => j + -k ∈ JF n), f j := by
    refine Finset.sum_nbij' (fun j => j + k) (fun j => j - k) (fun j hj => ?_) (fun j hj => ?_)
      (fun j _ => by ring) (fun j _ => by ring) (fun j _ => rfl)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨h2, by rwa [show j + k + -k = j by ring]⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨by rwa [sub_eq_add_neg], by rwa [show j - k + k = j by ring]⟩
  rw [← Finset.sum_filter_add_sum_filter_not (JF n) (fun j => j + k ∈ JF n),
    ← Finset.sum_filter_add_sum_filter_not (JF n) (fun j => j + -k ∈ JF n), hbij, add_sub_add_left_eq_sub]
  calc ‖(∑ j ∈ (JF n).filter (fun j => j + k ∉ JF n), f (j + k)) -
        ∑ j ∈ (JF n).filter (fun j => j + -k ∉ JF n), f j‖
      ≤ ‖∑ j ∈ (JF n).filter (fun j => j + k ∉ JF n), f (j + k)‖ +
        ‖∑ j ∈ (JF n).filter (fun j => j + -k ∉ JF n), f j‖ := norm_sub_le _ _
    _ ≤ (((JF n).filter fun j => j + k ∉ JF n).card : ℝ) + (((JF n).filter fun j => j + -k ∉ JF n).card : ℝ) := by
        gcongr
        · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hf (j + k)).trans (by simp))
        · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hf j).trans (by simp))
    _ ≤ |(k : ℝ)| + |((-k : ℤ) : ℝ)| := add_le_add (card_out_le n k) (card_out_le n (-k))
    _ = 2 * |(k : ℝ)| := by push_cast; rw [abs_neg]; ring

lemma norm_ec (t : T) : ‖ec t‖ = 1 := by unfold ec; simp

lemma ec_eq_one_iff (t : T) : ec t = 1 ↔ t = 0 := by
  unfold ec
  constructor
  · intro h
    have : AddCircle.toCircle t = AddCircle.toCircle (0 : T) := by
      rw [AddCircle.toCircle_zero]; exact Subtype.ext h
    exact AddCircle.injective_toCircle one_ne_zero this
  · intro h; rw [h, AddCircle.toCircle_zero]; rfl

/-- **Følner averages of a nontrivial character vanish.** -/
theorem tendsto_avg_char {χ : QD} (hχ : χ ≠ 0) :
    Tendsto (fun n => avgF n fun d => ec (χ.1 d)) atTop (𝓝 0) := by
  obtain ⟨t, ht⟩ : ∃ t, χ.1 t ≠ 0 := by
    by_contra h; push Not at h; exact hχ (Subtype.ext (funext h))
  set c := ec (χ.1 t)
  have hc : c - 1 ≠ 0 := sub_ne_zero.mpr fun h => ht ((ec_eq_one_iff _).mp h)
  have hcpos : 0 < ‖c - 1‖ := norm_pos_iff.mpr hc
  have hbound : ∀ n, t.den ≤ n + 1 → ‖avgF n fun d => ec (χ.1 d)‖ ≤ 2 * |(t : ℝ)| / (‖c - 1‖ * bF n) := by
    intro n hn
    obtain ⟨k, hk, hkabs⟩ := exists_int_mul t hn
    set Ssum := ∑ j ∈ JF n, ec (χ.1 (pt n j))
    have hshift : (∑ j ∈ JF n, ec (χ.1 (pt n (j + k)))) = c * Ssum := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : pt n (j + k) = pt n j + t := by
        unfold pt
        have hb : (bF n : ℚ) ≠ 0 := by exact_mod_cast (bF_pos n).ne'
        push_cast; rw [← hk]; field_simp
      rw [this, eval_add, ec_add, mul_comm]
    have h1 := norm_shift_sub_le n k (f := fun j => ec (χ.1 (pt n j))) fun j => (norm_ec _).le
    rw [hshift, ← sub_one_mul, norm_mul, hkabs] at h1
    have hb : (0 : ℝ) < bF n := by exact_mod_cast bF_pos n
    have hcard := card_JF_pos n
    have hJ : (bF n : ℝ) ^ 2 ≤ (JF n).card := by rw [card_JF]; unfold NF; push_cast; nlinarith
    unfold avgF
    rw [norm_div, Complex.norm_natCast, div_le_div_iff₀ hcard (by positivity)]
    have hS : ‖Ssum‖ ≤ 2 * (|(t : ℝ)| * bF n) / ‖c - 1‖ := by
      rw [le_div_iff₀ hcpos, mul_comm]; exact h1
    calc ‖Ssum‖ * (‖c - 1‖ * bF n) ≤ 2 * (|(t : ℝ)| * bF n) / ‖c - 1‖ * (‖c - 1‖ * bF n) := by gcongr
      _ = 2 * |(t : ℝ)| * (bF n : ℝ) ^ 2 := by field_simp
      _ ≤ 2 * |(t : ℝ)| * (JF n).card := by gcongr
  have hb : Tendsto (fun n : ℕ => (bF n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (Nat.self_le_factorial (n + 1)).trans' (Nat.le_succ n)
  have hlim : Tendsto (fun n : ℕ => 2 * |(t : ℝ)| / (‖c - 1‖ * bF n)) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := 2 * |(t : ℝ)|)).div_atTop ?_
    exact hb.const_mul_atTop hcpos
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop t.den] with n hn
  exact hbound n (by omega)

lemma norm_avgF_le (n : ℕ) {f : ℚ → ℂ} (hf : ∀ d, ‖f d‖ ≤ 1) : ‖avgF n f‖ ≤ 1 := by
  unfold avgF
  rw [norm_div, Complex.norm_natCast, div_le_one (card_JF_pos n)]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hf (pt n j)).trans (by simp))

lemma continuous_avg_ec (n : ℕ) : Continuous fun χ : QD => avgF n fun d => ec (χ.1 d) := by
  unfold avgF
  exact (continuous_finset_sum _ fun j _ => continuous_ec_eval _).div_const _

lemma avgF_one (n : ℕ) : avgF n (fun _ => 1) = 1 := by
  unfold avgF
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self]
  exact_mod_cast (card_JF_pos n).ne'

/-- `F_n`-averages of `e(χ(·))` tend to `1[χ = 0]`. -/
lemma tendsto_avg_ec (χ : QD) :
    Tendsto (fun n => avgF n fun d => ec (χ.1 d)) atTop (𝓝 (if χ = 0 then 1 else 0)) := by
  split_ifs with h
  · subst h
    have : ∀ n, (avgF n fun d => ec ((0 : QD).1 d)) = 1 := fun n => by
      have e : (fun d => ec ((0 : QD).1 d)) = fun _ => 1 := by
        funext d; show ec 0 = 1; unfold ec; rw [AddCircle.toCircle_zero]; rfl
      rw [e, avgF_one]
    simp_rw [this]; exact tendsto_const_nhds
  · exact tendsto_avg_char h

lemma integrable_ec_eval_of (σ : Measure QD) [IsFiniteMeasure σ] (q : ℚ) :
    Integrable (fun χ : QD => ec (χ.1 q)) σ :=
  (continuous_ec_eval q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The mean.** `F_n`-averages of `σ̂` tend to `σ{0}`. -/
theorem tendsto_avg_fourier (σ : Measure QD) [IsFiniteMeasure σ] :
    Tendsto (fun n => avgF n fun d => ∫ χ, ec (χ.1 d) ∂σ) atTop (𝓝 ((σ.real {0} : ℝ) : ℂ)) := by
  have e : ∀ n, (avgF n fun d => ∫ χ, ec (χ.1 d) ∂σ) = ∫ χ, avgF n (fun d => ec (χ.1 d)) ∂σ := by
    intro n
    unfold avgF
    rw [integral_div, integral_finset_sum _ fun j _ => integrable_ec_eval_of σ _]
  simp_rw [e]
  have hlim : ∫ χ, (if χ = 0 then (1 : ℂ) else 0) ∂σ = ((σ.real {0} : ℝ) : ℂ) := by
    have : (fun χ : QD => if χ = 0 then (1 : ℂ) else 0) = ({0} : Set QD).indicator 1 := by
      funext χ; by_cases h : χ = 0 <;> simp [h]
    rw [this, integral_indicator (measurableSet_singleton 0)]
    simp only [Pi.one_apply, setIntegral_const, Complex.real_smul, mul_one]
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (continuous_avg_ec n).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun χ => norm_avgF_le n fun d => (norm_ec _).le)
    (Eventually.of_forall tendsto_avg_ec)

/-- Pair average over `F_n²` at differences. -/
noncomputable def pairAvg (n : ℕ) (f : ℚ → ℂ) : ℂ :=
  (∑ i ∈ JF n, ∑ j ∈ JF n, f (pt n i - pt n j)) / ((JF n).card : ℂ) ^ 2

/-- **Diagonal step.** For an atomless finite `σ` and kernels `K_n → 1[· = 0]` bounded by `1`,
`∫∫ K_n(χ - ψ) dσ dσ → 0`. -/
theorem tendsto_diag {σ : Measure QD} [IsFiniteMeasure σ] (hσ : ∀ χ, σ {χ} = 0) {K : ℕ → QD → ℂ}
    (hKc : ∀ n, Continuous (K n)) (hK1 : ∀ n η, ‖K n η‖ ≤ 1)
    (hKlim : ∀ η, Tendsto (fun n => K n η) atTop (𝓝 (if η = 0 then 1 else 0))) :
    Tendsto (fun n => ∫ p, K n (p.1 - p.2) ∂(σ.prod σ)) atTop (𝓝 0) := by
  have hD : MeasurableSet {p : QD × QD | p.1 - p.2 = 0} :=
    (isClosed_eq (continuous_fst.sub continuous_snd) continuous_const).measurableSet
  have hnull : (σ.prod σ) {p : QD × QD | p.1 - p.2 = 0} = 0 := by
    rw [Measure.prod_apply hD]
    refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_)
    have : Prod.mk x ⁻¹' {p : QD × QD | p.1 - p.2 = 0} = {x} := by
      ext y; simp [sub_eq_zero, eq_comm]
    simp [this, hσ]
  have hlim : ∫ p, (if p.1 - p.2 = 0 then (1 : ℂ) else 0) ∂(σ.prod σ) = 0 := by
    have : (fun p : QD × QD => if p.1 - p.2 = 0 then (1 : ℂ) else 0) = {p : QD × QD | p.1 - p.2 = 0}.indicator 1 := by
      funext p; by_cases h : p.1 - p.2 = 0 <;> simp [h]
    rw [this, integral_indicator hD]
    simp only [Pi.one_apply, setIntegral_const, measureReal_def, hnull, ENNReal.toReal_zero, zero_smul]
  rw [← hlim]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((hKc n).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
    (integrable_const 1) (fun n => Eventually.of_forall fun p => hK1 n _)
    (Eventually.of_forall fun p => hKlim (p.1 - p.2))

lemma sq_fourier (σ : Measure QD) [IsFiniteMeasure σ] (d : ℚ) :
    (((‖∫ χ, ec (χ.1 d) ∂σ‖ ^ 2 : ℝ)) : ℂ) = ∫ p, ec ((p.1 - p.2).1 d) ∂(σ.prod σ) := by
  have e : (fun p : QD × QD => ec ((p.1 - p.2).1 d)) = fun p => ec (p.1.1 d) * conj (ec (p.2.1 d)) := by
    funext p
    show ec (p.1.1 d - p.2.1 d) = _
    rw [conj_ec, sub_eq_add_neg, ec_add]
  rw [e, integral_prod_mul (fun χ : QD => ec (χ.1 d)) (fun ψ : QD => conj (ec (ψ.1 d))), integral_conj,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma integrable_ec_diff (σ : Measure QD) [IsFiniteMeasure σ] (q : ℚ) :
    Integrable (fun p : QD × QD => ec ((p.1 - p.2).1 q)) (σ.prod σ) :=
  ((continuous_ec_eval _).comp (continuous_fst.sub continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **Wiener on `ℚ`, single averages.** -/
theorem wiener_single {σ : Measure QD} [IsFiniteMeasure σ] (hσ : ∀ χ, σ {χ} = 0) :
    Tendsto (fun n => avgF n fun d => (((‖∫ χ, ec (χ.1 d) ∂σ‖ ^ 2 : ℝ)) : ℂ)) atTop (𝓝 0) := by
  have e : ∀ n, (avgF n fun d => (((‖∫ χ, ec (χ.1 d) ∂σ‖ ^ 2 : ℝ)) : ℂ)) =
      ∫ p, avgF n (fun d => ec ((p.1 - p.2).1 d)) ∂(σ.prod σ) := by
    intro n
    unfold avgF
    simp_rw [sq_fourier]
    rw [integral_div]
    congr 1
    exact (integral_finset_sum _ fun j _ => integrable_ec_diff σ (pt n j)).symm
  simp_rw [e]
  exact tendsto_diag hσ (K := fun n η => avgF n fun d => ec (η.1 d)) continuous_avg_ec
    (fun n η => norm_avgF_le n fun d => (norm_ec _).le) tendsto_avg_ec

lemma pair_sum_eq (n : ℕ) (η : QD) :
    (∑ i ∈ JF n, ∑ j ∈ JF n, ec (η.1 (pt n i - pt n j))) =
      (((‖∑ i ∈ JF n, ec (η.1 (pt n i))‖ ^ 2 : ℝ)) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [eval_sub, conj_ec, sub_eq_add_neg, ec_add]

/-- **Wiener on `ℚ`, pair averages.** -/
theorem wiener_pair {σ : Measure QD} [IsFiniteMeasure σ] (hσ : ∀ χ, σ {χ} = 0) :
    Tendsto (fun n => pairAvg n fun d => (((‖∫ χ, ec (χ.1 d) ∂σ‖ ^ 2 : ℝ)) : ℂ)) atTop (𝓝 0) := by
  set K : ℕ → QD → ℂ := fun n η => (((‖avgF n fun d => ec (η.1 d)‖ ^ 2 : ℝ)) : ℂ)
  have e : ∀ n, (pairAvg n fun d => (((‖∫ χ, ec (χ.1 d) ∂σ‖ ^ 2 : ℝ)) : ℂ)) = ∫ p, K n (p.1 - p.2) ∂(σ.prod σ) := by
    intro n
    unfold pairAvg
    simp_rw [sq_fourier]
    have h2 : (∑ i ∈ JF n, ∑ j ∈ JF n, ∫ p, ec ((p.1 - p.2).1 (pt n i - pt n j)) ∂(σ.prod σ)) =
        ∫ p, ∑ i ∈ JF n, ∑ j ∈ JF n, ec ((p.1 - p.2).1 (pt n i - pt n j)) ∂(σ.prod σ) := by
      rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => integrable_ec_diff σ _]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (integral_finset_sum _ fun j _ => integrable_ec_diff σ _).symm
    rw [h2, ← integral_div]
    congr 1; funext p
    simp only [K, avgF]
    rw [pair_sum_eq, norm_div, Complex.norm_natCast, div_pow]
    push_cast; ring
  simp_rw [e]
  refine tendsto_diag hσ (K := K) (fun n => ?_) (fun n η => ?_) (fun η => ?_)
  · exact Complex.continuous_ofReal.comp ((continuous_avg_ec n).norm.pow 2)
  · simp only [K, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm]
    exact pow_le_one₀ (norm_nonneg _) (norm_avgF_le n fun d => (norm_ec _).le)
  · have h := ((continuous_norm.tendsto _).comp (tendsto_avg_ec η)).pow 2
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h
    have hval : (((‖(if η = 0 then (1 : ℂ) else 0)‖ ^ 2 : ℝ)) : ℂ) = if η = 0 then 1 else 0 := by
      by_cases hη : η = 0 <;> simp [hη]
    rw [hval] at h2
    exact h2

end Erdos189Par.RWiener
