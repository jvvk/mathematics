import LeanProofs.FourColours.RDual

/-!
# Lemma R, unit R2: Følner sets of `ℚ` and the Herglotz representation

* Følner sets `F_n = {j / b_n : |j| ≤ b_n²}`, `b_n = (n + 1)!`, indexed by `j ∈ JF n`. For each `d ∈ ℚ` the number
  `cnt n d` of index pairs with `x_i - x_j = d` satisfies `cnt n d / |F_n| → 1`.
* `herglotz`: a real, even, positive-definite `r : ℚ → ℝ` is `r(d) = ∫ e(χ(d)) dσ(χ)` for a finite measure `σ` on
  `ℚ̂`. No Bochner–Weil theorem is assumed: `σ` is a cluster point of the Fejér measures
  `h_n(χ) dHaar`, `h_n(χ) = |F_n|⁻¹ Σ_{i,j} r(x_i - x_j) Re e(χ(x_j - x_i)) ≥ 0`.
-/

open MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace Erdos189Par.RHerglotz

open RDual

/-- Denominator `b_n = (n + 1)!`. -/
def bF (n : ℕ) : ℕ := (n + 1).factorial

lemma bF_pos (n : ℕ) : 0 < bF n := Nat.factorial_pos _

/-- Half-width `N_n = b_n²`. -/
def NF (n : ℕ) : ℤ := (bF n : ℤ) ^ 2

/-- Index set `[-N_n, N_n]`. -/
def JF (n : ℕ) : Finset ℤ := Finset.Icc (-NF n) (NF n)

/-- The point `j / b_n`. -/
def pt (n : ℕ) (j : ℤ) : ℚ := j / bF n

lemma card_JF (n : ℕ) : ((JF n).card : ℝ) = 2 * (NF n : ℝ) + 1 := by
  unfold JF
  rw [Int.card_Icc]
  have h0 : 0 ≤ NF n := by unfold NF; positivity
  have h : (((NF n + 1 - -NF n).toNat : ℤ)) = 2 * NF n + 1 := by
    rw [Int.toNat_of_nonneg (by linarith)]; ring
  have : (((NF n + 1 - -NF n).toNat : ℕ) : ℝ) = ((2 * NF n + 1 : ℤ) : ℝ) := by exact_mod_cast h
  rw [this]; push_cast; ring

lemma card_JF_pos (n : ℕ) : (0 : ℝ) < (JF n).card := by
  rw [card_JF]; have : (0 : ℝ) ≤ NF n := by unfold NF; positivity
  linarith

/-- Index pairs at difference `d`. -/
def cnt (n : ℕ) (d : ℚ) : ℕ := ((JF n ×ˢ JF n).filter fun p => pt n p.1 - pt n p.2 = d).card

lemma pt_injective (n : ℕ) : Function.Injective (pt n) := by
  intro i j h
  unfold pt at h
  have hb : (bF n : ℚ) ≠ 0 := by exact_mod_cast (bF_pos n).ne'
  have := (div_left_inj' hb).mp h
  exact_mod_cast this

lemma cnt_le (n : ℕ) (d : ℚ) : cnt n d ≤ (JF n).card := by
  unfold cnt
  refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hq
    have h1 : pt n p.1 = pt n q.1 := by
      have := hp.2; have := hq.2; simp only at h; rw [h] at *; linarith
    exact Prod.ext (pt_injective n h1) h

/-- `d · b_n` is an integer once `n + 1 ≥ den d`. -/
lemma exists_int_mul (d : ℚ) {n : ℕ} (hn : d.den ≤ n + 1) : ∃ k : ℤ, (d * bF n : ℚ) = k ∧
    |(k : ℝ)| = |(d : ℝ)| * bF n := by
  have hdvd : d.den ∣ bF n := Nat.dvd_factorial d.den_pos hn
  obtain ⟨m, hm⟩ := hdvd
  refine ⟨d.num * m, ?_, ?_⟩
  · rw [hm]; push_cast
    nth_rewrite 1 [← Rat.num_div_den d]
    have : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_pos.ne'
    field_simp
  · have hq : ((d.num * m : ℤ) : ℚ) = d * bF n := by
      rw [hm]; push_cast; nth_rewrite 2 [← Rat.num_div_den d]
      have : (d.den : ℚ) ≠ 0 := by exact_mod_cast d.den_pos.ne'
      field_simp
    have hr : ((d.num * m : ℤ) : ℝ) = (d : ℝ) * bF n := by exact_mod_cast hq
    rw [hr, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ bF n)]

lemma cnt_ge (d : ℚ) {n : ℕ} (hn : d.den ≤ n + 1) :
    ((JF n).card : ℝ) - |(d : ℝ)| * bF n ≤ cnt n d := by
  obtain ⟨k, hk, hkabs⟩ := exists_int_mul d hn
  -- the pairs `(j + k, j)`
  set A := (JF n).filter fun j => j + k ∈ JF n
  have hinj : A.card ≤ cnt n d := by
    unfold cnt
    refine Finset.card_le_card_of_injOn (fun j => (j + k, j)) (fun j hj => ?_) (fun i _ j _ h => ?_)
    · obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj2, hj1⟩, ?_⟩
      show pt n (j + k) - pt n j = d
      unfold pt
      have hb : (bF n : ℚ) ≠ 0 := by exact_mod_cast (bF_pos n).ne'
      push_cast
      rw [← hk]; field_simp; ring
    · exact (Prod.ext_iff.mp h).2
  -- `|A| ≥ |JF| - |k|`
  have hA : ((JF n).card : ℝ) - |(k : ℝ)| ≤ A.card := by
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
    have hsplit := Finset.card_filter_add_card_filter_not (s := JF n) (fun j => j + k ∈ JF n)
    have hc : (((JF n).filter fun j => j + k ∉ JF n).card : ℝ) ≤ |(k : ℝ)| := by
      have h1 : (((JF n).filter fun j => j + k ∉ JF n).card : ℤ) ≤ |k| := by
        have h2 : (((JF n).filter fun j => j + k ∉ JF n).card : ℤ) ≤ ((|k|.toNat : ℕ) : ℤ) := by
          exact_mod_cast hcompl
        rwa [Int.toNat_of_nonneg (abs_nonneg k)] at h2
      have : ((((JF n).filter fun j => j + k ∉ JF n).card : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa using this
    have : (A.card : ℝ) + (((JF n).filter fun j => j + k ∉ JF n).card : ℝ) = (JF n).card := by
      exact_mod_cast hsplit
    linarith
  have : (A.card : ℝ) ≤ cnt n d := by exact_mod_cast hinj
  linarith [hkabs ▸ hA]

/-- **Følner property.** `cnt n d / |F_n| → 1`. -/
theorem tendsto_cnt (d : ℚ) : Tendsto (fun n => (cnt n d : ℝ) / (JF n).card) atTop (𝓝 1) := by
  have hup : ∀ n, (cnt n d : ℝ) / (JF n).card ≤ 1 := fun n => by
    rw [div_le_one (card_JF_pos n)]; exact_mod_cast cnt_le n d
  have hlow : ∀ᶠ n in atTop, 1 - |(d : ℝ)| / bF n ≤ (cnt n d : ℝ) / (JF n).card := by
    filter_upwards [eventually_ge_atTop d.den] with n hn
    have h := cnt_ge d (n := n) (by omega)
    have hb : (0 : ℝ) < bF n := by exact_mod_cast bF_pos n
    have hc := card_JF_pos n
    rw [le_div_iff₀ hc]
    have hJ : (bF n : ℝ) ^ 2 ≤ (JF n).card := by
      rw [card_JF]; unfold NF; push_cast; nlinarith
    have : |(d : ℝ)| / bF n * (JF n).card ≥ |(d : ℝ)| * bF n := by
      rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hb]
      calc |(d : ℝ)| * bF n * bF n = |(d : ℝ)| * (bF n : ℝ) ^ 2 := by ring
        _ ≤ |(d : ℝ)| * (JF n).card := mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
    nlinarith
  have hb : Tendsto (fun n : ℕ => (bF n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    exact_mod_cast (Nat.self_le_factorial (n + 1)).trans' (Nat.le_succ n)
  have hlim : Tendsto (fun n : ℕ => 1 - |(d : ℝ)| / bF n) atTop (𝓝 1) := by
    have := tendsto_const_nhds (x := (1 : ℝ)).sub ((tendsto_const_nhds (x := |(d : ℝ)|)).div_atTop hb)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlow (Eventually.of_forall hup)

/-! ### Characters and the δ-integral -/

lemma eval_add (χ : QD) (x y : ℚ) : χ.1 (x + y) = χ.1 x + χ.1 y := χ.2 x y

lemma eval_neg (χ : QD) (x : ℚ) : χ.1 (-x) = -χ.1 x := by
  have h := eval_add χ x (-x)
  rw [add_neg_cancel, eval_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma eval_sub (χ : QD) (x y : ℚ) : χ.1 (x - y) = χ.1 x - χ.1 y := by
  rw [sub_eq_add_neg, eval_add, eval_neg, sub_eq_add_neg]

lemma conj_ec (t : T) : conj (ec t) = ec (-t) := by
  unfold ec; rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

lemma continuous_ec_eval (q : ℚ) : Continuous fun χ : QD => ec (χ.1 q) :=
  continuous_ec.comp (continuous_eval q)

lemma integrable_ec_eval (q : ℚ) : Integrable (fun χ : QD => ec (χ.1 q)) haarQ :=
  (continuous_ec_eval q).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integral_ec_eq (q : ℚ) : ∫ χ : QD, ec (χ.1 q) ∂haarQ = if q = 0 then 1 else 0 := by
  split_ifs with h
  · rw [h]; exact integral_ec_zero
  · exact integral_ec h

lemma integral_ec_mul_re (d e : ℚ) :
    ∫ χ : QD, ec (χ.1 d) * ((ec (χ.1 e)).re : ℂ) ∂haarQ =
      ((if d + e = 0 then 1 else 0) + (if d - e = 0 then 1 else 0)) / 2 := by
  have hpt : ∀ χ : QD, ec (χ.1 d) * ((ec (χ.1 e)).re : ℂ) = (ec (χ.1 (d + e)) + ec (χ.1 (d - e))) / 2 := by
    intro χ
    rw [Complex.re_eq_add_conj, conj_ec, eval_add, eval_sub, sub_eq_add_neg (χ.1 d), ec_add, ec_add]
    ring
  simp_rw [hpt]
  rw [integral_div, integral_add (integrable_ec_eval _) (integrable_ec_eval _), integral_ec_eq,
    integral_ec_eq]

/-! ### Positive-definite functions and the Fejér densities -/

/-- `r` is positive definite on `ℚ`. -/
def PosDef (r : ℚ → ℝ) : Prop :=
  ∀ (s : Finset ℤ) (x : ℤ → ℚ) (c : ℤ → ℂ),
    0 ≤ (∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * (r (x i - x j) : ℂ)).re

/-- The Fejér density on `ℚ̂`. -/
noncomputable def fej (r : ℚ → ℝ) (n : ℕ) (χ : QD) : ℝ :=
  (∑ i ∈ JF n, ∑ j ∈ JF n, r (pt n i - pt n j) * (ec (χ.1 (pt n j - pt n i))).re) / (JF n).card

lemma fej_nonneg {r : ℚ → ℝ} (hpd : PosDef r) (n : ℕ) (χ : QD) : 0 ≤ fej r n χ := by
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  have h := hpd (JF n) (pt n) (fun i => conj (ec (χ.1 (pt n i))))
  have e : ∀ i j, conj (ec (χ.1 (pt n i))) * conj (conj (ec (χ.1 (pt n j)))) * ((r (pt n i - pt n j) : ℝ) : ℂ) =
      ((r (pt n i - pt n j) : ℝ) : ℂ) * ec (χ.1 (pt n j - pt n i)) := by
    intro i j
    rw [Complex.conj_conj, conj_ec, eval_sub, sub_eq_add_neg (χ.1 (pt n j)), ec_add]
    ring
  simp_rw [e, Complex.re_sum, Complex.re_ofReal_mul] at h
  exact h

lemma continuous_fej (r : ℚ → ℝ) (n : ℕ) : Continuous (fej r n) := by
  unfold fej
  refine Continuous.div_const (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_) _
  exact continuous_const.mul (Complex.continuous_re.comp (continuous_ec_eval _))

lemma r_zero_nonneg {r : ℚ → ℝ} (hpd : PosDef r) : 0 ≤ r 0 := by
  have h := hpd {0} (fun _ => 0) (fun _ => 1)
  simpa using h

/-- Number of index pairs with `x_j - x_i = d` equals `cnt n d`. -/
lemma cnt_swap (n : ℕ) (d : ℚ) :
    ((JF n ×ˢ JF n).filter fun p => pt n p.2 - pt n p.1 = d).card = cnt n d := by
  unfold cnt
  refine Finset.card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · exact Prod.swap_injective h
  · refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩

/-- **Fourier coefficients of the Fejér density.** -/
theorem integral_ec_fej {r : ℚ → ℝ} (heven : ∀ d, r (-d) = r d) (n : ℕ) (d : ℚ) :
    ∫ χ : QD, ec (χ.1 d) * ((fej r n χ : ℝ) : ℂ) ∂haarQ = ((cnt n d * r d / (JF n).card : ℝ) : ℂ) := by
  have hint : ∀ e : ℚ, Integrable (fun χ : QD => ec (χ.1 d) * ((ec (χ.1 e)).re : ℂ)) haarQ := fun e =>
    ((continuous_ec_eval d).mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp
      (continuous_ec_eval e)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ χ : QD, ec (χ.1 d) * ((fej r n χ : ℝ) : ℂ) =
      (∑ i ∈ JF n, ∑ j ∈ JF n, ((r (pt n i - pt n j) : ℝ) : ℂ) *
        (ec (χ.1 d) * ((ec (χ.1 (pt n j - pt n i))).re : ℂ))) / (JF n).card := by
    intro χ
    unfold fej
    push_cast
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_div, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hint _).const_mul _]
  simp_rw [integral_finset_sum _ fun j _ => (hint _).const_mul _, integral_const_mul, integral_ec_mul_re]
  -- combinatorics of the two δ's
  have hsum : ∑ i ∈ JF n, ∑ j ∈ JF n, ((r (pt n i - pt n j) : ℝ) : ℂ) *
      (((if d + (pt n j - pt n i) = 0 then 1 else 0) + (if d - (pt n j - pt n i) = 0 then 1 else 0)) / 2) =
      ((cnt n d * r d : ℝ) : ℂ) := by
    rw [← Finset.sum_product' (f := fun i j => ((r (pt n i - pt n j) : ℝ) : ℂ) *
      (((if d + (pt n j - pt n i) = 0 then 1 else 0) + (if d - (pt n j - pt n i) = 0 then 1 else 0)) / 2))]
    have e1 : ∀ p : ℤ × ℤ, ((r (pt n p.1 - pt n p.2) : ℝ) : ℂ) *
        (((if d + (pt n p.2 - pt n p.1) = 0 then 1 else 0) + (if d - (pt n p.2 - pt n p.1) = 0 then 1 else 0)) / 2) =
        ((if pt n p.1 - pt n p.2 = d then (r d : ℂ) else 0) + (if pt n p.2 - pt n p.1 = d then (r d : ℂ) else 0)) / 2 := by
      intro p
      have c1 : d + (pt n p.2 - pt n p.1) = 0 ↔ pt n p.1 - pt n p.2 = d := by constructor <;> intro h <;> linarith
      have c2 : d - (pt n p.2 - pt n p.1) = 0 ↔ pt n p.2 - pt n p.1 = d := by constructor <;> intro h <;> linarith
      rw [if_congr c1 rfl rfl, if_congr c2 rfl rfl]
      split_ifs with h1 h2 h2
      · rw [h1]; ring
      · rw [h1]; ring
      · have : pt n p.1 - pt n p.2 = -d := by linarith
        rw [this, heven]; ring
      · ring
    rw [Finset.sum_congr rfl fun p _ => e1 p, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, cnt_swap]
    unfold cnt
    simp only [nsmul_eq_mul]
    push_cast; ring
  rw [hsum]; push_cast; ring

/-! ### The limit measure -/

/-- The Fejér measure `fej · haarQ`. -/
noncomputable def fejMeasure (r : ℚ → ℝ) (n : ℕ) : Measure QD :=
  haarQ.withDensity fun χ => ENNReal.ofReal (fej r n χ)

lemma integral_fejMeasure {r : ℚ → ℝ} (hpd : PosDef r) (n : ℕ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : QD → E) :
    ∫ χ, f χ ∂(fejMeasure r n) = ∫ χ, fej r n χ • f χ ∂haarQ := by
  unfold fejMeasure
  have hm : Measurable fun χ => ENNReal.ofReal (fej r n χ) :=
    ENNReal.measurable_ofReal.comp (continuous_fej r n).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun χ => ENNReal.ofReal_lt_top) f]
  congr 1; funext χ; rw [ENNReal.toReal_ofReal (fej_nonneg hpd n χ)]

instance {r : ℚ → ℝ} {n : ℕ} : IsFiniteMeasure (fejMeasure r n) := by
  unfold fejMeasure
  refine isFiniteMeasure_withDensity_ofReal ?_
  exact ((continuous_fej r n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).2

/-- `∫ e(χ(d)) d(fej_n · Haar) = cnt n d · r d / |F_n|`. -/
lemma integral_ec_fejMeasure {r : ℚ → ℝ} (hpd : PosDef r) (heven : ∀ d, r (-d) = r d) (n : ℕ) (d : ℚ) :
    ∫ χ, ec (χ.1 d) ∂(fejMeasure r n) = ((cnt n d * r d / (JF n).card : ℝ) : ℂ) := by
  rw [integral_fejMeasure hpd, ← integral_ec_fej heven n d]
  congr 1; funext χ; rw [Complex.real_smul, mul_comm]

/-- The bounded continuous functions `χ ↦ Re e(χ(d))`, `Im e(χ(d))`. -/
noncomputable def reF (d : ℚ) : BoundedContinuousFunction QD ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun χ => (ec (χ.1 d)).re, Complex.continuous_re.comp (continuous_ec_eval d)⟩

noncomputable def imF (d : ℚ) : BoundedContinuousFunction QD ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun χ => (ec (χ.1 d)).im, Complex.continuous_im.comp (continuous_ec_eval d)⟩

/-- **Herglotz on `ℚ`.** A real, even, positive-definite `r` is the Fourier transform of a finite measure on `ℚ̂`. -/
theorem herglotz {r : ℚ → ℝ} (hpd : PosDef r) (heven : ∀ d, r (-d) = r d) :
    ∃ σ : Measure QD, IsFiniteMeasure σ ∧ ∀ d, ∫ χ, ec (χ.1 d) ∂σ = (r d : ℂ) := by
  set ν : ℕ → FiniteMeasure QD := fun n => ⟨fejMeasure r n, inferInstance⟩
  set C : NNReal := ⟨r 0, r_zero_nonneg hpd⟩
  have hint : ∀ n (d : ℚ), Integrable (fun χ : QD => ec (χ.1 d)) (fejMeasure r n) := fun n d =>
    (continuous_ec_eval d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- masses are at most `r 0`
  have hmass : ∀ n, (ν n).mass ≤ C := by
    intro n
    have h := integral_ec_fejMeasure hpd heven n 0
    simp only [eval_zero, ec, AddCircle.toCircle_zero, Circle.coe_one, integral_const] at h
    have h' : (fejMeasure r n).real univ = cnt n 0 * r 0 / (JF n).card := by
      have := congrArg Complex.re h
      simpa using this
    rw [← NNReal.coe_le_coe]
    show ((fejMeasure r n) univ).toNNReal.toReal ≤ r 0
    rw [ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def, h']
    rw [div_le_iff₀ (card_JF_pos n)]
    have := cnt_le n 0
    have h0 := r_zero_nonneg hpd
    have : (cnt n 0 : ℝ) ≤ (JF n).card := by exact_mod_cast this
    nlinarith
  obtain ⟨σ, -, hσ⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace QD C).exists_mapClusterPt
    (f := atTop) (u := ν) (tendsto_principal.mpr (Eventually.of_forall hmass))
  have key : ∀ (f : BoundedContinuousFunction QD ℝ) (L : ℝ),
      Tendsto (fun n => ∫ χ, f χ ∂(ν n : Measure QD)) atTop (𝓝 L) → ∫ χ, f χ ∂(σ : Measure QD) = L := by
    intro f L hL
    have hcl := hσ.tendsto_comp ((FiniteMeasure.continuous_integral_boundedContinuousFunction f).tendsto σ)
    have h3 : (𝓝 (∫ χ, f χ ∂(σ : Measure QD)) ⊓
        map ((fun μ : FiniteMeasure QD => ∫ χ, f χ ∂(μ : Measure QD)) ∘ ν) atTop).NeBot := hcl
    exact eq_of_nhds_neBot (h3.mono (inf_le_inf_left _ hL))
  refine ⟨σ, inferInstance, fun d => ?_⟩
  have hre : ∫ χ, reF d χ ∂(σ : Measure QD) = r d := by
    refine key _ _ ?_
    have e : ∀ n, ∫ χ, reF d χ ∂(ν n : Measure QD) = cnt n d * r d / (JF n).card := by
      intro n
      show ∫ χ, (ec (χ.1 d)).re ∂(fejMeasure r n) = _
      have := integral_re (𝕜 := ℂ) (hint n d)
      simp only [RCLike.re_to_complex] at this
      rw [this, integral_ec_fejMeasure hpd heven n d, Complex.ofReal_re]
    simp_rw [e]
    have := ((tendsto_cnt d).mul_const (r d))
    rw [one_mul] at this
    refine this.congr fun n => ?_
    ring
  have him : ∫ χ, imF d χ ∂(σ : Measure QD) = 0 := by
    refine key _ _ ?_
    have e : ∀ n, ∫ χ, imF d χ ∂(ν n : Measure QD) = 0 := by
      intro n
      show ∫ χ, (ec (χ.1 d)).im ∂(fejMeasure r n) = _
      have := integral_im (𝕜 := ℂ) (hint n d)
      simp only [RCLike.im_to_complex] at this
      rw [this, integral_ec_fejMeasure hpd heven n d, Complex.ofReal_im]
    simp_rw [e]; exact tendsto_const_nhds
  have hσint : Integrable (fun χ : QD => ec (χ.1 d)) (σ : Measure QD) :=
    (continuous_ec_eval d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_re_add_im hσint]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex]
  have h1 : ∫ χ, (ec (χ.1 d)).re ∂(σ : Measure QD) = r d := hre
  have h2 : ∫ χ, (ec (χ.1 d)).im ∂(σ : Measure QD) = 0 := him
  rw [h1, h2]; simp

end Erdos189Par.RHerglotz
