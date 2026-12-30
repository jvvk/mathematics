import LeanProofs.NgonHalfDisc.Radius
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Slice a largest-gap sector and integrate its radial coordinate. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal Pointwise
namespace Ngon
variable {k : ℕ} {u : ℝ} {y : Vec k}

def cut (k : ℕ) : Set (Vec (k + 1)) := sector (Fin.succ 0) ∩ simplex (k + 1)
def slice (u : ℝ) (y : Vec k) := join (turn - u) ((u / turn) • y)

lemma slice_simplex (hu : 0 < u) :
    slice u y ∈ simplex (k + 1) ↔ u ≤ turn ∧ y ∈ simplex k := by
  have ht := turn_pos
  have hp : 0 < u / turn := by positivity
  simp only [slice,simplex,join,mem_ofPred_eq,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,sub_nonneg,
    mul_nonneg_iff_of_pos_left hp]
  have eq : turn - u + u / turn * ∑ i, y i < turn ↔ ∑ i, y i < turn := by
    rw [show turn - u + u / turn * ∑ i, y i < turn ↔
      u / turn * ∑ i, y i < u / turn * turn by rw [div_mul_cancel₀ _ ht.ne']; constructor <;>
        intro <;> linarith, mul_lt_mul_iff_right₀ hp]
  rw [eq,and_assoc]

lemma slice_slack (u : ℝ) (y : Vec k) : slack (slice u y) = u * X y 0 := by
  have ht := turn_pos
  simp only [slack,slice,X,join,full,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  field_simp; ring

lemma slice_score (u : ℝ) (y : Vec k) : score (slice u y) = radial y (u / π) := by
  unfold score radial
  rw [slice_slack,Fin.sum_univ_succ,Fin.sum_univ_succ (fun i => sin (π * (u / π) * X y i)),
    mul_div_cancel₀ _ pi_pos.ne']
  have he (j : Fin k) : slice u y j.succ = u * X y j.succ := by
    simp [slice,join,X,full,div_mul_eq_mul_div,mul_div_assoc]
  simp_rw [he]
  have h : sin (slice u y 0) = -sin u := sin_two_pi_sub _
  rw [h]; ring

lemma slice_iff (hu : 0 < u) :
    slice u y ∈ cut k ↔ y ∈ simplex k ∧ u ≤ π * R y := by
  have hp := pi_pos
  have he : (∀ i, full (slice u y) i ≤ full (slice u y) (Fin.succ 0)) ↔
      ∀ i, π * (u / π) * X y i ≤ π * (2 - u / π) := by
    rw [show π * (2 - u / π) = turn - u by unfold turn; field_simp,
      mul_div_cancel₀ _ hp.ne']
    simp only [Fin.forall_fin_succ,full,join,Fin.cons_zero,Fin.cons_succ,slice_slack]
    have eq (j : Fin k) : slice u y j.succ = u * X y j.succ := by
      simp [slice,join,X,full,div_mul_eq_mul_div,mul_div_assoc]
    simp_rw [eq]
    rw [show slice u y 0 = turn - u from rfl, and_iff_right le_rfl]
  change ((_ ∧ _) ∧ slice u y ∈ simplex (k + 1)) ↔ _
  rw [slice_simplex hu, he, slice_score, mul_comm π (R y), ← div_le_iff₀ hp]
  by_cases hy : y ∈ simplex k
  · rw [R_iff hy (by positivity), largest_iff hy (by positivity)]
    have hl : u / π ≤ cap y → u ≤ turn := by
      intro h
      have := (div_le_iff₀ hp).mp (h.trans (cap_range hy).2.le)
      exact this
    tauto
  · simp [hy]

def coneFn (u : ℝ) (y : Vec k) : ℝ≥0∞ :=
  (simplex k).indicator (fun x => (Ioc 0 (π * R x)).indicator
    (fun v => ENNReal.ofReal ((v / turn)^k)) u) y

theorem measurable_cone :
    Measurable (Function.uncurry (coneFn (k := k))) := by
  let s : Set (ℝ × Vec k) := {z | z.2 ∈ simplex k}
  let t : Set (ℝ × Vec k) := {z | 0 < z.1 ∧ z.1 ≤ π * R z.2}
  have hs : MeasurableSet s := measurable_simplex.preimage measurable_snd
  have ht : MeasurableSet t := by
    unfold t; rw [ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_const.mul (measurable_R.comp measurable_snd)))
  exact ((show Measurable (fun z : ℝ × Vec k =>
    ENNReal.ofReal ((z.1 / turn)^k)) by fun_prop).indicator ht).indicator hs

theorem slice_measure (k : ℕ) (u : ℝ) :
    volume {x : Vec k | join (turn - u) x ∈ cut k} = ∫⁻ y, coneFn u (k := k) y := by
  by_cases hu : 0 < u
  · let s := simplex k ∩ {y | u ≤ π * R y}
    have hs : MeasurableSet s := measurable_simplex.inter
      (measurableSet_le measurable_const (measurable_const.mul measurable_R))
    have hp := div_pos hu turn_pos
    have he : {x : Vec k | join (turn - u) x ∈ cut k} = (u / turn) • s := by
      ext x
      obtain ⟨y,rfl⟩ : ∃ y : Vec k, (u/turn) • y = x :=
        ⟨(u/turn)⁻¹ • x, smul_inv_smul₀ hp.ne' _⟩
      change slice u y ∈ cut k ↔ (u/turn) • y ∈ (u/turn) • s
      rw [slice_iff hu, Set.smul_mem_smul_set_iff₀ hp.ne']
      rfl
    have ef : coneFn (k := k) u = s.indicator (fun _ => ENNReal.ofReal ((u/turn)^k)) := by
      ext y
      by_cases hy : y ∈ simplex k <;> by_cases h : u ≤ π * R y <;>
        simp [coneFn,s,indicator, hy, hu,h]
    rw [he,volume.addHaar_smul,ef,lintegral_indicator_const hs]
    simp [abs_of_pos (pow_pos hp k)]
  · have he : {x : Vec k | join (turn - u) x ∈ cut k} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := hx.2
      simp only [simplex,mem_ofPred_eq,join,Fin.sum_univ_succ,Fin.forall_fin_succ,
        Fin.cons_zero,Fin.cons_succ] at h
      linarith [h.2, Finset.sum_nonneg (s := Finset.univ) (fun i _ => h.1.2 i)]
    simp [he,coneFn,indicator,hu]

theorem cone_integral (y : Vec k) :
    (∫⁻ u, coneFn u y) = (simplex k).indicator
      (fun x => ENNReal.ofReal ((π * R x)^(k + 1) / ((k + 1 : ℝ) * turn^k))) y := by
  by_cases hy : y ∈ simplex k
  · simp only [coneFn,indicator_of_mem hy,lintegral_indicator measurableSet_Ioc]
    have h := R_ge y
    have ht := turn_pos
    have hp : 0 ≤ π * R y := mul_nonneg pi_pos.le (by linarith)
    have hi : IntegrableOn (fun u : ℝ => (u / turn)^k) (Ioc 0 (π * R y)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).mp
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 (π * R y))] (fun u => (u / turn)^k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact pow_nonneg (div_nonneg hu.1.le ht.le) k
    rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← intervalIntegral.integral_of_le hp]
    simp_rw [div_pow]
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero _),sub_zero,
      div_div]
  · simp [coneFn,hy]

theorem cut_volume (k : ℕ) : (volume (cut k)).toReal =
    π^(k + 1) / ((k + 1 : ℝ) * turn^k) * ∫ y in simplex k, R y ^ (k + 1) := by
  have hm : MeasurableSet (cut k) := (measurable_sector _).inter measurable_simplex
  have hp := join_law (m := k) |>.comp
    (((volume : Measure ℝ).measurePreserving_sub_left turn).prod
      (MeasurePreserving.id (volume : Measure (Vec k))))
  rw [← hp.measure_preimage hm.nullMeasurableSet, Measure.prod_apply (hm.preimage hp.measurable)]
  change (∫⁻ u, volume {x : Vec k | join (turn - u) x ∈ cut k}).toReal = _
  simp_rw [slice_measure]
  rw [lintegral_lintegral_swap measurable_cone.aemeasurable]
  simp_rw [cone_integral]
  rw [lintegral_indicator measurable_simplex]
  have ht := turn_pos
  have h (y : Vec k) : 0 ≤ R y := zero_le_one.trans (R_ge y)
  have hpos : 0 ≤ᵐ[volume.restrict (simplex k)]
      (fun y => (π * R y)^(k + 1) / ((k + 1 : ℝ) * turn^k)) :=
    Filter.Eventually.of_forall fun y => by have := h y; simp only [Pi.zero_apply]; positivity
  rw [← integral_eq_lintegral_of_nonneg_ae hpos
    (by have := measurable_R (k := k); fun_prop), ← integral_const_mul]
  congr 1; ext y; ring

theorem largest_gap (k : ℕ) (hk : 1 ≤ k) :
    1 - p (k + 2) = ((k : ℝ) + 2) / 2^(k + 1) * ∫ y, R y ^ (k + 1) ∂law k := by
  rw [largest_sector (m := k + 1) (by omega) (Fin.succ 0), measureReal_def, law_apply,
    ENNReal.toReal_mul,density_real]
  change _ * (_ * (volume (cut k)).toReal) = _
  rw [cut_volume, law, integral_smul_measure, density_real, smul_eq_mul, Nat.factorial_succ]
  push_cast
  unfold turn
  rw [mul_pow, mul_pow]
  have := pi_pos
  field_simp
  ring
end Ngon
