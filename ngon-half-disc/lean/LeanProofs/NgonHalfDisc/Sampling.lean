import LeanProofs.NgonHalfDisc.Rare
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal Pointwise
namespace Ngon
variable {k : ℕ}

def pdf := (Ici (0:ℝ)).indicator (fun x => ENNReal.ofReal (exp (-x)))
def exponential := volume.withDensity pdf
lemma pdf_meas : Measurable pdf := Measurable.indicator (by fun_prop) measurableSet_Ici
instance : IsProbabilityMeasure exponential := by
  constructor
  rw [exponential,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,pdf,
    lintegral_indicator measurableSet_Ici,← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun x => (exp_pos _).le),integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

lemma product_integral (f : Fin k → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x : Vec k, ∏ i, f i (x i)) = ∏ i, ∫⁻ t, f i t := by
  induction k with
  | zero =>
    have h : (volume : Measure (Vec 0)) univ = 1 := by
      rw [show (volume : Measure (Vec 0)) = Measure.pi (fun _ => volume) from rfl,
        Measure.pi_univ]; simp
    simp [h]
  | succ k ih =>
    have h : Measurable (fun x : Vec (k+1) => ∏ i, f i (x i)) := by fun_prop
    rw [← join_law.lintegral_comp h,lintegral_prod (fun z : ℝ × Vec k => ∏ i, f i (join z.1 z.2 i)) (h.comp join_law.measurable).aemeasurable]
    simp only [Fin.prod_univ_succ,join,Fin.cons_zero,Fin.cons_succ]
    have ht : Measurable (fun x : Vec k => ∏ i : Fin k, f i.succ (x i)) := by fun_prop
    simp_rw [lintegral_const_mul _ ht,ih (fun i => f i.succ) (fun i => hf _)]
    rw [lintegral_mul_const _ (hf _)]

def draws (k : ℕ) := Measure.pi (fun _ : Fin k => exponential)
instance : IsProbabilityMeasure (draws k) := by unfold draws; infer_instance
def joint (x : Vec k) := ∏ i, pdf (x i)
lemma joint_meas : Measurable (joint (k := k)) := by
  have := pdf_meas
  unfold joint; fun_prop

lemma draws_eq (k : ℕ) : draws k = volume.withDensity joint := by
  apply Measure.pi_eq
  intro s hs
  have hm := MeasurableSet.univ_pi hs
  rw [withDensity_apply _ hm,← lintegral_indicator hm]
  have e (x : Vec k) : (univ.pi s).indicator joint x =
      ∏ i, (s i).indicator pdf (x i) := by
    by_cases h : x ∈ univ.pi s
    · rw [indicator_of_mem h]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (h i (mem_univ _)) _).symm
    rw [indicator_of_notMem h]
    simp only [mem_univ_pi] at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  simp_rw [e]
  rw [product_integral (fun i => (s i).indicator pdf) (fun i => pdf_meas.indicator (hs i))]
  exact Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i),exponential,
    withDensity_apply _ (hs i)]

def sample (x : Vec (k+1)) : Vec k := (turn / ∑ i, x i) • (fun i => x i.succ)
def unpack (u : ℝ) (y : Vec k) := join (u - ∑ i, y i) y
lemma unpack_sum (u : ℝ) (y : Vec k) : ∑ i, unpack u y i = u := by
  rw [Fin.sum_univ_succ]; simp [unpack,join]

lemma unpack_integral (f : Vec (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ u, ∫⁻ y : Vec k, f (unpack u y) := by
  have h : Measurable (fun z : ℝ × Vec k => f (unpack z.1 z.2)) :=
    hf.comp (join_law.measurable.comp (show Measurable (fun z : ℝ × Vec k =>
      (z.1 - ∑ i, z.2 i,z.2)) by fun_prop))
  rw [← join_law.lintegral_comp hf,lintegral_prod_symm (fun z : ℝ × Vec k => f (join z.1 z.2)) (hf.comp join_law.measurable).aemeasurable,
    ← lintegral_prod _ h.aemeasurable,lintegral_prod_symm _ h.aemeasurable]
  apply lintegral_congr
  intro y
  have ht : Measurable (fun t : ℝ => f (join t y)) :=
    hf.comp (join_law.measurable.comp (measurable_id.prodMk measurable_const))
  simp only [unpack,sub_eq_add_neg]
  exact ((measurePreserving_add_right volume (-(∑ i, y i))).lintegral_comp ht).symm

def drawEvent (s : Set (Vec k)) :=
  {x : Vec (k+1) | (0 < x 0 ∧ ∀ i : Fin k, 0 ≤ x i.succ) ∧ sample x ∈ s}
def weight (s : Set (Vec k)) := (drawEvent s).indicator
  (fun x => ENNReal.ofReal (exp (-(∑ i, x i))))

lemma sample_meas : Measurable (sample (k := k)) := by unfold sample; fun_prop
lemma weight_meas {s : Set (Vec k)} (hs : MeasurableSet s) : Measurable (weight s) := by
  apply Measurable.indicator (by fun_prop)
  simp only [drawEvent,ofPred_and,ofPred_forall]
  exact ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (MeasurableSet.iInter fun i : Fin k =>
      measurableSet_le measurable_const (measurable_pi_apply i.succ))).inter
    (hs.preimage sample_meas)

lemma draw_eq {s : Set (Vec k)} (hs : MeasurableSet s) :
    draws (k+1) (sample ⁻¹' s) = ∫⁻ u, ∫⁻ y : Vec k, weight s (unpack u y) := by
  rw [draws_eq,withDensity_apply _ (hs.preimage sample_meas),
    ← lintegral_indicator (hs.preimage sample_meas),← unpack_integral _ (weight_meas hs)]
  apply lintegral_congr_ae
  have h : ∀ᵐ x : Vec (k+1) ∂volume, x 0 ≠ 0 := ae_iff.mpr (by simpa using coord_null 0)
  filter_upwards [h] with x hx
  by_cases ht : ∀ i, 0 ≤ x i
  · have he : joint x = ENNReal.ofReal (exp (-(∑ i, x i))) := by
      rw [← Finset.sum_neg_distrib,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le)]
      exact Finset.prod_congr rfl fun i _ => indicator_of_mem (ht i : x i ∈ Ici 0) _
    have eq : x ∈ drawEvent s ↔ x ∈ sample ⁻¹' s :=
      ⟨fun a => a.2,fun a => ⟨⟨lt_of_le_of_ne (ht 0) (Ne.symm hx),fun i => ht _⟩,a⟩⟩
    unfold weight
    by_cases h₁ : x ∈ drawEvent s
    · rw [indicator_of_mem h₁,indicator_of_mem (eq.mp h₁),he]
    rw [indicator_of_notMem h₁,indicator_of_notMem (mt eq.mpr h₁)]
  have he : joint x = 0 := by
    obtain ⟨i,hi⟩ := not_forall.mp ht
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (indicator_of_notMem (show x i ∉ Ici 0 from hi) _)
  have hn : x ∉ drawEvent s := by
    intro hh
    exact ht (Fin.forall_fin_succ.mpr ⟨hh.1.1.le,hh.1.2⟩)
  simp [weight,indicator,hn,he]

lemma draw_slice {s : Set (Vec k)} (hs : MeasurableSet s) (u : ℝ) (hu : 0 < u) :
    (∫⁻ y : Vec k, weight s (unpack u y)) =
    ENNReal.ofReal (exp (-u))* (ENNReal.ofReal |(u/turn)^k| * volume (s ∩ simplex k)) := by
  have ht := turn_pos
  have hp := div_pos hu ht
  have h : {y : Vec k | unpack u y ∈ drawEvent s} = (u/turn) • (s ∩ simplex k) := by
    ext x
    obtain ⟨y,rfl⟩ : ∃ y : Vec k, (u/turn) • y = x :=
      ⟨(u/turn)⁻¹ • x,smul_inv_smul₀ hp.ne' _⟩
    rw [smul_mem_smul_set_iff₀ hp.ne']
    have e : sample (unpack u ((u/turn) • y)) = y := by
      rw [sample,unpack_sum]
      change (turn/u) • ((u/turn) • y) = y
      rw [smul_smul,show turn/u*(u/turn)=1 by field_simp,one_smul]
    simp only [mem_ofPred_eq,drawEvent,e,mem_inter_iff,simplex]
    simp only [unpack,join,Fin.cons_zero,Fin.cons_succ,Pi.smul_apply,smul_eq_mul,
      ← Finset.mul_sum,mul_nonneg_iff_of_pos_left hp,sub_pos]
    rw [show (u/turn)*(∑ i,y i) < u ↔ (∑ i,y i) < turn by
      rw [div_mul_eq_mul_div,div_lt_iff₀ ht,mul_lt_mul_iff_right₀ hu]]
    tauto
  have he : (fun y : Vec k => weight s (unpack u y)) =
      ((u/turn) • (s ∩ simplex k)).indicator (fun _ => ENNReal.ofReal (exp (-u))) := by
    rw [← h]; ext y; simp [weight,indicator,unpack_sum]
  have hm : MeasurableSet ((u/turn) • (s ∩ simplex k)) := by
    rw [← h]
    have hu' : Measurable (fun y : Vec k => unpack u y) :=
      join_law.measurable.comp (show Measurable (fun y : Vec k => (u-∑ i, y i,y)) by fun_prop)
    have h₁ : MeasurableSet (drawEvent s) := by
      simp only [drawEvent,ofPred_and,ofPred_forall]
      exact ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
        (MeasurableSet.iInter fun i : Fin k =>
          measurableSet_le measurable_const (measurable_pi_apply i.succ))).inter
        (hs.preimage sample_meas)
    exact h₁.preimage hu'
  rw [he,lintegral_indicator_const hm,volume.addHaar_smul]
  simp

theorem sample_law (k : ℕ) : MeasurePreserving sample (draws (k+1)) (law k) := by
  refine ⟨sample_meas,?_⟩
  ext s hs
  have h (u : ℝ) : (∫⁻ y : Vec k, weight s (unpack u y)) =
      law k s * ∫⁻ y : Vec k, weight univ (unpack u y) := by
    by_cases hu : 0 < u
    · rw [draw_slice hs u hu,draw_slice MeasurableSet.univ u hu,univ_inter,law_apply]
      have hn : density k * volume (simplex k) = 1 := by
        simpa only [law_apply,univ_inter] using (measure_univ (μ := law k))
      exact (mul_one _).symm.trans (by rw [← hn]; ring)
    have he (s : Set (Vec k)) (y : Vec k) : weight s (unpack u y) = 0 := by
      apply indicator_of_notMem
      intro hy
      have hl : 0 < u-∑ i, y i := hy.1.1
      have hn : ∀ i, 0 ≤ y i := by simpa [unpack,join] using hy.1.2
      exact hu (by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)])
    simp [he]
  rw [Measure.map_apply sample_meas hs,draw_eq hs]
  simp_rw [h]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _),← draw_eq MeasurableSet.univ,
    preimage_univ,measure_univ,mul_one]

theorem normalized_exponentials (k : ℕ) :
    (draws (k+1)).map (fun x i => x i / ∑ j, x j) = (law k).map X := by
  have e : (fun (x : Vec (k+1)) i => x i / ∑ j, x j) =ᵐ[draws (k+1)] X ∘ sample := by
    have hz : ∀ᵐ x : Vec (k+1) ∂draws (k+1), (∑ j, x j) ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq,not_not]
      rw [draws_eq,withDensity_apply _ (measurableSet_eq_fun (by fun_prop) measurable_const),
        ← lintegral_indicator (measurableSet_eq_fun (by fun_prop) measurable_const)]
      have h : ∀ᵐ x : Vec (k+1) ∂volume, x 0 ≠ 0 := ae_iff.mpr (by simpa using coord_null 0)
      rw [← lintegral_zero (μ := volume) (α := Vec (k+1))]
      apply lintegral_congr_ae
      filter_upwards [h] with x hx
      by_cases ht : ∀ i, 0 ≤ x i
      · have hp := Finset.sum_pos' (s := Finset.univ) (fun i _ => ht i)
          ⟨0,Finset.mem_univ _,lt_of_le_of_ne (ht 0) (Ne.symm hx)⟩
        exact indicator_of_notMem hp.ne' _
      obtain ⟨i,hi⟩ := not_forall.mp ht
      have he : joint x = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem (show x i ∉ Ici 0 from hi) _)
      simp [indicator,he]
    filter_upwards [hz] with x h
    have ht := turn_pos
    ext i
    cases i using Fin.cases with
    | zero =>
      simp [X,full,join,sample,slack,← Finset.mul_sum]
      field_simp
      rw [Fin.sum_univ_succ]; ring
    | succ i =>
      simp [X,full,join,sample]
      field_simp
  have hm : Measurable (X (k := k)) :=
    Measurable.of_eval fun i => ((continuous_full i).div_const _).measurable
  rw [Measure.map_congr e,← Measure.map_map hm sample_meas,
    (sample_law k).map_eq]
end Ngon
