import LeanProofs.NgonHalfDisc.Mixed
import LeanProofs.NgonHalfDisc.Refine
noncomputable section
open MeasureTheory Real Set
open scoped Pointwise
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma cap_scale {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (f : ℝ → ℝ) :
    (∫ y in {y | z < X y 0}, f (X y 0) ∂law k) =
    (1-z)^k * ∫ y, f (z + (1-z)*X y 0) ∂law k := by
  have hp := sub_pos.mpr hz'
  have ht := turn_pos
  have he : {y : Vec k | z < X y 0} ∩ simplex k = (1-z) • simplex k := by
    ext x
    obtain ⟨y,rfl⟩ : ∃ y : Vec k, (1-z) • y = x :=
      ⟨(1-z)⁻¹ • x, smul_inv_smul₀ hp.ne' _⟩
    rw [smul_mem_smul_set_iff₀ hp.ne']
    simp only [mem_inter_iff,mem_ofPred_eq,X,full,join,Fin.cons_zero,slack,
      simplex,Pi.smul_apply,smul_eq_mul, ← Finset.mul_sum, mul_nonneg_iff_of_pos_left hp,
      lt_div_iff₀ ht]
    constructor
    · rintro ⟨h,hn,_⟩
      exact ⟨hn, (mul_lt_mul_iff_right₀ hp).mp (by linarith)⟩
    · rintro ⟨hn,h⟩
      have hl := mul_lt_mul_of_pos_left h hp
      exact ⟨by linarith,hn,by nlinarith⟩
  have h := volume.setIntegral_comp_smul_of_pos (fun y : Vec k => f (X y 0)) (simplex k) hp
  have e (x : Vec k) : X ((1-z) • x) 0 = z + (1-z)*X x 0 := by
    simp [X,full,join,slack,← Finset.mul_sum]; field_simp; ring
  simp only [e,smul_eq_mul,Module.finrank_pi,Fintype.card_fin] at h
  rw [law,Measure.restrict_smul,Measure.restrict_restrict
    (show MeasurableSet {y : Vec k | z < X y 0} from measurableSet_lt measurable_const
      ((continuous_full 0).div_const _).measurable),he,
    integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,h]
  rw [mul_left_comm,mul_inv_cancel_left₀ (pow_ne_zero k hp.ne')]

def above (z : ℝ) (f : ℝ → ℝ) (x : ℝ) := (Ioi z).indicator f x
def pay (z : ℝ) (f : ℝ → ℝ) (y : Vec k) := ∑ i, above z f (X y i)

lemma int_pay {f : ℝ → ℝ} (hf : Continuous f) (z : ℝ) (k : ℕ) :
    Integrable (pay z f) (law k) := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image hf.norm |>.bddAbove
  apply integrable_finsetSum
  intro i _
  have hi : Integrable (fun y => f (X y i)) (law k) := by
    apply (integrable_const b).mono'
      ((hf.comp ((continuous_full i).div_const _)).aestronglyMeasurable)
    filter_upwards [ae_simplex] with y hy
    exact hb ⟨X y i,X_unit hy i,rfl⟩
  exact hi.indicator (show MeasurableSet {y : Vec k | z < X y i} from
    measurableSet_lt measurable_const ((continuous_full i).div_const _).measurable)

lemma pay_mean {f : ℝ → ℝ} (hf : Continuous f) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) (k : ℕ) :
    (∫ y, pay z f y ∂law k) =
      ((k:ℝ)+1) * ((1-z)^k * ∫ y, f (z+(1-z)*X y 0) ∂law k) := by
  have hm : Measurable (fun y : Vec k => above z f (X y 0)) :=
    (hf.measurable.indicator measurableSet_Ioi).comp ((continuous_full 0).div_const _).measurable
  have H (i : Fin (k+1)) : (∫ y, above z f (X y i) ∂law k) =
      ∫ y, above z f (X y 0) ∂law k := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have h := integral_map (μ := law k) (exchange_law i).measurable.aemeasurable
        hm.aestronglyMeasurable
      rw [(exchange_law i).map_eq] at h
      simpa only [X,full_exchange,Function.comp_apply,Equiv.swap_apply_left] using h.symm
  have hi (i : Fin (k+1)) : Integrable (fun y => above z f (X y i)) (law k) := by
    obtain ⟨b,hb⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).image hf.norm |>.bddAbove
    have h : Integrable (fun y => f (X y i)) (law k) := by
      apply (integrable_const b).mono'
        ((hf.comp ((continuous_full i).div_const _)).aestronglyMeasurable)
      filter_upwards [ae_simplex] with y hy
      exact hb ⟨X y i,X_unit hy i,rfl⟩
    exact h.indicator (show MeasurableSet {y : Vec k | z < X y i} from
      measurableSet_lt measurable_const ((continuous_full i).div_const _).measurable)
  have e : (fun y : Vec k => above z f (X y 0)) =
      {y | z < X y 0}.indicator (fun y => f (X y 0)) := by
    ext y; simp [above,indicator]
  unfold pay
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [H,e]
  rw [integral_indicator (show MeasurableSet {y : Vec k | z < X y 0} from
    measurableSet_lt measurable_const ((continuous_full 0).div_const _).measurable),
    cap_scale hz hz']
  simp

lemma at_most_one (hy : y ∈ simplex k) {z : ℝ} (hz : 1/2 ≤ z) (f : ℝ → ℝ) :
    pay z f y = above z f (Z y) := by
  obtain ⟨i,hi⟩ := Z_attained y
  rw [pay,← hi]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j,i} : Finset (Fin (k+1)))) (fun l _ _ => X_nonneg hy l)
  rw [Finset.sum_pair hj,X_sum] at h
  exact indicator_of_notMem (show X y j ∉ Ioi z from not_lt.mpr
    (by change X y j ≤ z; linarith [X_le y j])) _

def xp (k d : ℕ) : ℝ := d.factorial / den (k:ℝ) d
lemma mean_power (k d : ℕ) : (∫ y, X y 0 ^ d ∂law k) = xp k d := by
  cases d with
  | zero => simp [xp,den]
  | succ d =>
    rw [moment_X,xp,← den_step,Nat.factorial_succ]
    have h := beta_formula k d
    have hp : 0 < den ((k:ℝ)+1) d := lt_of_lt_of_le (by positivity) (den_ge (by positivity) _)
    push_cast
    field_simp at h ⊢
    exact h

def tilted (k d : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.range (d+1), ((d.choose i:ℝ)*(1-z)^i*z^(d-i))*xp k i

lemma mean_tilted (k d : ℕ) (z : ℝ) :
    (∫ y, (z+(1-z)*X y 0)^d ∂law k) = tilted k d z := by
  have h (y : Vec k) : (z+(1-z)*X y 0)^d =
      ∑ i ∈ Finset.range (d+1), ((d.choose i:ℝ)*(1-z)^i*z^(d-i))*X y 0^i := by
    rw [add_comm,add_pow]
    apply Finset.sum_congr rfl; intro i _
    rw [mul_pow]; ring
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => (int_X i 0).const_mul _)]
  simp_rw [integral_const_mul,mean_power]
  rfl

lemma int_tilted (k d : ℕ) (z : ℝ) :
    Integrable (fun y => (z+(1-z)*X y 0)^d) (law k) := by
  have hc : Continuous (fun y : Vec k => X y 0) := (continuous_full 0).div_const _
  apply (integrable_const ((|z|+|1-z|)^d)).mono' (by fun_prop)
  filter_upwards [ae_simplex] with y hy
  rw [Real.norm_eq_abs,abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _) _ d
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (X_nonneg hy _)]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (X_unit hy _).2)

lemma excess_mean (k : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (∫ y, pay z (fun x => x-z) y ∂law k) = (1-z)^(k+1) := by
  rw [pay_mean (by fun_prop) hz hz']
  simp only [add_sub_cancel_left,integral_const_mul]
  have he := mean_power k 1
  norm_num [xp,den,Nat.factorial] at he
  rw [he,pow_succ]
  field_simp
end Ngon
