import LeanProofs.NgonHalfDisc.Limit
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Layer integration with a homogeneous weight in the remaining coordinates. -/
noncomputable section
open MeasureTheory Real Set
open scoped Pointwise
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma continuous_S (j : ℕ) : Continuous (S (k := k) j) :=
  continuous_finsetSum _ fun i _ => ((continuous_full i).div_const _).pow _

lemma S_unit (hy : y ∈ simplex k) {j : ℕ} (hj : 1 ≤ j) : S j y ≤ 1 := by
  refine le_trans ?_ (X_sum y).le
  exact Finset.sum_le_sum fun i _ => pow_le_of_le_one (X_unit hy i).1 (X_unit hy i).2
    (by omega)

lemma int_S_pow {j : ℕ} (hj : 1 ≤ j) (a k : ℕ) :
    Integrable (fun y => S j y ^ a) (law k) := by
  refine (integrable_const (1:ℝ)).mono' ((continuous_S j).pow a).aestronglyMeasurable ?_
  filter_upwards [ae_simplex] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (S_nonneg hy _) _)]
  exact pow_le_one₀ (S_nonneg hy _) (S_unit hy hj)

lemma homogeneous_tail (f : Vec k → ℝ) (d : ℕ) (hf : ∀ c x, f (c • x) = c^d * f x)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z < 1) :
    (∫ y in {y | z < X y 0}, f y ∂law k) = (1-z)^(k+d) * ∫ y, f y ∂law k := by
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
  have h := volume.setIntegral_comp_smul_of_pos f (simplex k) hp
  simp only [hf,integral_const_mul,smul_eq_mul,Module.finrank_pi, Fintype.card_fin] at h
  rw [law,Measure.restrict_smul,Measure.restrict_restrict
    (show MeasurableSet {y : Vec k | z < X y 0} from measurableSet_lt measurable_const ((continuous_full 0).div_const _).measurable),he,
    integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,pow_add]
  rw [← mul_inv_cancel_left₀ (pow_ne_zero k hp.ne')
    (∫ x in (1-z) • simplex k, f x),← h]
  ring

theorem weighted_beta (j d : ℕ) (f : Vec k → ℝ) (hi' : Integrable f (law k))
    (hf : ∀ c x, f (c • x) = c^d * f x) :
    (∫ y, X y 0 ^ (j+1) * f y ∂law k) =
      (j+1:ℝ) * beta j (k+d) * ∫ y, f y ∂law k := by
  let g := fun s : ℝ => {y : Vec k | s < X y 0}.indicator (fun y => s^j * f y)
  have hi : Integrable (Function.uncurry g)
      ((volume.restrict (Ioo (0:ℝ) 1)).prod (law k)) := by
    have h : IntegrableOn (fun s : ℝ => s^j) (Ioo (0:ℝ) 1) :=
      (show Continuous (fun s : ℝ => s^j) by fun_prop).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hm : MeasurableSet {p : ℝ × Vec k | p.1 < X p.2 0} :=
      measurableSet_lt measurable_fst (((continuous_full 0).div_const turn).measurable.comp
        measurable_snd)
    exact (h.integrable.mul_prod hi').indicator hm
  have hs : (∫ s in Ioo (0:ℝ) 1, ∫ y, g s y ∂law k) =
      beta j (k+d) * ∫ y, f y ∂law k := by
    unfold beta
    rw [intervalIntegral.integral_of_le zero_le_one,← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s h
    unfold g
    dsimp only
    rw [integral_indicator (show MeasurableSet {y : Vec k | s < X y 0} from measurableSet_lt measurable_const
      ((continuous_full 0).div_const turn).measurable), integral_const_mul,
      homogeneous_tail f d hf h.1.le h.2,mul_assoc]
  rw [mul_assoc,← hs,integral_integral_swap hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_simplex] with y hy
  obtain ⟨hl,hu⟩ := X_unit hy 0
  have eq : (fun s => g s y) = (Iio (X y 0)).indicator (fun s => s^j * f y) := by
    ext s; simp [g,indicator]
  have he : Ioo 0 1 ∩ Iio (X y 0) = Ioo 0 (X y 0) := by
    ext s; simp only [mem_inter_iff,mem_Ioo,mem_Iio]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le hu⟩,h.2⟩⟩
  rw [eq,setIntegral_indicator measurableSet_Iio,he,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hl,intervalIntegral.integral_mul_const,integral_pow,
    zero_pow (Nat.succ_ne_zero _),sub_zero,
    ← mul_assoc,mul_div_cancel₀ _ (by positivity)]

lemma S_exchange (j : ℕ) (i : Fin k) (y : Vec k) : S j (exchange i y) = S j y := by
  unfold S X
  simp_rw [full_exchange,Function.comp_apply]
  exact Equiv.sum_comp (Equiv.swap 0 i.succ) (fun l => (full y l / turn)^j)

def restS (j : ℕ) (a : ℕ) (i : Fin (k+1)) (y : Vec k) :=
  (S j y - X y i ^ j)^a

lemma rest_int {j : ℕ} (hj : 1 ≤ j) (a : ℕ) (i : Fin (k+1)) :
    Integrable (restS j a i) (law k) := by
  have hc : Continuous (restS j a i) :=
    ((continuous_S j).sub (((continuous_full i).div_const turn).pow j)).pow _
  refine (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_simplex] with y hy
  have h : X y i ^ j ≤ S j y :=
    Finset.single_le_sum (f := fun l => X y l ^ j) (fun l _ => pow_nonneg (X_nonneg hy l) _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs,restS,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr h) _)]
  exact pow_le_one₀ (sub_nonneg.mpr h)
    ((sub_le_self _ (pow_nonneg (X_nonneg hy i) _)).trans (S_unit hy hj))

theorem rest_moment {j : ℕ} (hj : 1 ≤ j) (a b : ℕ) (i : Fin (k+1)) :
    (∫ y, X y i ^ (b+1) * restS j a i y ∂law k) =
      (b+1:ℝ) * beta b (k+j*a) * ∫ y, restS j a i y ∂law k := by
  have h := weighted_beta b (j*a) (restS j a (0 : Fin (k+1))) (rest_int hj _ _) (by
    intro c x
    have e (x : Vec k) : S j x - X x 0 ^ j = ∑ l : Fin k, (x l / turn)^j := by
      rw [S,Fin.sum_univ_succ]; simp [X,full,join]
    unfold restS
    rw [e,e,pow_mul,← mul_pow,Finset.mul_sum]
    simp [mul_div_assoc,mul_pow])
  cases i using Fin.cases with
  | zero => exact h
  | succ i =>
    have E (f : Vec k → ℝ) (hf : Continuous f) :
        (∫ y, f (exchange i y) ∂law k) = ∫ y, f y ∂law k := by
      rw [← integral_map (exchange_law i).measurable.aemeasurable
        hf.aestronglyMeasurable,(exchange_law i).map_eq]
    have hc : Continuous (fun y : Vec k => X y 0) := (continuous_full 0).div_const _
    have hd : Continuous (restS j a (0 : Fin (k+1))) :=
      ((continuous_S j).sub (hc.pow j)).pow _
    rw [← E (fun y => X y 0 ^ (b+1) * restS j a 0 y) ((hc.pow _).mul hd),← E _ hd] at h
    simpa only [restS,S_exchange,X,full_exchange,Function.comp_apply,Equiv.swap_apply_left] using h

def den (m : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => den m j * (m+(j+1:ℝ))

lemma den_ge {m : ℝ} (hm : 0 < m) (j : ℕ) : m^j ≤ den m j := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    rw [den,pow_succ]
    exact mul_le_mul ih (by simp; positivity) hm.le ((pow_pos hm _).le.trans ih)

lemma den_step (m : ℝ) (j : ℕ) : (m+1)*den (m+1) j = den m (j+1) := by
  induction j with
  | zero => simp [den]
  | succ j ih =>
    rw [den,← mul_assoc,ih,den.eq_2 m (j+1)]; push_cast; ring

theorem beta_formula (k j : ℕ) :
    ((k:ℝ)+1) * beta j k = j.factorial / den ((k:ℝ)+1) j := by
  induction j generalizing k with
  | zero => rw [beta_zero,den]; simp [mul_inv_cancel₀ (show (k:ℝ)+1 ≠ 0 by positivity)]
  | succ j ih =>
    have h₁ := ih k
    have h₂ := ih (k+1)
    push_cast at h₂
    have hd := den_step ((k:ℝ)+1) j
    have hp : 0 < den ((k:ℝ)+1) j := lt_of_lt_of_le (by positivity) (den_ge (by positivity) j)
    have hp' : 0 < den ((k:ℝ)+1+1) j := lt_of_lt_of_le (by positivity) (den_ge (by positivity) j)
    rw [den] at hd
    rw [beta_succ,mul_sub,h₁,Nat.factorial_succ,den]
    push_cast
    rw [eq_div_iff hp'.ne'] at h₂
    field_simp
    linear_combination -((k:ℝ)+1) * h₂ +
      ((k:ℝ)+1) * beta j (k+1) * hd

theorem moment_formula (k j : ℕ) :
    (∫ y, S (j+1) y ∂law k) = (j+1).factorial / den ((k:ℝ)+1) j := by
  rw [moment_S,Nat.factorial_succ,mul_left_comm,beta_formula]
  push_cast; ring
