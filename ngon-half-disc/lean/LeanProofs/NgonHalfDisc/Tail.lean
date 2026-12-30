import LeanProofs.NgonHalfDisc.Estimate
import Mathlib.MeasureTheory.Integral.Prod

/-! Maximum spacing tail and layer integration. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal Pointwise
namespace Ngon
variable {k : ℕ} {s z : ℝ}

theorem marginal (hz : 0 ≤ z) (hz' : z < 1) (i : Fin (k + 1)) :
    (law k).real {y | z < X y i} = (1 - z)^k := by
  have hp := sub_pos.mpr hz'
  have ht := turn_pos
  have eq : (law k).real {y | z < X y i} = (law k).real {y | z < X y 0} := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      have hm : MeasurableSet {y : Vec k | z < X y 0} :=
        measurableSet_lt measurable_const ((continuous_full 0).div_const _).measurable
      rw [← (exchange_law i).measureReal_preimage hm.nullMeasurableSet]
      apply congrArg (fun s => (law k).real s)
      ext y; simp [X,full,join,slack_exchange]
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
  have norm : density k * volume (simplex k) = 1 := by
    simpa only [law_apply,univ_inter] using (measure_univ (μ := law k))
  rw [eq,measureReal_def,law_apply,he,volume.addHaar_smul,mul_left_comm,norm,mul_one]
  simp [abs_of_pos (pow_pos hp k), ENNReal.toReal_ofReal (pow_pos hp k).le]

theorem max_tail (k : ℕ) (hz : 0 ≤ z) (hz' : z < 1) :
    (law k).real {y | z < Z y} ≤ (k + 1 : ℝ) * (1 - z)^k := by
  let f := fun i : Fin (k + 1) => {y : Vec k | z < X y i}
  have sub : {y : Vec k | z < Z y} ⊆ ⋃ i ∈ Finset.univ, f i := by
    intro y hy
    obtain ⟨i,hi⟩ := Z_attained y
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,show z < X y i by rw [hi]; exact hy⟩
  refine (measureReal_mono sub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  simp [f,marginal hz hz']

def H (s : ℝ) := 1 + s - √(s / (1 + s))
def moment (k : ℕ) := ∫ y, R y ^ (k + 1) ∂law k

theorem H_range (hs : 0 ≤ s) : 0 ≤ H s ∧ H s ≤ 1 + s := by
  have h : √(s / (1 + s)) < 1 := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
    ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  unfold H; constructor <;> linarith [Real.sqrt_nonneg (s / (1+s))]

theorem layer_bound (k : ℕ) (hs : 0 < s) :
    (law k).real {y | 1 + s ≤ R y} * (1 + s)^k ≤ (k + 1 : ℝ) * H s ^ k := by
  let z := √(s / (1+s)) / (1+s)
  have hp : 0 < 1+s := by positivity
  have hz : 0 ≤ z := by unfold z; positivity
  have hz' : z < 1 := by
    have h : √(s / (1 + s)) < 1 := (Real.sqrt_lt' (by norm_num : (0:ℝ)<1)).mpr
      ((div_lt_iff₀ hp).mpr (by linarith))
    exact (div_lt_one hp).mpr (by linarith)
  have h : (law k).real {y | 1 + s ≤ R y} ≤ (law k).real {y | z < Z y} := by
    rw [← measureReal_congr (show {y : Vec k | 1 + s ≤ R y} ∩ simplex k =ᵐ[law k]
      {y | 1 + s ≤ R y} by filter_upwards [ae_simplex] with y hy; exact and_iff_left hy)]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro y ⟨hy,hx⟩
    have hc := radial_cube_strict hx (by linarith : 1 < 1+s) hy
    change z < Z y
    unfold z
    rw [div_lt_iff₀ hp, Real.sqrt_lt' (mul_pos (Z_range hx).1 hp),div_lt_iff₀ hp]
    linarith
  have he : (1-z) * (1+s) = H s := by unfold H z; field_simp
  apply (mul_le_mul_of_nonneg_right (h.trans (max_tail k hz hz')) (pow_pos hp k).le).trans
  rw [mul_assoc,← mul_pow,he]

theorem integrable_R (k : ℕ) : Integrable (fun y => R y ^ (k + 1)) (law k) := by
  refine (integrable_const ((7/5 : ℝ)^(k+1))).mono'
    ((measurable_R.pow_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_simplex] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans (R_ge _)) _)]
  exact pow_le_pow_left₀ (zero_le_one.trans (R_ge _)) (radial_bound hy (R_ge _) le_rfl).le _

theorem moment_ge (k : ℕ) : 1 ≤ moment k := by
  have h := integral_mono (integrable_const (μ := law k) (1:ℝ)) (integrable_R k)
    (fun y => one_le_pow₀ (R_ge y))
  simpa [moment] using h

def layers (k : ℕ) (s : ℝ) (y : Vec k) :=
  {x : Vec k | 1+s ≤ R x}.indicator (fun _ => (1+s)^k) y

theorem layer_integrable (k : ℕ) (a : ℝ) : Integrable (Function.uncurry (layers k))
    ((volume.restrict (Ioc a (2/5 : ℝ))).prod (law k)) := by
  have hi : IntegrableOn (fun s : ℝ => (1+s)^k) (Ioc a (2/5)) :=
    (show Continuous (fun s : ℝ => (1+s)^k) by fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hm : MeasurableSet {p : ℝ × Vec k | 1+p.1 ≤ R p.2} :=
    measurableSet_le (measurable_const.add measurable_fst) (measurable_R.comp measurable_snd)
  exact (hi.integrable.comp_fst (ν := law k)).indicator hm

theorem layer_lower {a b : ℝ} (y : Vec k) (hy : y ∈ simplex k)
    (hb : min (R y) (1 + a) ^ (k + 1) ≤ b) :
    R y ^ (k+1) ≤ b + (k+1 : ℝ) *
      ∫ s in Ioc a (2/5 : ℝ), layers k s y := by
  have he : (fun s => layers k s y) = (Iic (R y - 1)).indicator (fun s => (1+s)^k) := by
    ext s; simp [layers,indicator,le_sub_iff_add_le',add_comm]
  have hu := radial_bound hy (R_ge y) le_rfl
  have eq : Ioc a (2/5 : ℝ) ∩ Iic (R y - 1) = Ioc a (R y - 1) := by
    ext; simp only [mem_inter_iff,mem_Ioc,mem_Iic]; constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨h,l⟩; exact ⟨⟨h,by linarith⟩,l⟩
  rw [he,setIntegral_indicator measurableSet_Iic,eq]
  rcases le_total a (R y - 1) with h|h
  · rw [min_eq_right (by linarith : 1+a ≤ R y)] at hb
    rw [← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_add_left (fun s => s^k),integral_pow,
      show 1 + (R y - 1) = R y by ring,mul_div_cancel₀ _ (by positivity)]
    linarith
  · rw [Ioc_eq_empty_of_le h,setIntegral_empty,mul_zero,add_zero]
    rwa [min_eq_left (by linarith : R y ≤ 1+a)] at hb

theorem layer_majorant (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 / 5)
    {g : Vec k → ℝ} (hg : Integrable g (law k))
    (hb : ∀ y, min (R y) (1 + a) ^ (k + 1) ≤ g y) :
    moment k ≤ (∫ y, g y ∂law k) + (k+1 : ℝ)^2 * ∫ s in a..(2/5 : ℝ), H s ^ k := by
  have hi := layer_integrable k a
  have h₁ := integral_mono_ae (integrable_R k)
    (hg.add (hi.integral_prod_right.const_mul (k + 1 : ℝ)))
    (by filter_upwards [ae_simplex] with y hy; exact layer_lower y hy (hb y))
  simp only [Pi.add_apply,integral_add hg (hi.integral_prod_right.const_mul _),
    integral_const_mul] at h₁
  refine h₁.trans ?_
  rw [sq,mul_assoc,intervalIntegral.integral_of_le ha']
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Function.uncurry_apply_pair]
  rw [← integral_integral_swap (f := layers k) hi, ← integral_const_mul]
  have hg : IntegrableOn (fun s => (k+1 : ℝ) * H s ^ k) (Ioc a (2/5)) := by
    apply ContinuousOn.integrableOn_Icc _ |>.mono_set Ioc_subset_Icc_self
    unfold H
    fun_prop (disch := intro x hx; linarith [hx.1])
  apply integral_mono_ae hi.integral_prod_left hg
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change (∫ y, layers k s y ∂law k) ≤ _
  unfold layers
  rw [integral_indicator_const _ (measurableSet_le measurable_const measurable_R),smul_eq_mul]
  exact layer_bound k (ha.trans_lt hs.1)

theorem layer_moment (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2 / 5) :
    moment k ≤ (1+a)^(k+1) + (k+1 : ℝ)^2 * ∫ s in a..(2/5 : ℝ), H s ^ k := by
  simpa using layer_majorant k ha ha' (integrable_const ((1+a)^(k+1)))
    (fun y => pow_le_pow_left₀ (le_min (zero_le_one.trans (R_ge y)) (by linarith))
      (min_le_right _ _) _)

end Ngon
