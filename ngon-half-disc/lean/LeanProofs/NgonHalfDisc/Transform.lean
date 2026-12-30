import LeanProofs.NgonHalfDisc.Quad
import LeanProofs.NgonHalfDisc.Symmetry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Signed square roots of twice the log-cosine variables of section 5. -/
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Ngon.Quad

def E (x : ℝ) := exp (-(x^2) / 2)
def F (x : ℝ) := if 0 < x then arccos (E x) else -arccos (E x)
def D (x : ℝ) := |x| * E x / √(1 - E x^2)
def J (y : Vec 3) := ∏ i, D (y i)
def mapF (y : Vec 3) : Vec 3 := fun i => F (y i)
def size (y : Vec 3) := ∑ i, y i ^ 2
def L := log (4 / π)
def rad := √(2 * L)
def ball : Set (Vec 3) := {y | size y < rad^2}
def nz : Set (Vec 3) := {y | ∀ i, y i ≠ 0}

lemma L_pos : 0 < L := log_pos ((one_lt_div pi_pos).mpr pi_lt_four)
lemma rad_pos : 0 < rad := by unfold rad; have := L_pos; positivity
lemma rad_sq : rad^2 = 2 * L := sq_sqrt (mul_pos (by norm_num) L_pos).le
lemma E_range {x : ℝ} (hx : x ≠ 0) : 0 < E x ∧ E x < 1 :=
  ⟨exp_pos _, exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hx])⟩

theorem D_nonneg (x : ℝ) : 0 ≤ D x := by unfold D E; positivity

theorem D_sq {x : ℝ} (hx : x ≠ 0) : D x ^ 2 * (exp (x^2) - 1) = x^2 := by
  obtain ⟨hp,hu⟩ := E_range hx
  have h : 0 < 1 - E x ^ 2 := by nlinarith
  have he : E x ^ 2 * exp (x^2) = 1 := by
    unfold E; rw [sq,← exp_add,← exp_add,show -(x^2)/2 + -(x^2)/2 + x^2 = 0 by ring,exp_zero]
  unfold D
  rw [div_pow,mul_pow,sq_abs,Real.sq_sqrt h.le,div_mul_eq_mul_div,div_eq_iff h.ne']
  linarith [congrArg (fun a => x^2 * a) he]

lemma deriv_F {x : ℝ} (hx : x ≠ 0) : HasDerivAt F (D x) x := by
  obtain ⟨hp,hu⟩ := E_range hx
  have he : HasDerivAt E (E x * (-x)) x := by
    unfold E
    convert ((hasDerivAt_pow 2 x).neg.div_const 2).exp using 1
    norm_num; ring
  have hf := (hasDerivAt_arccos (by linarith : E x ≠ -1) hu.ne).comp x he
  rcases hx.lt_or_gt with h|h
  · have eq : F =ᶠ[𝓝 x] (fun z => -arccos (E z)) := by
      filter_upwards [eventually_lt_nhds h] with z hz
      simp [F,hz.not_gt]
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    convert hf.neg using 1
    · rfl
    unfold D; rw [abs_of_neg h]; ring
  · have eq : F =ᶠ[𝓝 x] arccos ∘ E := by
      filter_upwards [eventually_gt_nhds h] with z hz
      simp [F,hz]
    apply HasDerivAt.congr_of_eventuallyEq _ eq
    convert hf using 1
    unfold D; rw [abs_of_pos h]; ring

lemma F_props {x : ℝ} (hx : x ≠ 0) :
    F x ≠ 0 ∧ |F x| < π/2 ∧ cos (F x) = E x ∧ (0 < F x ↔ 0 < x) := by
  obtain ⟨h,k⟩ := E_range hx
  have ha : 0 < arccos (E x) := (arccos_nonneg _).lt_of_ne
    (Ne.symm (mt arccos_eq_zero.mp k.not_ge))
  have hb := arccos_lt_pi_div_two.mpr h
  have hc := cos_arccos (by linarith : -1 ≤ E x) k.le
  unfold F; split
  · exact ⟨ha.ne', by rwa [abs_of_pos ha],hc,iff_of_true ha (by assumption)⟩
  · exact ⟨(neg_lt_zero.mpr ha).ne,by rwa [abs_neg,abs_of_pos ha],by rwa [cos_neg],
      iff_of_false (not_lt.mpr (neg_nonpos.mpr ha.le)) (by assumption)⟩

lemma F_onto {a : ℝ} (ha : a ≠ 0) (hu : |a| < π / 2) : ∃ x, x ≠ 0 ∧ F x = a := by
  have hp := cos_pos_of_mem_Ioo (abs_lt.mp hu)
  have ht : cos a < 1 := by
    rw [← cos_abs, ← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (abs_pos.mpr ha)
  let u := √(-2 * log (cos a))
  have hl : 0 < -2 * log (cos a) := by linarith [log_neg hp ht]
  have h : 0 < u := Real.sqrt_pos.mpr hl
  have he : E u = cos a := by
    unfold E u
    rw [sq_sqrt hl.le,show -(-2 * log (cos a))/2 = log (cos a) by ring,exp_log hp]
  have hc : arccos (E u) = |a| := by
    rw [he,← cos_abs, arccos_cos (abs_nonneg _) (by linarith [pi_pos])]
  rcases ha.lt_or_gt with hn|hn
  · exact ⟨-u,ne_of_lt (neg_neg_of_pos h),by
      simp [F,show E (-u) = E u by simp [E],hc,abs_of_neg hn,h.le]⟩
  · exact ⟨u,h.ne',by simp [F,h,hc,abs_of_pos hn]⟩

lemma mapF_inj : InjOn mapF (ball ∩ nz) := by
  intro x hx y hy he
  ext i
  obtain ⟨_,_,hc,hs⟩ := F_props (hx.2 i)
  obtain ⟨_,_,hd,ht⟩ := F_props (hy.2 i)
  have e : F (x i) = F (y i) := congrFun he i
  rw [e,hd] at hc
  have h := exp_injective hc
  rw [e,ht] at hs
  rcases eq_or_eq_neg_of_sq_eq_sq (a := x i) (b := y i)
    (show x i ^ 2 = y i ^ 2 by linarith) with h|h
  · exact h
  · by_cases hp : 0 < x i
    · linarith [hs.mpr hp]
    · linarith [mt hs.mp hp]

lemma mapF_good (y : Vec 3) (hy : y ∈ nz) : mapF y ∈ good ↔ y ∈ ball := by
  have hc (i) := (F_props (hy i)).2.2.1
  have h : ∀ i, |mapF y i| < π/2 := fun i => (F_props (hy i)).2.1
  change (_ ∧ _) ↔ size y < rad^2
  rw [and_iff_right h, rad_sq]
  simp only [mapF,hc,E,← exp_add,size,Fin.sum_univ_three]
  let t := -(y 0 ^ 2)/2 + -(y 1 ^ 2)/2 + -(y 2 ^ 2)/2
  have eq : π < 4 * exp t ↔ -t < L := by
    unfold L
    rw [← exp_lt_exp (x := -t) (y := log (4 / π)),exp_log (by positivity),exp_neg,inv_eq_one_div]
    rw [div_lt_div_iff₀ (exp_pos _) pi_pos,one_mul]
  rw [eq]; unfold t; constructor <;> intro <;> linarith

lemma image_ball : mapF '' (ball ∩ nz) = good ∩ nz := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨(mapF_good y hz).mpr hy,fun i => (F_props (hz i)).1⟩
  · rintro ⟨hx,hz⟩
    choose y hy he using fun i => F_onto (hz i) (hx.1 i)
    have h : mapF y = x := funext he
    exact ⟨y,⟨(mapF_good y hy).mp (h.symm ▸ hx),hy⟩,h⟩

def derivF (y : Vec 3) : Vec 3 →L[ℝ] Vec 3 :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.toSpanSingleton ℝ (D (y i))).comp
    (ContinuousLinearMap.proj i)

lemma det_F (y : Vec 3) : |(derivF y).det| = J y := by
  change |LinearMap.det (derivF y).toLinearMap| = _
  have h : LinearMap.toMatrix' (derivF y).toLinearMap = Matrix.diagonal (fun i => D (y i)) := by
    ext i j
    by_cases he : i = j <;> simp [he,derivF,LinearMap.toMatrix'_apply]
  rw [← LinearMap.det_toMatrix',h,Matrix.det_diagonal,
    abs_of_nonneg (Finset.prod_nonneg (fun i _ => D_nonneg (y i)))]
  rfl

lemma measurable_ball : MeasurableSet ball := measurableSet_lt (by unfold size; fun_prop)
  measurable_const
lemma measurable_nz : MeasurableSet nz := by
  unfold nz; simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const).compl
lemma ae_nz : ∀ᵐ x : Vec 3 ∂volume, x ∈ nz := by
  apply ae_all_iff.mpr
  exact fun i => ae_iff.mpr (by simpa using coord_null i)

theorem jacobian : volume.real good = ∫ y in ball, J y := by
  have hd (x : Vec 3) (hx : x ∈ ball ∩ nz) :
      HasFDerivWithinAt mapF (derivF x) (ball ∩ nz) x := by
    apply HasFDerivAt.hasFDerivWithinAt
    apply hasFDerivAt_pi.mpr
    intro i
    exact (deriv_F (hx.2 i)).hasFDerivAt.comp x (hasFDerivAt_apply i x)
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurable_ball.inter measurable_nz) hd mapF_inj (fun _ => (1:ℝ))
  have he (s : Set (Vec 3)) : s ∩ nz =ᵐ[volume] s := by
    filter_upwards [ae_nz] with x hx
    exact and_iff_left hx
  rw [image_ball,Measure.restrict_congr_set (he good),Measure.restrict_congr_set (he ball)] at h
  simpa [det_F] using h
end Ngon.Quad
