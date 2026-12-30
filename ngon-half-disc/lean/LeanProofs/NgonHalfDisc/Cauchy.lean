import LeanProofs.NgonHalfDisc.Precision
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.SqrtDeriv
noncomputable section
open Complex Set Metric
namespace Ngon.Quad

def auxG (z : ℂ) := dslope Complex.exp 0 (2*z)
def auxH (z : ℂ) := (Complex.sqrt (auxG z))⁻¹

lemma auxG_eq (z : ℂ) : 2*z * auxG z = exp (2*z) - 1 := by
  simpa [auxG,smul_eq_mul] using sub_smul_dslope exp 0 (2*z)

lemma auxG_zero : auxG 0 = 1 := by
  rw [auxG,mul_zero,dslope_same,(hasDerivAt_exp _).deriv,exp_zero]

lemma exp_small {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖exp x - 1 - x‖ ≤ ‖x‖*(3/4) := by
  have h := Complex.exp_bound' (x := x) (n := 4) (by norm_num; linarith)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have he : exp x - 1 - x =
      exp x - (1+x+x^2/2+x^3/6) + (x^2/2+x^3/6) := by ring
  rw [he]
  apply (norm_add_le _ _).trans
  have ha := norm_add_le (x^2/2) (x^3/6)
  norm_num [norm_div,norm_pow] at ha
  have ht (d : ℕ) : ‖x‖^(d+1) ≤ ‖x‖^d := pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)
  apply (add_le_add h ha).trans
  linear_combination 3/4 * ht 1 + 1/4 * ht 2 + 1/12 * ht 3

lemma auxG_bound {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ‖auxG z-1‖ ≤ 3/4 := by
  by_cases h : z = 0
  · norm_num [h,auxG_zero]
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (show (2:ℂ)*z ≠ 0 by simp [h]))
  rw [← norm_mul,mul_sub,auxG_eq,mul_one]
  exact exp_small (by rw [norm_mul]; norm_num; linarith)

lemma auxH_spec {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    DifferentiableAt ℂ auxH z ∧ ‖auxH z‖ ≤ 2 := by
  have h := auxG_bound hz
  have hr : 0 < (auxG z).re := by
    have he := abs_re_le_norm (auxG z-1)
    rw [sub_re,one_re] at he
    linarith [(abs_le.mp (he.trans h)).1]
  have hn : auxG z ≠ 0 := fun e => by rw [e] at hr; simp at hr
  have hs : Complex.sqrt (auxG z)^2 = auxG z := by
    rw [sqrt_eq_exp hn,sq,← exp_add,add_halves,exp_log hn]
  have hp : 1/2 ≤ ‖Complex.sqrt (auxG z)‖ := by
    have he := congrArg norm hs
    rw [norm_pow] at he
    have h₁ := norm_sub_norm_le (1:ℂ) (auxG z)
    rw [norm_one,norm_sub_rev] at h₁
    nlinarith [norm_nonneg (Complex.sqrt (auxG z))]
  have hd : AnalyticAt ℂ auxG z :=
    (analyticAt_cexp.dslope 0).comp (show AnalyticAt ℂ (fun t : ℂ => 2*t) z by fun_prop)
  refine ⟨((Complex.differentiableAt_sqrt (mem_slitPlane_iff.mpr (Or.inl hr))).comp z
    hd.differentiableAt).inv (norm_pos_iff.mp (by change 0 < ‖Complex.sqrt (auxG z)‖; linarith)),?_⟩
  rw [auxH,norm_inv,inv_le_iff_one_le_mul₀ (by linarith : 0 < ‖Complex.sqrt (auxG z)‖)]
  linarith

def term (z : ℂ) (n : ℕ) := (n.factorial : ℂ)⁻¹ * z^n * iteratedDeriv n auxH 0
lemma auxH_disk : DifferentiableOn ℂ auxH (closedBall 0 (1/2)) := by
  intro z hz
  exact (auxH_spec (by simpa using hz : ‖z‖ ≤ 1/2)).1.differentiableWithinAt

lemma term_bound {z : ℂ} (hz : ‖z‖ ≤ 1/4) (n : ℕ) :
    ‖term z n‖ ≤ 2*(1/2)^n := by
  have h := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ)<1/2) (auxH_disk.diffContOnCl_ball subset_rfl)
    (C := 2) (fun x hx => (auxH_spec (by simpa using (mem_sphere.mp hx).le)).2)
  rw [term,norm_mul,norm_mul,norm_inv,norm_natCast,norm_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz n)
    (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)) h (norm_nonneg _) (by positivity)).trans
  rw [show (1:ℝ)/4 = (1/2)*(1/2) by norm_num,mul_pow]
  field_simp
  exact le_rfl

theorem cauchy_error {z : ℂ} (hz : ‖z‖ ≤ 1/4) (N : ℕ) :
    ‖auxH z - ∑ n ∈ Finset.range (N+1), term z n‖ ≤ 2/2^N := by
  have hs : HasSum (term z) (auxH z) := by
    unfold term
    simpa only [sub_zero,smul_eq_mul,mul_assoc] using
      hasSum_taylorSeries_on_ball (auxH_disk.mono ball_subset_closedBall)
        (show z ∈ Metric.ball (0:ℂ) (1/2) by simpa using (show ‖z‖ < 1/2 by linarith))
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (2*(1/2)^(N+1))
  apply (((hasSum_nat_add_iff' (N+1)).mpr hs).norm_le_of_bounded ht (fun n => ?_)).trans
  · rw [pow_succ,div_pow,one_pow]; field_simp; linarith
  exact (term_bound hz (n+(N+1))).trans_eq (by rw [pow_add]; ring)

open scoped ComplexOrder
lemma auxH_real {x : ℝ} (hx : x ≠ 0) : auxH (ofReal (x^2/2)) = ↑(D x) := by
  have hp := sq_pos_of_ne_zero hx
  have hg : auxG (ofReal (x^2/2)) = ofReal ((Real.exp (x^2)-1)/x^2) := by
    have he := auxG_eq (ofReal (x^2/2))
    rw [show 2*(ofReal (x^2/2)) = ofReal (x^2) by push_cast; ring] at he
    conv => rhs; rw [ofReal_div]
    rw [ofReal_sub,ofReal_exp,ofReal_one,eq_div_iff (by exact_mod_cast hp.ne'),
      mul_comm]
    exact he
  have ht : 0 < (Real.exp (x^2)-1)/x^2 :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)) hp
  have hd : (Real.sqrt ((Real.exp (x^2)-1)/x^2))⁻¹ = D x := by
    apply le_antisymm
    · apply le_of_sq_le_sq _ (D_nonneg _)
      rw [inv_pow,Real.sq_sqrt ht.le,inv_div]
      exact (div_le_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))).mpr (D_sq hx).ge
    apply le_of_sq_le_sq _ (by positivity)
    rw [inv_pow,Real.sq_sqrt ht.le,inv_div]
    exact (le_div_iff₀ (sub_pos.mpr (Real.one_lt_exp_iff.mpr hp))).mpr (D_sq hx).le
  rw [auxH,hg,Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr ht.le),ofReal_re,
    ← ofReal_inv,hd]

lemma product_error {a b c A B C : ℂ} {e : ℝ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h : 0 ≤ e)
    (h₁ : ‖a-A‖ ≤ e) (h₂ : ‖b-B‖ ≤ e) (h₃ : ‖c-C‖ ≤ e) :
    ‖a*b*c-A*B*C‖ ≤ (1+e)^3-1 := by
  have hu : ‖A‖ ≤ 1+e := by linarith [norm_sub_norm_le a A, norm_sub_norm_le A a,norm_sub_rev A a]
  have hv : ‖B‖ ≤ 1+e := by linarith [norm_sub_norm_le B b,norm_sub_rev B b]
  rw [show a*b*c-A*B*C = (a-A)*b*c+A*(b-B)*c+A*B*(c-C) by ring]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul]
  rw [show (1+e)^3-1 = e*1*1+(1+e)*e*1+(1+e)*(1+e)*e by ring]
  gcongr

def truncated (N : ℕ) (x : ℝ) :=
  ∑ n ∈ Finset.range (N+1), term (ofReal (x^2/2)) n

theorem product_tail (N : ℕ) {x : Vec 3} (hx : x ∈ Ngon.Quad.ball) (hz : x ∈ nz) :
    ‖(J x : ℂ) - ∏ i, truncated N (x i)‖ ≤ (1+2/2^N)^3-1 := by
  have hu : size x ≤ 1/2 :=
    (show size x < rad^2 from hx).le.trans (by nlinarith [rad_pos,radius_interval.2])
  have hs (i : Fin 3) := le_trans (Finset.single_le_sum (f := fun j => x j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)) hu
  have h (i : Fin 3) : ‖(D (x i) : ℂ)‖ ≤ 1 := by
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (D_nonneg _)]
    exact (D_refined (hz i) (hs i)).2.2.1
  have e (i : Fin 3) : ‖(D (x i) : ℂ)-truncated N (x i)‖ ≤ 2/2^N := by
    rw [← auxH_real (hz i)]
    apply cauchy_error
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [hs i]
  rw [J,Fin.prod_univ_three,ofReal_mul,ofReal_mul,Fin.prod_univ_three]
  exact product_error (h 0) (h 1) (h 2) (by positivity) (e 0) (e 1) (e 2)
end Ngon.Quad
