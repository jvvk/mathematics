import LeanProofs.NgonHalfDisc.Refine
noncomputable section
open MeasureTheory Real Set Finset
namespace Ngon
def poly (m d : ℕ) (s : ℝ) := ∑ i ∈ range d, (m.choose i : ℝ)*s^i

lemma split_poly (m d : ℕ) (h : d ≤ m+1) (s : ℝ) :
    (1+s)^m = poly m d s + ∑ i ∈ range (m+1-d), (m.choose (d+i) : ℝ)*s^(d+i) := by
  rw [add_comm,add_pow]
  simp only [one_pow,mul_one,mul_comm (s^_) (↑(m.choose _):ℝ)]
  have e := sum_range_add (fun i => (m.choose i : ℝ)*s^i) d (m+1-d)
  rw [Nat.add_sub_of_le h] at e
  exact e

lemma poly_lower (m d : ℕ) (h : d ≤ m+1) {s : ℝ} (hs : 0 ≤ s) :
    poly m d s ≤ (1+s)^m := by
  rw [split_poly m d h]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

lemma poly_upper (m d : ℕ) (h : d ≤ m+1) {s t : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ t) (hu : (m:ℝ)*s ≤ 1/2) :
    (1+s)^m ≤ poly m d t + 2*(m:ℝ)^d*t^d := by
  rw [split_poly m d h]
  apply add_le_add
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs ht i)
      (by positivity)
  have H (n : ℕ) : (∑ i ∈ range n, ((m:ℝ)*s)^i) ≤ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ]
      rw [← sum_mul,pow_zero]
      linarith [mul_le_mul ih hu (by positivity) (by norm_num)]
  calc
    _ ≤ ∑ i ∈ range (m+1-d), ((m:ℝ)*s)^(d+i) := by
      apply sum_le_sum; intro i _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow m (d+i))
        (by positivity)
    _ ≤ _ := by
      simp_rw [pow_add,← mul_sum]
      rw [mul_comm, mul_assoc (2:ℝ),← mul_pow]
      exact mul_le_mul (H _) (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left ht (by positivity)) _) (by positivity) (by norm_num)

def tailC (a : ℕ) : ℝ := (2*a).factorial * (400:ℝ)^a

lemma decay_all {k : ℕ} (hk : 1 ≤ k) (a : ℕ) {s : ℝ}
    (hs : (1/4)/(k+1 : ℝ) ≤ s) (hu : s ≤ 2/5) :
    H s ^ k ≤ tailC a / ((k:ℝ)+1)^a := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  let t := (k:ℝ) * (1/5 * √s)
  have ht : 0 < t := by unfold t; positivity
  have ht' : ((k:ℝ)+1)/400 ≤ t^2 := by
    unfold t
    rw [mul_pow,mul_pow,Real.sq_sqrt hp.le]
    have h₁ := (div_le_iff₀ (by positivity : (0:ℝ) < k+1)).mp hs
    have h₂ : 1/4 ≤ 2 * s * k := by nlinarith
    linarith [mul_le_mul_of_nonneg_left h₂ hk0.le]
  calc
    _ ≤ exp (-(1/5 * √s)) ^ k := pow_le_pow_left₀ (H_range hp.le).1
      ((H_all hp.le hu).trans (by linarith [add_one_le_exp (-(1/5 * √s))])) _
    _ = 1 / exp t := by rw [← exp_nat_mul,mul_neg,exp_neg,one_div (exp t)]
    _ ≤ 1 / ((((k:ℝ)+1)/400)^a / (2*a).factorial) := by
      apply one_div_le_one_div_of_le (by positivity)
      apply le_trans _ (Real.pow_div_factorial_le_exp t ht.le (2*a))
      rw [pow_mul]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht' a) (by positivity)
    _ = _ := by unfold tailC; rw [div_pow]; field_simp

lemma int_shift_pow (d k : ℕ) : Integrable (fun y => (R y - 1)^d) (law k) := by
  refine (integrable_const (1:ℝ)).mono' (((measurable_R.sub
    measurable_const).pow_const _).aestronglyMeasurable) ?_
  filter_upwards [ae_simplex] with y hy
  have hs := sub_nonneg.mpr (R_ge y)
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hs _)]
  exact pow_le_one₀ hs (by linarith [radial_bound hy (R_ge _) le_rfl])

lemma shift_moment_le (d k : ℕ) :
    (∫ y, (R y-1)^d ∂law k) ≤ 3^d * (2*d+1).factorial / ((k:ℝ)+1)^(2*d) := by
  have h := integral_mono_ae (int_shift_pow d k) ((int_S (2*d+1) k).const_mul (3^d:ℝ))
    (ae_simplex.mono fun _ hy => shift_power hy d)
  rw [integral_const_mul,moment_formula,← mul_div_assoc] at h
  exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (den_ge (by positivity) _))

def truncation (k d : ℕ) := ∫ y, poly (k+1) d (R y-1) ∂law k

theorem binomial_order (k d : ℕ) (hk : 1 ≤ k) (hd : d ≤ k+2) :
    |moment k - truncation k d| ≤
      (2*3^d*(2*d+1).factorial + tailC (d+2)) / ((k:ℝ)+1)^d := by
  have hI : Integrable (fun y => poly (k+1) d (R y-1)) (law k) :=
    integrable_finsetSum _ fun i _ => (int_shift_pow i k).const_mul _
  have hl : truncation k d ≤ moment k := by
    apply integral_mono hI (integrable_R k)
    intro y
    simpa using poly_lower _ _ hd (sub_nonneg.mpr (R_ge y))
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  have ha : (1/4)/((k:ℝ)+1) ≤ 2/5 := by
    rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := layer_majorant k (by positivity) ha (hI.add
    ((int_shift_pow d k).const_mul (2*((k:ℝ)+1)^d))) (by
      intro y
      let x := min (R y) (1+1/4/((k:ℝ)+1))
      have hx : 1 ≤ x := le_min (R_ge _) (le_add_of_nonneg_right (by positivity))
      have hu : (↑(k+1):ℝ)*(x-1) ≤ 1/2 := by
        push_cast
        have he : x-1 ≤ 1/4/((k:ℝ)+1) := by
          unfold x; linarith [min_le_right (R y) (1+1/4/((k:ℝ)+1))]
        rw [le_div_iff₀ (by positivity)] at he; linarith
      simpa only [Pi.add_apply,
        show 1+(x-1)=x by ring,Nat.cast_add,Nat.cast_one] using
        poly_upper (k+1) d hd (sub_nonneg.mpr hx) (sub_le_sub_right
          (show x ≤ R y from min_le_left _ _) 1) hu)
  have ht := intervalIntegral.integral_mono_on ha (H_int k (by positivity) ha)
    (intervalIntegrable_const (c := tailC (d+2)/((k:ℝ)+1)^(d+2)))
    (fun _ h => decay_all hk _ h.1 h.2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at ht
  have he := ht.trans (mul_le_of_le_one_left (by unfold tailC; positivity)
    (by linarith [show (0:ℝ) < 1/4/(k+1:ℝ) by positivity]))
  simp only [Pi.add_apply,integral_add hI ((int_shift_pow d k).const_mul _),
    integral_const_mul] at h
  unfold truncation
  apply sub_le_iff_le_add.mpr
  apply h.trans
  have hh := add_le_add (mul_le_mul_of_nonneg_left (shift_moment_le d k)
    (by positivity : 0 ≤ 2*((k:ℝ)+1)^d))
    (mul_le_mul_of_nonneg_left he (sq_nonneg ((k:ℝ)+1)))
  rw [pow_add, mul_comm 2 d,pow_mul,mul_comm d 2] at hh
  have eq : 2*((k:ℝ)+1)^d * (3^d * (2*d+1).factorial / (((k:ℝ)+1)^d)^2) +
      ((k:ℝ)+1)^2 * (tailC (d+2) / (((k:ℝ)+1)^d*((k:ℝ)+1)^2)) =
      (2*3^d*(2*d+1).factorial + tailC (d+2)) / ((k:ℝ)+1)^d := by field_simp
  linarith
end Ngon
