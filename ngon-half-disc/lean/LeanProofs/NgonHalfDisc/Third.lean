import LeanProofs.NgonHalfDisc.Rational
import LeanProofs.NgonHalfDisc.Binomial
noncomputable section
open MeasureTheory Real Set
namespace Ngon

lemma avg_error (k j : ℕ) {f g : Vec k → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : Integrable f (law k)) (hg : Integrable g (law k))
    (h : ∀ y ∈ simplex k, |f y - g y| ≤ c*S (j+1) y) :
    |(∫ y, f y ∂law k) - ∫ y, g y ∂law k| ≤ c*(j+1).factorial/((k:ℝ)+1)^j := by
  rw [← integral_sub hf hg]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae (hf.sub hg).abs ((int_S (j+1) k).const_mul c)
    (ae_simplex.mono h)).trans
  rw [integral_const_mul,moment_formula,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (den_ge (by positivity) _)

lemma error_one (k : ℕ) :
    |(∫ y, (R y-1)^1 ∂law k) -
      (A*(6/den ((k:ℝ)+1) 2) + 3*A^2*((720+36*k)/den ((k:ℝ)+1) 5)
       - B*(120/den ((k:ℝ)+1) 4))| ≤ 50400000/((k:ℝ)+1)^6 := by
  have h₁ := (int_S 3 k).const_mul A
  have h₂ := (int_S_pow (by norm_num : 1 ≤ 3) 2 k).const_mul (3*A^2)
  have ha : Integrable (fun y => A*S 3 y + 3*A^2*S 3 y^2) (law k) := h₁.add h₂
  have hb : Integrable (fun y => A*S 3 y + 3*A^2*S 3 y^2 - B*S 5 y) (law k) :=
    ha.sub ((int_S 5 k).const_mul _)
  have h := avg_error k 6 (by norm_num : (0:ℝ) ≤ 10000) (int_shift k) hb (fun _ => approx_two)
  rw [integral_sub ha ((int_S 5 k).const_mul _),integral_add h₁ h₂,
    integral_const_mul,integral_const_mul,integral_const_mul,moment_formula k 2,moment_square,
    moment_formula k 4] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

lemma error_more (k d : ℕ) :
    |(∫ y, (R y-1)^(d+1) ∂law k) - A^(d+1)*(∫ y, S 3 y^(d+1) ∂law k)| ≤
    2100*((d:ℝ)+1)*3^d*(2*d+4+1).factorial/((k:ℝ)+1)^(2*d+4) := by
  have h := avg_error k (2*d+4) (by positivity : 0 ≤ 2100*((d:ℝ)+1)*3^d)
    (int_shift_pow (d+1) k) ((int_S_pow (by norm_num : 1 ≤ 3) (d+1) k).const_mul (A^(d+1)))
    (fun y hy => by rw [← mul_pow]; exact approx_pow hy d)
  rwa [integral_const_mul] at h

lemma choose23 (m : ℕ) (hm : 2 ≤ m) : (m.choose 2 : ℝ) = (m:ℝ)*(m-1)/2 ∧
    (m.choose 3 : ℝ) = (m:ℝ)*(m-1)*(m-2)/6 := by
  have h := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq m 1)
  have h' := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq m 2)
  norm_num [Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_sub hm] at h h'
  constructor
  · linarith
  · linarith [congrArg (fun z : ℝ => z*((m:ℝ)-2)) h]

lemma trunc_four (k : ℕ) (hk : 2 ≤ k) :
    truncation k 4 =
    1 + ((k:ℝ)+1)*(∫ y, (R y-1)^1 ∂law k) +
    ((k:ℝ)+1)*k/2*(∫ y, (R y-1)^2 ∂law k) +
    ((k:ℝ)+1)*k*((k:ℝ)-1)/6*(∫ y, (R y-1)^3 ∂law k) := by
  unfold truncation poly
  rw [integral_finsetSum _ (fun i _ => (int_shift_pow i k).const_mul _)]
  obtain ⟨h,h'⟩ := choose23 (k+1) (by omega)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,integral_const_mul,
    h,h',Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,pow_zero,integral_const,
    probReal_univ,one_smul,one_mul,Nat.cast_add]
  ring

lemma scale_error {x y c t m : ℝ} {d : ℕ} (hm : 1 ≤ m) (_hc : 0 ≤ c)
    (ht : 0 ≤ t) (ht' : t ≤ m^d) (he : |x-y| ≤ c / m^(d+4)) :
    |t*x-t*y| ≤ c/m^4 := by
  rw [← mul_sub,abs_mul,abs_of_nonneg ht]
  have hp := zero_lt_one.trans_le hm
  apply (mul_le_mul ht' he (abs_nonneg _) (by positivity)).trans
  rw [pow_add]; field_simp; exact le_rfl

theorem trunc_error (k : ℕ) (hk : 2 ≤ k) :
    |truncation k 4 - rationalPart ((k:ℝ)+1)| ≤ 30000000000/((k:ℝ)+1)^4 := by
  have hm : 1 ≤ (k:ℝ)+1 := by simp
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h₁ := error_one k
  have h₂ := error_more k 1
  have h₃ := error_more k 2
  rw [moment_square] at h₂
  rw [moment_cube] at h₃
  norm_num [Nat.factorial] at h₂ h₃
  have he (d : ℕ) : ((k:ℝ)+1)^(d+4) ≤ ((k:ℝ)+1)^(d+5) :=
    pow_le_pow_right₀ hm (by omega)
  have ha := scale_error (d := 1) hm (by norm_num : (0:ℝ) ≤ 50400000)
    (by positivity : 0 ≤ (k:ℝ)+1) (by simp) (h₁.trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (he 1)))
  have hb := scale_error (d := 2) hm (by norm_num : (0:ℝ) ≤ 63504000)
    (by positivity : 0 ≤ ((k:ℝ)+1)*k/2) (by nlinarith) h₂
  have hc := scale_error (d := 3) hm (by norm_num : (0:ℝ) ≤ 20575296000)
    (by have h : 0 ≤ (k:ℝ)-1 := by linarith
        positivity : 0 ≤ ((k:ℝ)+1)*k*((k:ℝ)-1)/6)
    (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) 3,sq_nonneg (k:ℝ)])
    (h₃.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) (he 3)))
  rw [trunc_four k hk,rationalPart,add_sub_cancel_right,
    show (k:ℝ)+1-2 = (k:ℝ)-1 by ring]
  obtain ⟨a,b⟩ := abs_le.mp ha
  obtain ⟨c,d⟩ := abs_le.mp hb
  obtain ⟨e,f⟩ := abs_le.mp hc
  apply abs_le.mpr
  have hsum : (50400000:ℝ)/((k:ℝ)+1)^4 + 63504000/((k:ℝ)+1)^4 +
      20575296000/((k:ℝ)+1)^4 ≤ 30000000000/((k:ℝ)+1)^4 := by
    rw [← add_div,← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  constructor <;> linarith only [a,b,c,d,e,f,hsum]

theorem third_order :
    ∃ c : ℝ, ∀ n : ℕ, 4 ≤ n →
      |(1-p n) / (n / (2:ℝ)^(n-1)) - bracket ((n:ℝ)-1)| ≤ c/((n:ℝ)-1)^4 := by
  obtain ⟨c,h⟩ := rational_bound
  refine ⟨(2*3^4*(2*4+1).factorial + tailC (4+2)) + 30000000000 + c, ?_⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [Nat.cast_add,Nat.cast_ofNat,show k+2-1 = k+1 by omega,ratio_eq k (by omega),
    show (k:ℝ)+2-1 = (k:ℝ)+1 by ring,add_div,add_div]
  have h₁ := binomial_order k 4 (by omega) (by omega)
  have h₂ := trunc_error k (by omega)
  have h₃ := h ((k:ℝ)+1) (by simp)
  apply (abs_sub_le _ (rationalPart ((k:ℝ)+1)) _).trans
  exact add_le_add ((abs_sub_le _ (truncation k 4) _).trans (add_le_add h₁ h₂)) h₃
end Ngon
