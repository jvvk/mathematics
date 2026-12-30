import LeanProofs.NgonHalfDisc.Tail

/-! The explicit bound for all n ≥ 26. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {s a b : ℝ}

theorem H_int (k : ℕ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x => H x ^ k) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  unfold H
  fun_prop (disch := intro x hx; linarith [hx.1])

lemma H_sqrt {c d : ℝ} (hs : 0 ≤ s) (hd : √s ≤ d) (hc : 0 ≤ c + d)
    (he : (c + d)^2 * (1 + s) ≤ 1) : H s ≤ 1 - c * √s := by
  have h : (c + d) * √s ≤ √(s / (1+s)) := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,Real.sq_sqrt hs,
      le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right he hs]
  unfold H
  nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg s]

lemma H_small (hs : 0 ≤ s) (hu : s ≤ 1 / 16) : H s ≤ 1 - 7 / 10 * √s :=
  H_sqrt (d := 1/4) hs (sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    (by norm_num) (by linarith)

lemma H_large (hs : 1 / 16 ≤ s) (hu : s ≤ 2 / 5) : H s ≤ 0.866 := by
  unfold H
  rw [sub_le_comm, Real.le_sqrt (by linarith) (div_nonneg (by linarith) (by linarith)),
    le_div_iff₀ (by linarith)]
  have h := mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hu)
  linarith [mul_nonneg h (show 0 ≤ s + 1.7305 by linarith)]

private lemma beta_integral (k : ℕ) :
    (∫ x in (0:ℝ)..1, (1-x)^k * (200/49*x)) =
      200/49 / (((k : ℝ)+1)*(k+2)) := by
  let f := fun x : ℝ => x^k - x^(k+1)
  have he : (fun x : ℝ => (1-x)^k * (200/49*x)) = fun x => 200/49 * f (1-x) := by
    ext x; unfold f; rw [pow_succ]; ring
  rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left f,
    sub_self,sub_zero]
  unfold f
  rw [intervalIntegral.integral_sub (by exact Continuous.intervalIntegrable (by fun_prop) _ _)
    (by exact Continuous.intervalIntegrable (by fun_prop) _ _),integral_pow,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  field_simp; ring

theorem first_integral (k : ℕ) :
    (∫ s in (0:ℝ)..(1/16), H s ^ k) ≤ 200/49 / (((k : ℝ)+1)*(k+2)) := by
  let g := fun s : ℝ => (1-7/10 * √s)^k
  let f := fun x : ℝ => 100/49 * x^2
  let d := fun x : ℝ => 200/49 * x
  have hd (x : ℝ) : HasDerivAt f (d x) x := by
    unfold f d
    convert (hasDerivAt_pow 2 x).const_mul (100/49 : ℝ) using 1
    norm_num; ring
  have hg : Continuous g := by unfold g; fun_prop
  calc
    _ ≤ ∫ s in (0:ℝ)..(1/16), g s := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (H_int k le_rfl (by norm_num)) (hg.intervalIntegrable _ _)
      exact fun _ h => pow_le_pow_left₀ (H_range h.1).1 (H_small h.1 h.2) _
    _ ≤ ∫ s in f 0..f 1, g s := by
      apply intervalIntegral.integral_mono_interval (by unfold f; norm_num) (by norm_num)
        (by unfold f; norm_num) _ (hg.intervalIntegrable _ _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h : √s ≤ 10/7 := sqrt_le_iff.mpr ⟨by norm_num,by unfold f at hs; linarith [hs.2]⟩
      exact pow_nonneg (by linarith : 0 ≤ 1 - 7/10 * √s) _
    _ = _ := by
      rw [← intervalIntegral.integral_comp_mul_deriv (fun x _ => hd x)
        (by unfold d; fun_prop) hg, ← beta_integral]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have h : √(f x) = 10/7 * x := by
        rw [show f x = (10/7*x)^2 by unfold f; ring,Real.sqrt_sq (by have := hx.1; positivity)]
      simp only [Function.comp_apply,g,d,h,show (7:ℝ)/10 * (10/7*x) = x by ring]

theorem second_integral (k : ℕ) :
    (∫ s in (1/16:ℝ)..(2/5), H s ^ k) ≤ 27/80 * 0.866^k := by
  have h := intervalIntegral.integral_mono_on (by norm_num : (1/16:ℝ) ≤ 2/5)
    (H_int k (by norm_num) (by norm_num))
    (intervalIntegrable_const (c := (0.866:ℝ)^k))
    (fun s hs => pow_le_pow_left₀ (H_range (by linarith [hs.1] : 0 ≤ s)).1
      (H_large hs.1 hs.2) k)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith

theorem geo_bound (k : ℕ) (hk : 24 ≤ k) :
    ((k:ℝ)+1)^2 * (27/80 * 0.866^k) < 12 - 1 - 200/49 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    push_cast
    rw [pow_succ (0.866:ℝ)]
    have h : (k:ℝ) ≥ 24 := by exact_mod_cast hk
    have h' : ((k:ℝ)+1+1)^2 * 0.866 ≤ (k+1)^2 := by
      nlinarith [sq_nonneg ((k:ℝ)-24)]
    linarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ (0.866:ℝ)^k by positivity)]

theorem moment_lt (k : ℕ) (hk : 24 ≤ k) : moment k < 12 := by
  have h := layer_moment k le_rfl (by norm_num)
  rw [add_zero,one_pow,← intervalIntegral.integral_add_adjacent_intervals
    (H_int k le_rfl (by norm_num : (0:ℝ) ≤ 1/16)) (H_int k (by norm_num) (by norm_num))] at h
  have h' : ((k:ℝ)+1)^2 * (200/49 / ((k+1)*(k+2))) ≤ 200/49 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left (add_le_add (first_integral k) (second_integral k))
    (sq_nonneg ((k:ℝ)+1)),geo_bound k hk]

theorem upper_bound (n : ℕ) (hn : 3 ≤ n) : p n ≤ 1 - n / (2 : ℝ)^(n - 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have h := largest_gap k (by omega)
  simp only [Nat.cast_add,Nat.cast_ofNat,show k+2-1 = k+1 by omega]
  change 1 - p (k+2) = _ * moment k at h
  linarith [mul_le_mul_of_nonneg_left (moment_ge k)
    (show 0 ≤ ((k:ℝ)+2)/2^(k+1) by positivity)]

theorem uniform_bound (n : ℕ) (hn : 26 ≤ n) :
    1 - 12 * n / (2:ℝ)^(n-1) ≤ p n ∧ p n ≤ 1 - n / (2:ℝ)^(n-1) := by
  refine ⟨?_,upper_bound n (by omega)⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have h := largest_gap k (by omega)
  change 1 - p (k+2) = _ * moment k at h
  rw [show k+2-1 = k+1 by omega,Nat.cast_add,Nat.cast_ofNat,mul_div_assoc]
  linarith [mul_le_mul_of_nonneg_left (moment_lt k (by omega)).le
    (show 0 ≤ ((k:ℝ)+2)/2^(k+1) by positivity)]

theorem five_nines (n : ℕ) (hn : 26 ≤ n) : 0.99999 < p n := by
  apply lt_of_lt_of_le _ (uniform_bound n hn).1
  have h : 12 * (n:ℝ) / 2^(n-1) < 0.00001 := by
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      apply lt_of_le_of_lt _ ih
      rw [Nat.succ_sub_one,show (2:ℝ)^n = 2^(n-1) * 2 by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      push_cast
      have h : (26:ℝ) ≤ n := by exact_mod_cast hn
      field_simp
      linarith
  linarith
end Ngon
