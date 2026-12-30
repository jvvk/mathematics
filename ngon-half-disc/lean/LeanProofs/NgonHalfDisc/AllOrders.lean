import LeanProofs.NgonHalfDisc.Germs
noncomputable section
open MeasureTheory Real Set Filter Topology
namespace Ngon.Series

def binTerm (j k : ℕ) := ((k+1).choose j:ℝ) * avg (sh^j) k

theorem bin_expands (j : ℕ) : Expands (binTerm j) := by
  intro d
  have ha : AnalyticAt ℝ (fun x => down j x / j.factorial) 0 :=
    (down_spec j).fun_div analyticAt_const (by positivity)
  apply (((scaled_shift j j le_rfl) d).times ha).congr
  filter_upwards [eventually_ge_atTop j] with k hk
  rw [binTerm,down_eval k j (by omega),Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  have := M_pos k
  field_simp

lemma trunc_sum (k d : ℕ) :
    truncation k d = ∑ i ∈ Finset.range d, binTerm i k := by
  unfold truncation poly
  rw [integral_finsetSum _ (fun i _ => (int_shift_pow i k).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

theorem moment_expands : Expands moment := by
  intro d
  obtain ⟨g,c,hg,hc,h⟩ := Fits.sum binTerm (Finset.range d) (fun i => bin_expands i d)
  refine ⟨g, (2*3^d*(2*d+1).factorial+tailC (d+2))+c,hg,by unfold tailC; positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (d+1)] with k hk hd
  rw [← trunc_sum] at hk
  apply (abs_sub_le _ (truncation k d) _).trans
  rw [add_mul]
  refine add_le_add ?_ hk
  rw [t,one_div,inv_pow,← div_eq_mul_inv]
  exact binomial_order k d (by omega) (by omega)

-- Successively remove the limiting coefficient. This picks one sequence
-- independent of the order requested in the final estimate.
abbrev Germ := {f : ℕ → ℝ // Expands f}
def lead (f : Germ) := f.property.next.choose
def advance (f : Germ) : Germ :=
  ⟨fun k => M k * (f.val k - lead f),f.property.next.choose_spec.2⟩
def stage (f : Germ) : ℕ → Germ
  | 0 => f
  | n+1 => advance (stage f n)
def coef (f : Germ) (i : ℕ) := lead (stage f i)

theorem exact_remainder (f : Germ) (d k : ℕ) :
    f.val k - (∑ i ∈ Finset.range d, coef f i*t k^i) = (stage f d).val k * t k^d := by
  induction d with
  | zero => simp [stage]
  | succ d ih =>
    rw [Finset.sum_range_succ,← sub_sub,ih,stage,pow_succ]
    change _ = M k * ((stage f d).val k - coef f d) * _
    have he : M k*t k = 1 := by unfold t; have := M_pos k; field_simp
    rw [show ∀ a b : ℝ, M k*a*(b*t k) = (M k*t k)*(a*b) by intros; ring,he]
    ring

theorem common_series (f : Germ) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
    |f.val k - (∑ i ∈ Finset.range d, coef f i*t k^i)| ≤ c*t k^d := by
  have h : Tendsto (stage f d).val atTop (𝓝 (coef f d)) :=
    (stage f d).property.next.choose_spec.1
  refine ⟨|coef f d|+1,by positivity,?_⟩
  filter_upwards [h.abs.eventually_lt_const (by linarith : |coef f d| < |coef f d|+1)]
    with k hk
  rw [exact_remainder,abs_mul,abs_of_pos (pow_pos (t_pos k) d)]
  exact mul_le_mul_of_nonneg_right hk.le (pow_pos (t_pos k) d).le

end Ngon.Series
namespace Ngon
open Series

theorem every_order :
    ∃ a : ℕ → ℝ, ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    |(1-p n)/(n/(2:ℝ)^(n-1)) - ∑ i ∈ Finset.range d, a i / ((n:ℝ)-1)^i| ≤
      c / ((n:ℝ)-1)^d := by
  let f : Germ := ⟨moment,moment_expands⟩
  refine ⟨coef f,fun d => ?_⟩
  obtain ⟨c,hc,h⟩ := common_series f d
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨c,hc, eventually_atTop.2 ⟨N+3,?_⟩⟩
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  rw [Nat.cast_add,Nat.cast_ofNat,show k+2-1 = k+1 by omega,ratio_eq k (by omega),
    show (k:ℝ)+2-1 = M k by unfold M; ring]
  simpa only [t,f,one_mul,inv_pow,div_eq_mul_inv] using hN k (by omega)
end Ngon
