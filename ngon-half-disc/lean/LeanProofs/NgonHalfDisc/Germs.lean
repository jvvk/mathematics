import LeanProofs.NgonHalfDisc.Means
import LeanProofs.NgonHalfDisc.Implicit
import LeanProofs.NgonHalfDisc.Binomial
noncomputable section
open MeasureTheory Set Filter Topology
namespace Ngon.Series

def Fits (d : ℕ) (f : ℕ → ℝ) : Prop := ∃ (g : ℝ → ℝ) (c : ℝ), AnalyticAt ℝ g 0 ∧
  0 ≤ c ∧ ∀ᶠ k in atTop, |f k-g (t k)| ≤ c*t k^d
def Expands (f : ℕ → ℝ) := ∀ d, Fits d f
variable {d : ℕ} {f g : ℕ → ℝ}

lemma Fits.add (h : Fits d f) (l : Fits d g) : Fits d (fun k => f k + g k) := by
  obtain ⟨u,a,hu,ha,hh⟩ := h
  obtain ⟨v,b,hv,hb,hl⟩ := l
  refine ⟨_,a+b,hu.fun_add hv,by positivity,?_⟩
  filter_upwards [hh,hl] with k hk hl'
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add hk hl')

lemma Fits.congr (h : Fits d f) (he : f =ᶠ[atTop] g) : Fits d g := by
  obtain ⟨u,a,hu,ha,hh⟩ := h
  refine ⟨u,a,hu,ha,?_⟩
  filter_upwards [hh,he] with k hk hl
  rwa [← hl]

lemma Fits.zero (d : ℕ) : Fits d (fun _ => 0) :=
  ⟨fun _ => 0,0,analyticAt_const,le_rfl,by simp⟩

lemma Fits.sum (p : ℕ → ℕ → ℝ) (s : Finset ℕ) (h : ∀ i, Fits d (p i)) :
    Fits d (fun k => ∑ i ∈ s, p i k) := by
  induction s using Finset.induction_on with
  | empty => simpa using Fits.zero d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add ih

lemma Fits.times (h : Fits d f) {v : ℝ → ℝ} (hv : AnalyticAt ℝ v 0) :
    Fits d (fun k => v (t k)*f k) := by
  obtain ⟨u,a,hu,ha,hh⟩ := h
  refine ⟨_,(|v 0|+1)*a,hv.fun_mul hu,by positivity,?_⟩
  have ht := (hv.continuousAt.tendsto.comp t_zero).abs.eventually_lt_const
    (by linarith : |v 0| < |v 0|+1)
  filter_upwards [hh,ht] with k hk hl
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul hl.le hk (abs_nonneg _) (by positivity)

lemma Fits.limit (h : Fits (d+1) f) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) ∧ Fits d (fun k => M k*(f k-c)) := by
  obtain ⟨u,a,hu,ha,hh⟩ := h
  refine ⟨u 0,?_,dslope u 0,a,hu.dslope 0,ha,?_⟩
  · have he : Tendsto (fun k => a*t k^(d+1)) atTop (𝓝 0) := by
      simpa using (t_zero.pow (d+1)).const_mul a
    have ht := hu.continuousAt.tendsto.comp t_zero
    have hl := ht.sub he
    have hr := ht.add he
    rw [sub_zero] at hl
    rw [add_zero] at hr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr
    · filter_upwards [hh] with k hk
      simp only [Function.comp_apply]
      linarith [(abs_le.mp hk).1]
    · filter_upwards [hh] with k hk
      simp only [Function.comp_apply]
      linarith [(abs_le.mp hk).2]
  filter_upwards [hh] with k hk
  have hm := M_pos k
  have he : M k*t k = 1 := by unfold t; field_simp
  have hs : M k*(f k-u 0)-dslope u 0 (t k) = M k*(f k-u (t k)) := by
    linear_combination M k * (slope_id u (t k)) + dslope u 0 (t k) * he
  rw [hs,abs_mul,abs_of_pos hm]
  apply (mul_le_mul_of_nonneg_left hk hm.le).trans
  rw [pow_succ]
  exact le_of_eq (by linear_combination (a*t k^d) * he)

lemma Expands.next (h : Expands f) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) ∧ Expands (fun k => M k*(f k-c)) := by
  obtain ⟨c,hc,_⟩ := (h (0+1)).limit
  refine ⟨c,hc,fun d => ?_⟩
  obtain ⟨b,hb,hd⟩ := (h (d+1)).limit
  rwa [tendsto_nhds_unique hc hb]

lemma avg_shift (j : ℕ) : Expands (avg (sh^j)) := by
  intro d
  obtain ⟨p,hp,a,ha,h⟩ := uniform_powers (d+1) j
  obtain ⟨u,hu,he⟩ := poly_rep hp
  refine ⟨u,a*(d+1).factorial,hu,by positivity,?_⟩
  filter_upwards [he] with k hk
  rw [← hk,avg,avg,← integral_sub (show Integrable ((sh^j) k) (law k) from
    int_shift_pow j k) (hp.integrable k)]
  apply abs_integral_le_integral_abs.trans
  apply (integral_mono_ae ((show Integrable ((sh^j) k) (law k) from
    int_shift_pow j k).sub (hp.integrable k)).abs ((int_S (d+1) k).const_mul a) ?_).trans
  · rw [integral_const_mul,moment_formula,← mul_div_assoc,t,one_div,inv_pow,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (pow_pos (M_pos k) _)
      (den_ge (M_pos k) _)
  filter_upwards [ae_simplex] with y hy
  obtain ⟨i,hi⟩ := Z_attained y
  apply (h k y hy).trans
  rw [← hi]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun l => X y l^(d+1))
    (fun l _ => pow_nonneg (X_nonneg hy l) _) (Finset.mem_univ i)) ha

lemma scaled_shift (j i : ℕ) (hi : i ≤ j) :
    Expands (fun k => M k^i * avg (sh^j) k) := by
  induction i with
  | zero => simpa using avg_shift j
  | succ i ih =>
    obtain ⟨c,hc,h⟩ := (ih (by omega)).next
    have h₀ : Tendsto (fun k => M k^i * avg (sh^j) k) atTop (𝓝 0) := by
      have ht := t_zero.const_mul ((3:ℝ)^j*(2*j+1).factorial)
      rw [mul_zero] at ht
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      · intro k
        exact mul_nonneg (pow_nonneg (M_pos _).le _)
          (integral_nonneg fun y => pow_nonneg (sub_nonneg.mpr (R_ge y)) _)
      intro k
      have hm := M_pos k
      apply (mul_le_mul_of_nonneg_left (shift_moment_le j k) (pow_nonneg hm.le i)).trans
      change M k^i * (_ / M k^(2*j)) ≤ _ * (1/M k)
      rw [show M k^(2*j) = M k^i*M k^(2*j-i) by rw [← pow_add,Nat.add_sub_of_le (by omega)]]
      field_simp
      simpa using pow_le_pow_right₀ (M_one k) (by omega : 1 ≤ 2*j-i)
    rw [tendsto_nhds_unique hc h₀] at h
    simpa only [sub_zero,pow_succ',mul_assoc] using h
end Ngon.Series
