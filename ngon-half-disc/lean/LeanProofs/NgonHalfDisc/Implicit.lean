import LeanProofs.NgonHalfDisc.Approx
noncomputable section
open MeasureTheory Set Real
namespace Ngon.Series
variable {d : ℕ} {u : ℝ → ℝ}
def total (j : ℕ) (u : ℝ → ℝ) : Fam := fun _ y =>
  ∑ i, X y i^(j+1)*u (R y*X y i)

lemma total_bound (hu : Entire u) (j : ℕ) : Bound j (total j u) := by
  obtain ⟨a,ha,h⟩ := hu.bdd
  refine ⟨a,ha,fun k y hy => ?_⟩
  have hr := zero_le_one.trans (R_ge y)
  have h₁ : S (j+1) y ≤ Z y^j := by
    calc
      _ ≤ ∑ i, Z y^j * X y i := Finset.sum_le_sum fun i _ => by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (X_nonneg hy i) (X_le y i) j)
          (X_nonneg hy i)
      _ = _ := by rw [← Finset.mul_sum,X_sum,mul_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ ha)
  unfold total S
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hx := X_unit hy i
  rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1 _),mul_comm a]
  exact mul_le_mul_of_nonneg_left (h _ ⟨mul_nonneg hr hx.1,(mul_le_of_le_one_right hr hx.2).trans
    (by linarith [radial_bound hy (R_ge _) le_rfl])⟩) (pow_nonneg hx.1 _)

lemma total_good (hs : Good d sh) (hu : Entire u) (j : ℕ) : Good (d+1) (total j u) := by
  suffices ∀ n j : ℕ, d+1 ≤ j+n → ∀ u, Entire u → Good (d+1) (total j u) from
    this (d+1) j (by omega) u hu
  intro n
  induction n with
  | zero =>
    intro j hj u h
    exact ((total_bound h j).weaken hj).good
  | succ n ih =>
    intro j hj u h
    have he : total j u = ps j * cn (u 0) + total (j+1) (dslope u 0)*rr := by
      ext k y
      simp only [total,Pi.add_apply,Pi.mul_apply,ps,S,cn,rr,Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [slope_id u (R y*X y i),pow_succ _ (j+1)]; ring
    rw [he]
    exact ((ps_good _ _).mul ((Poly.const _).good _)).add
      ((ih (j+1) (by omega) _ h.slope).gain
        ((total_bound h.slope _).weaken (by omega)) (rr_good hs))

def delta (t : ℝ) := (π*t-sin (π*t))/(2*π)
def first := dslope delta 0
def second := dslope first 0
lemma entire_delta : Entire delta := by
  intro x
  unfold delta
  have h : AnalyticAt ℝ (fun t : ℝ => π*t) x := by fun_prop
  exact (h.fun_sub (Real.analyticAt_sin.comp h)).fun_div analyticAt_const (by positivity)

lemma first_zero : first 0 = 0 := by
  rw [first,dslope_same]
  have h := (hasDerivAt_id' (0:ℝ)).const_mul π
  exact ((h.sub h.sin).div_const (2*π)).deriv.trans (by simp)

lemma delta_id (t : ℝ) : delta t = t * first t := by
  have h := slope_id delta t
  rw [show delta 0 = 0 by simp [delta],zero_add] at h
  exact h

lemma first_id (t : ℝ) : first t = t * second t := by
  simpa only [first_zero,zero_add,second] using slope_id first t

def rhs : Fam := sh*onShift first + total 1 second * rr^2

lemma rhs_good (hd : 1 ≤ d) (hs : Good d sh) : Good (d+1) rhs := by
  have h₁ : Entire first := entire_delta.slope
  have h₂ : Entire second := h₁.slope
  have hh : Bound 1 (onShift first) := by
    rw [show onShift first = sh*onShift second by ext k y; exact first_id _]
    exact sh_small.mul (compose_sh h₂ hs).bound
  exact (hs.gain_both hd sh_small (compose_sh h₁ hs) hh).add
    ((total_good hs h₂ 1).gain (total_bound h₂ 1) ((rr_good hs).pow 2))

lemma rhs_root {k : ℕ} {y : Vec k} (he : radial y (R y) = π) : sh k y = rhs k y := by
  have h (t : ℝ) : 2*π*delta t = π*t-sin (π*t) := mul_div_cancel₀ _ (by positivity)
  have he' : rhs k y = delta (R y-1) + ∑ i, delta (R y*X y i) := by
    simp only [rhs,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,sh,onShift,rr,total,
      Finset.sum_mul,delta_id]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [first_id]; ring
  rw [he',sh]
  apply mul_left_cancel₀ (show 2*π ≠ 0 by positivity)
  rw [mul_add,h,Finset.mul_sum]
  simp_rw [h,← mul_assoc π (R y)]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,X_sum,
    show π*(R y-1) = π*R y-π by ring,sin_sub_pi]
  unfold radial at he; linarith

theorem uniform_implicit (d : ℕ) : Good d sh := by
  suffices ∀ n : ℕ, Good (n+1) sh from (this d).weaken (Nat.le_succ _)
  intro n
  induction n with
  | zero => exact sh_small.good
  | succ n ih =>
    have hg := rhs_good (by omega) ih
    have hb := ih.bound.add hg.bound.neg
    obtain ⟨c,hc,h⟩ := hb
    have hr : Bound (n+1+1) (sh-rhs) := by
      refine ⟨c/(0.4^(n+1+1)),by positivity,fun k y hy => ?_⟩
      have hz := Z_range hy
      rcases (R_spec hy).2.2 with e|e
      · have ht := radial_bound hy (R_ge _) le_rfl
        rw [e,cap,div_lt_iff₀ (by linarith [hz.1] : 0 < 1+Z y)] at ht
        have hp : 0.4 ≤ Z y := by linarith
        have hl := h k y hy
        rw [pow_zero,mul_one,← sub_eq_add_neg] at hl
        apply hl.trans
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp _) hc
      · simp only [Pi.sub_apply,rhs_root e,sub_self,abs_zero]
        have := hz.1; positivity
    simpa using hr.good.add hg

theorem uniform_powers (d j : ℕ) : Good d (sh^j) := (uniform_implicit d).pow _
end Ngon.Series
