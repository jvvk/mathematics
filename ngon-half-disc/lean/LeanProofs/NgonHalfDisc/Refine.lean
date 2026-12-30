import LeanProofs.NgonHalfDisc.Weighted

/-! Uniform weight-two approximation to the endpoint. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma S_mul_le (hy : y ∈ simplex k) (a b : ℕ) :
    S (a+1) y * S (b+1) y ≤ S (a+b+1) y := by
  have h (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      u^(a+1)*v^(b+1) + u^(b+1)*v^(a+1) ≤ u^(a+b+1)*v + u*v^(a+b+1) := by
    have he : 0 ≤ (u^a-v^a)*(u^b-v^b) := by
      rcases le_total v u with h|h
      · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hv h _))
          (sub_nonneg.mpr (pow_le_pow_left₀ hv h _))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hu h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ hu h _))
    simp only [pow_add,pow_one]
    linarith [mul_nonneg (mul_nonneg hu hv) he]
  have H := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      h _ _ (X_nonneg hy i) (X_nonneg hy j)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,X_sum] at H
  unfold S; linarith

lemma S_anti (hy : y ∈ simplex k) {a b : ℕ} (h : a ≤ b) : S b y ≤ S a y :=
  Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one (X_unit hy i).1 (X_unit hy i).2 h

lemma S_power (hy : y ∈ simplex k) (a d : ℕ) :
    S (a+1) y ^ d ≤ S (a*d+1) y := by
  induction d with
  | zero => simp [S,X_sum]
  | succ d ih =>
    rw [pow_succ,Nat.mul_succ]
    exact (mul_le_mul_of_nonneg_right ih (S_nonneg hy _)).trans (S_mul_le hy _ _)

lemma grow {f g : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → 0 ≤ g t) (h : f 0 = 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have H : MonotoneOn f (Icc 0 x) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) (fun t ht => hg t (interior_subset ht).1)
  exact h ▸ H (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx

lemma trig4 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - x^2/2 + x^4/24 - cos x := by
  apply grow (f := fun t => 1 - t^2/2 + t^4/24 - cos t) (g := fun t => sin t - (t - t^3/6)) _ _ _ hx
  · intro t
    convert (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t) using 1
    norm_num; ring
  · intro t ht
    linarith [sin_ge_sub_cube ht]
  · norm_num

lemma trig5 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - x^3/6 + x^5/120 - sin x := by
  apply grow (f := fun t => t - t^3/6 + t^5/120 - sin t) (g := fun t => 1 - t^2/2 + t^4/24 - cos t) _ _ _ hx
  · intro t
    convert (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t) using 1
    norm_num; ring
  · intro t ht
    linarith [trig4 ht]
  · norm_num

lemma trig6 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cos x - (1 - x^2/2 + x^4/24 - x^6/720) := by
  apply grow (f := fun t => cos t - (1 - t^2/2 + t^4/24 - t^6/720)) (g := fun t => t - t^3/6 + t^5/120 - sin t) _ _ _ hx
  · intro t
    convert (Real.hasDerivAt_cos t).sub ((((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)) using 1
    norm_num; ring
  · intro t ht
    linarith [trig5 ht]
  · norm_num

lemma trig7 {x : ℝ} (hx : 0 ≤ x) : 0 ≤ sin x - (x - x^3/6 + x^5/120 - x^7/5040) := by
  apply grow (f := fun t => sin t - (t - t^3/6 + t^5/120 - t^7/5040)) (g := fun t => cos t - (1 - t^2/2 + t^4/24 - t^6/720)) _ _ _ hx
  · intro t
    convert (Real.hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)) using 1
    norm_num; ring
  · intro t ht
    linarith [trig6 ht]
  · norm_num

def A : ℝ := π^2/12
def B : ℝ := π^4/240
lemma A_mem : A ∈ Icc (0:ℝ) 1 := by unfold A; constructor <;> nlinarith [pi_pos,pi_lt_d4]
lemma B_mem : B ∈ Icc (0:ℝ) 1 := by
  unfold B; constructor
  · positivity
  · linarith [pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 4]

lemma shift_le (hy : y ∈ simplex k) : R y - 1 ≤ 3 * S 3 y := by
  have hr := R_ge y
  have hu := radial_bound hy hr le_rfl
  have hs := sub_nonneg.mpr hr
  have h := cubic_ineq hy
  have h₁ := mul_le_mul_of_nonneg_right (show π^2 ≤ 10 by nlinarith [pi_lt_d4,pi_pos])
    (show 0 ≤ (R y-1)^3+R y^3*S 3 y by have := S_nonneg hy 3; have hh : 0 ≤ R y := zero_le_one.trans hr; positivity)
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith : 0 ≤ R y) hu.le 3)
    (S_nonneg hy 3)
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs
    (by linarith : R y-1 ≤ 2/5) 2) hs,S_nonneg hy 3]

lemma shift_power (hy : y ∈ simplex k) (d : ℕ) :
    (R y-1)^d ≤ 3^d*S (2*d+1) y := by
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (R_ge _)) (shift_le hy) d).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (S_power hy 2 d) (by positivity)

lemma endpoint_residual (hy : y ∈ simplex k) :
    |R y-1 - A*R y^3*S 3 y + B*R y^5*S 5 y| ≤ 2000*S 7 y := by
  have hr := R_ge y
  have hr0 := zero_le_one.trans hr
  have hu := radial_bound hy hr le_rfl
  have hp := pi_pos
  have ha := A_mem
  have hb := B_mem
  have h₃ := S_nonneg hy 3
  have h₅ := S_nonneg hy 5
  have h₇ := S_nonneg hy 7
  apply abs_le.mpr
  constructor
  · rcases (R_spec hy).2.2 with hc|he
    · have hz := Z_range hy
      rw [hc,cap,div_lt_iff₀ (by linarith [hz.1] : 0 < 1+Z y)] at hu
      obtain ⟨i,hi⟩ := Z_attained y
      have h : (3/7:ℝ)^7 ≤ S 7 y := by
        apply le_trans (pow_le_pow_left₀ (by norm_num) (by linarith : 3/7 ≤ X y i) 7)
        exact Finset.single_le_sum (f := fun j => X y j ^ 7)
          (fun j _ => pow_nonneg (X_nonneg hy j) _) (Finset.mem_univ _)
      have h' : A*R y^3*S 3 y ≤ 1*(7/5)^3*1 :=
        mul_le_mul (mul_le_mul ha.2 (pow_le_pow_left₀ hr0
          (radial_bound hy hr le_rfl).le _) (by positivity) zero_le_one)
          (S_unit hy (by norm_num)) h₃ (by norm_num)
      linarith [mul_nonneg (mul_nonneg hb.1 (pow_nonneg hr0 5)) h₅]
    · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        sub_nonneg.mp (trig5 (mul_nonneg (mul_nonneg hp.le hr0) (X_nonneg hy i)))
      simp_rw [mul_pow (π*R y)] at h
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div,
        ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,X_sum,mul_one] at h
      have hs := sin_le (mul_nonneg hp.le (sub_nonneg.mpr hr))
      rw [show π*(R y-1) = π*R y-π by ring,sin_sub_pi] at hs
      apply le_of_mul_le_mul_left _ hp
      unfold radial at he
      unfold A B S at *
      linarith [mul_nonneg hp.le h₇]
  · have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      sub_nonneg.mp (trig7 (mul_nonneg (mul_nonneg hp.le hr0) (X_nonneg hy i)))
    simp_rw [mul_pow (π*R y)] at h
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.sum_div,← Finset.sum_div,← Finset.sum_div,
      ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,X_sum,mul_one] at h
    have hs := sin_ge_sub_cube (mul_nonneg hp.le (sub_nonneg.mpr hr))
    rw [show π*(R y-1) = π*R y-π by ring,sin_sub_pi] at hs
    have hf := (R_spec hy).2.1
    unfold radial at hf
    have h' : R y-1 - A*R y^3*S 3 y + B*R y^5*S 5 y ≤
        A*(R y-1)^3 + π^6/10080*R y^7*S 7 y := by
      apply le_of_mul_le_mul_left _ hp
      unfold A B S
      linarith
    apply h'.trans
    have ht : π^6/10080*R y^7 ≤ 10 := by
      apply (mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ hp.le pi_lt_d4.le 6)
        (by norm_num : (0:ℝ) ≤ 10080)) (pow_le_pow_left₀ hr0 hu.le 7) (by positivity)
        (by norm_num)).trans
      norm_num
    linarith [mul_le_mul_of_nonneg_right ht h₇,
      mul_le_of_le_one_left (pow_nonneg (sub_nonneg.mpr hr) 3) ha.2,shift_power hy 3]

lemma approx_one (hy : y ∈ simplex k) :
    |R y-1 - A*S 3 y| ≤ 2100*S 5 y := by
  have hr := R_ge y
  have hr0 := zero_le_one.trans hr
  have hu := radial_bound hy hr le_rfl
  have hs := sub_nonneg.mpr hr
  have ha := A_mem
  have hb := B_mem
  have h₃ := S_nonneg hy 3
  have h₅ := S_nonneg hy 5
  have h : R y^3 - 1 ≤ 6*(R y-1) := by
    linarith [mul_le_mul_of_nonneg_right (show R y^2+R y+1 ≤ 6 by nlinarith) hs]
  have h₁ := mul_le_mul_of_nonneg_right h h₃
  have h₂ := mul_le_mul_of_nonneg_right (shift_le hy) h₃
  have h₄ := S_mul_le hy 2 2
  have h₆ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 3) hr) (mul_nonneg ha.1 h₃)
  have h₇ := mul_le_mul_of_nonneg_right
    (mul_le_mul hb.2 (pow_le_pow_left₀ hr0 hu.le 5) (by positivity) zero_le_one) h₅
  obtain ⟨hl,hg⟩ := abs_le.mp (endpoint_residual hy)
  have h₈ := S_anti hy (by norm_num : 5 ≤ 7)
  have h₉ := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (n := 3) hr)) h₃) ha.2
  exact abs_le.mpr ⟨by linarith,by linarith [mul_nonneg (mul_nonneg hb.1 (pow_nonneg hr0 5)) h₅]⟩

lemma approx_two (hy : y ∈ simplex k) :
    |R y-1 - (A*S 3 y + 3*A^2*S 3 y^2 - B*S 5 y)| ≤ 10000*S 7 y := by
  have hr := R_ge y
  have hr0 := zero_le_one.trans hr
  have hu := radial_bound hy hr le_rfl
  have hs := sub_nonneg.mpr hr
  have ha := A_mem
  have hb := B_mem
  have h₃ := S_nonneg hy 3
  have h₅ := S_nonneg hy 5
  have h₇ := S_nonneg hy 7
  have h₁ : A*(R y^3-1-3*(R y-1))*S 3 y ∈ Icc (0:ℝ) (40*S 7 y) := by
    have e : R y^3-1-3*(R y-1) = (R y+2)*(R y-1)^2 := by ring
    rw [e]
    constructor
    · exact mul_nonneg (mul_nonneg ha.1 (by positivity)) h₃
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) ha.2) h₃).trans
    have h := mul_le_mul (by linarith : R y+2 ≤ 4) (shift_power hy 2)
      (sq_nonneg _) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right h h₃,S_mul_le hy 4 2]
  have h₂ : B*(R y^5-1)*S 5 y ∈ Icc (0:ℝ) (80*S 7 y) := by
    have h := sub_nonneg.mpr (one_le_pow₀ (n := 5) hr)
    constructor
    · exact mul_nonneg (mul_nonneg hb.1 h) h₅
    apply (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left h hb.2) h₅).trans
    have h' : R y^5-1 ≤ 20*(R y-1) := by
      have h'' : R y^4+R y^3+R y^2+R y+1 ≤ 20 := by
        linarith [pow_le_pow_left₀ hr0 hu.le 4,pow_le_pow_left₀ hr0 hu.le 3,
          pow_le_pow_left₀ hr0 hu.le 2]
      linarith [mul_le_mul_of_nonneg_right h'' hs]
    linarith [mul_le_mul_of_nonneg_right h' h₅,mul_le_mul_of_nonneg_right (shift_le hy) h₅,
      S_mul_le hy 2 4]
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg (R y-1-A*S 3 y)) ha.2) h₃
  have h₆ := mul_le_mul_of_nonneg_right (approx_one hy) h₃
  have h₈ : |A*(R y-1-A*S 3 y)*S 3 y| ≤ 2100*S 7 y := by
    rw [abs_mul,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg h₃]
    linarith [S_mul_le hy 4 2]
  obtain ⟨hl,hg⟩ := abs_le.mp (endpoint_residual hy)
  obtain ⟨hl',hg'⟩ := abs_le.mp h₈
  apply abs_le.mpr
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

lemma approx_pow (hy : y ∈ simplex k) (d : ℕ) :
    |(R y-1)^(d+1) - (A*S 3 y)^(d+1)| ≤
      2100*((d:ℝ)+1)*3^d*S (2*d+5) y := by
  have hs := sub_nonneg.mpr (R_ge y)
  have h₃ := S_nonneg hy 3
  have ha := A_mem
  have h₀ := mul_nonneg ha.1 h₃
  induction d with
  | zero => simpa using approx_one hy
  | succ d ih =>
    have he : (R y-1)^(d+1+1) - (A*S 3 y)^(d+1+1) =
        ((R y-1)^(d+1)-(A*S 3 y)^(d+1))*(A*S 3 y) +
        (R y-1)^(d+1)*(R y-1-A*S 3 y) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg h₀,abs_mul,abs_of_nonneg (pow_nonneg hs _)]
    have h₁ := mul_le_mul ih (mul_le_of_le_one_left h₃ ha.2) h₀ (by
      have := S_nonneg hy (2*d+5); positivity)
    have h₂ := mul_le_mul (shift_power hy (d+1)) (approx_one hy) (abs_nonneg _) (by
      have := S_nonneg hy (2*(d+1)+1); positivity)
    have h₄ := S_mul_le hy (2*d+4) 2
    have h₅ := S_mul_le hy (2*(d+1)) 4
    rw [show 2*d+4+2+1 = 2*(d+1)+5 by omega] at h₄
    have h₆ : S (2*d+5) y * S 3 y ≤ S (2*(d+1)+5) y := h₄
    have h₇ : S (2*(d+1)+1) y * S 5 y ≤ S (2*(d+1)+5) y := h₅
    apply (add_le_add h₁ h₂).trans
    calc
      _ = 2100*((d:ℝ)+1)*3^d * (S (2*d+5) y * S 3 y) +
          2100*3^(d+1) * (S (2*(d+1)+1) y * S 5 y) := by ring
      _ ≤ _ := by
        apply (add_le_add (mul_le_mul_of_nonneg_left h₆ (by positivity :
          0 ≤ 2100*((d:ℝ)+1)*3^d)) (mul_le_mul_of_nonneg_left h₇
          (by positivity : (0:ℝ) ≤ 2100*3^(d+1)))).trans
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (S_nonneg hy _)
        push_cast
        rw [pow_succ]
        linarith [show (0:ℝ) ≤ ((d:ℝ)+1)*3^d by positivity]
end Ngon
