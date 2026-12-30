import LeanProofs.NgonHalfDisc.Tighter
import LeanProofs.NgonHalfDisc.Envelope
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {k : ℕ} {y : Vec k}

lemma root_max (hy : y ∈ simplex k) (he : radial y (R y) = π) : Z y ≤ 0.6 := by
  obtain ⟨i,hi⟩ := Z_attained y
  have hr := R_ge y
  have hp := pi_pos
  have hr' := zero_le_one.trans hr
  have h := (largest_iff hy hr').mpr (R_spec hy).1.2 i
  rw [hi] at h
  have ha := sin_le (show 0 ≤ π-π*R y*Z y by linarith [mul_le_mul_of_nonneg_left hr hp.le])
  rw [sin_pi_sub] at ha
  have hb := sin_le (show 0 ≤ π*R y-π by linarith [mul_le_mul_of_nonneg_left hr hp.le])
  rw [sin_sub_pi] at hb
  have hc := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ =>
    sin_le (mul_nonneg (mul_nonneg hp.le hr') (X_nonneg hy j))
  have hs := X_sum y
  unfold radial at he
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi] at hs he
  rw [← Finset.mul_sum,show ∑ j ∈ Finset.univ.erase i, X y j = 1-Z y by linarith] at hc
  have h₁ : 1 ≤ 2*R y*(1-Z y) := by
    apply le_of_mul_le_mul_left _ hp
    linarith
  obtain ⟨hz,hz'⟩ := Z_range hy
  have h₂ := mul_le_mul_of_nonneg_right (R_spec hy).1.2 (sub_nonneg.mpr hz')
  rw [cap,div_mul_eq_mul_div] at h₂
  have h₃ : 1 ≤ 2*(2*(1-Z y)/(1+Z y)) := by linarith
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h₃
  linarith

lemma tangent_one {x r : ℝ} (hx : 0 ≤ x) (hu : x ≤ 0.6) (hr : 1 ≤ r) (ht : r*x ≤ 1) :
    sin (π*r*x) ≤ π*r*x-2*π*((0.822+1.72*(r-1))*x^3-0.406*x^5) := by
  have hp := pi_pos
  have h₁ : 0.822 ≤ π^2/12 := by nlinarith [pi_gt_d6]
  have h₂ : π^4/240 ≤ 0.406 := by linarith [pow_le_pow_left₀ hp.le pi_lt_d6.le 4]
  have h₃ : cos (π*x) ≤ 1-3.44*x^2 := by
    linarith [trig4 (mul_nonneg hp.le hx),mul_le_mul_of_nonneg_right h₁ (sq_nonneg x),
      mul_le_mul_of_nonneg_right h₂ (pow_nonneg hx 4),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hu 2) (sq_nonneg x),sq_nonneg x]
  have h := Envelope.f_plane hx (mul_nonneg (zero_le_one.trans hr) hx)
  simp only [Envelope.f,Envelope.slopeAt,ite_eq_left ht,ite_eq_left (show x ≤ 1 by linarith),
    min_eq_left (show x ≤ 1 by linarith),← mul_assoc] at h
  have hd : 0 ≤ π*(r*x-x) := mul_nonneg hp.le (sub_nonneg.mpr (le_mul_of_one_le_left hx hr))
  linarith [mul_le_mul_of_nonneg_right h₃ hd,trig5 (mul_nonneg hp.le hx),
    mul_le_mul_of_nonneg_right h₁ (mul_nonneg hp.le (pow_nonneg hx 3)),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg hp.le (pow_nonneg hx 5))]

lemma tangent_root (hy : y ∈ simplex k) (he : radial y (R y) = π) :
    0.822*S 3 y - 0.406*S 5 y + 1.14*S 3 y^2 ≤ R y-1 := by
  have hr := R_ge y
  have hp := pi_pos
  have hx (i) := (X_le y i).trans (root_max hy he)
  have ht (i) : R y * X y i ≤ 1 := by
    have h := (largest_iff hy (zero_le_one.trans hr)).mpr (R_spec hy).1.2 i
    rw [mul_assoc] at h
    linarith [le_of_mul_le_mul_left h hp]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    tangent_one (X_nonneg hy i) (hx i) hr (ht i)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,X_sum,Finset.sum_sub_distrib,
    ← Finset.mul_sum,← Finset.mul_sum] at hs
  have hsin := sin_le (mul_nonneg hp.le (sub_nonneg.mpr hr))
  rw [show π*(R y-1) = π*R y-π by ring,sin_sub_pi] at hsin
  have ha : (0.822+1.72*(R y-1))*S 3 y-0.406*S 5 y ≤ R y-1 := by
    apply le_of_mul_le_mul_left _ hp
    unfold radial at he
    unfold S
    linarith
  have hb : S 5 y ≤ 0.36*S 3 y := by
    rw [S,S,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (X_nonneg hy i) (hx i) 2)
      (pow_nonneg (X_nonneg hy i) 3)]
  linarith [mul_le_mul_of_nonneg_right (shift_root hy he) (S_nonneg hy 3),
    mul_le_mul_of_nonneg_right hb (S_nonneg hy 3),sq_nonneg (S 3 y)]

def levy (z : ℝ) :=
  1.196*(z-0.57)+3.726*(z-0.57)^2+1.554*(z-0.57)^3+9.103*(z-0.57)^4

lemma cap_scalar {z x : ℝ} (hz : 0 ≤ z) (hx : 0 ≤ x) (h : x ≤ z^2)
    (ht : x ≤ z^3+(1-z)^3) :
    0.822*x-0.406*z^5+1.14*x^2 ≤ 2/(1+z)-1+above 0.57 levy z := by
  have ha : 0.822*x+1.14*x^2 ≤ 0.822*(z^3+(1-z)^3)+1.14*(z^3+(1-z)^3)^2 := by
    linarith [pow_le_pow_left₀ hx ht 2]
  have hb : 2/1.57-2/1.57^2*(z-0.57) ≤ 2/(1+z) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [sq_nonneg (z-0.57)]
  by_cases hu : 0.57 < z
  · rw [above,indicator_of_mem (show z ∈ Ioi 0.57 from hu),levy]
    have hp (n : ℕ) := pow_nonneg (sub_nonneg.mpr hu.le) n
    linarith [hp 1,hp 2,hp 3,hp 4,hp 5]
  rw [above,indicator_of_notMem (show z ∉ Ioi 0.57 from hu)]
  rcases le_total z 0.5 with h'|h'
  · have h₁ : x ≤ 0.25 := by linarith [pow_le_pow_left₀ hz h' 2]
    linarith [pow_le_pow_left₀ hx h₁ 2,pow_nonneg hz 5]
  have h₁ : x ≤ 0.2647 := by linarith [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr (le_of_not_gt hu))]
  have h₂ : 0.57^5-5*0.57^4*(0.57-z) ≤ z^5 := by
    have hp (n : ℕ) := mul_nonneg (sq_nonneg (0.57-z)) (pow_nonneg hz n)
    linarith [hp 0,hp 1,hp 2,hp 3]
  linarith [pow_le_pow_left₀ hx h₁ 2]

lemma shift_strong (hy : y ∈ simplex k) :
    0.822*S 3 y - 0.406*S 5 y + 1.14*S 3 y^2 ≤ R y-1 + pay 0.57 levy y := by
  rw [at_most_one hy (by norm_num)]
  rcases (R_spec hy).2.2 with h|h
  · obtain ⟨i,hi⟩ := Z_attained y
    have h₁ : Z y^5 ≤ S 5 y := by
      rw [← hi]
      exact Finset.single_le_sum (f := fun j => X y j^5)
        (fun j _ => pow_nonneg (X_nonneg hy j) _) (Finset.mem_univ _)
    have hs : ∑ j ∈ Finset.univ.erase i, X y j = 1-Z y := by
      have he := X_sum y
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi] at he
      linarith
    have h₂ : S 3 y ≤ Z y^3+(1-Z y)^3 := by
      rw [S,← Finset.add_sum_erase _ _ (Finset.mem_univ i),hi]
      apply add_le_add le_rfl
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase i, (1-Z y)^2*X y j := by
          apply Finset.sum_le_sum
          intro j hj
          have hu : X y j ≤ 1-Z y := hs ▸
            Finset.single_le_sum (f := X y) (fun a _ => X_nonneg hy a) hj
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (X_nonneg hy j) hu _) (X_nonneg hy j)
        _ = _ := by rw [← Finset.mul_sum,hs]; ring
    rw [h,cap]
    linarith [cap_scalar (Z_range hy).1.le (S_nonneg hy 3) (S3_le hy) h₂]
  have hp : 0 ≤ above 0.57 levy (Z y) := by
    apply indicator_nonneg
    intro x hx
    have := sub_nonneg.mpr (show 0.57 < x from hx).le
    unfold levy; positivity
  exact (tangent_root hy h).trans (le_add_of_nonneg_right hp)

lemma levy_cont : Continuous levy := by unfold levy; fun_prop

def charge (k : ℕ) := ((k:ℝ)+1)*0.43^k*
  (1.196*0.43*xp k 1+3.726*0.43^2*xp k 2+1.554*0.43^3*xp k 3+9.103*0.43^4*xp k 4)

lemma int_plus {f g : Vec k → ℝ} (hf : Integrable f (law k)) (hg : Integrable g (law k)) :
    Integrable (fun x => f x + g x) (law k) := hf.add hg

lemma mean_levy (k : ℕ) : (∫ y, pay 0.57 levy y ∂law k) = charge k := by
  rw [pay_mean levy_cont (by norm_num) (by norm_num)]
  have h (d : ℕ) (a : ℝ) : Integrable (fun y => a*0.43^d*X y 0^d) (law k) :=
    (int_X d 0).const_mul _
  have e (x : ℝ) : levy (0.57+(1-0.57)*x) =
      1.196*0.43^1*x^1+3.726*0.43^2*x^2+1.554*0.43^3*x^3+9.103*0.43^4*x^4 := by
    unfold levy; ring
  simp_rw [e]
  rw [integral_add (int_plus (int_plus (h 1 1.196) (h 2 3.726)) (h 3 1.554)) (h 4 _),
    integral_add (int_plus (h 1 1.196) (h 2 3.726)) (h 3 _),integral_add (h 1 _) (h 2 _)]
  simp only [integral_const_mul,mean_power,charge]
  rw [show (1:ℝ)-0.57 = 0.43 by norm_num]; ring

def minStrong (k : ℕ) :=
  let m := (k:ℝ)+1
  1+0.822*(6/den m 2)-0.406*(120/den m 4)+1.14*((720+36*k)/den m 5)-charge k

theorem strong_moment (k : ℕ) (h : 0 ≤ minStrong k) : minStrong k ^ (k+1) ≤ moment k := by
  have hi := int_pay levy_cont 0.57 k
  have hj := (int_S_pow (by norm_num : 1 ≤ 3) 2 k).const_mul (1.14:ℝ)
  have ht := ((int_S 3 k).const_mul (0.822:ℝ)).sub' ((int_S 5 k).const_mul (0.406:ℝ))
  have hm := integral_mono_ae (int_plus ht hj) (int_plus (int_shift k) hi)
    (ae_simplex.mono fun _ hy => shift_strong hy)
  have hr : Integrable R (law k) := by
    have h₁ : Integrable (fun y => R y-1+1) (law k) := (int_shift k).add (integrable_const _)
    simpa only [sub_add_cancel] using h₁
  rw [integral_add ht hj,integral_sub ((int_S 3 k).const_mul _) ((int_S 5 k).const_mul _),
    integral_add (int_shift k) hi,mean_levy,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub hr (integrable_const _),integral_const,probReal_univ,one_smul,
    moment_formula k 2,moment_formula k 4,moment_square] at hm
  have h₁ : minStrong k ≤ ∫ y, R y ∂law k := by
    norm_num [minStrong,Nat.factorial] at hm ⊢
    linarith
  exact (pow_le_pow_left₀ h h₁ _).trans ((convexOn_pow (𝕜 := ℝ) (k+1)).map_integral_le
    (by fun_prop) isClosed_Ici (Filter.Eventually.of_forall fun y => zero_le_one.trans (R_ge y))
    hr (integrable_R k))
theorem interval_rule (k : ℕ) (hk : 1 ≤ k) {z l u : ℝ} (hz : 1/2 ≤ z) (hz' : z < 1)
    (hp : 0 ≤ minStrong k)
    (hl : l < 1 - ((k:ℝ)+2)/2^(k+1)*tightMoment k z)
    (hu : 1 - ((k:ℝ)+2)/2^(k+1)*minStrong k^(k+1) < u) :
    l < p (k+2) ∧ p (k+2) < u := by
  have h : 1-p (k+2) = ((k:ℝ)+2)/2^(k+1)*moment k := largest_gap k hk
  have h₀ : 0 ≤ ((k:ℝ)+2)/2^(k+1) := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (tight_moment k hz hz') h₀]
  · linarith [mul_le_mul_of_nonneg_left (strong_moment k hp) h₀]
end Ngon
