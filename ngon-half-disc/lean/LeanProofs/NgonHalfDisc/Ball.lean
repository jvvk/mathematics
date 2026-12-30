import LeanProofs.NgonHalfDisc.Numeric
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Quad

lemma integrable_ball {f : Vec 3 → ℝ} (h : Continuous f) : IntegrableOn f ball := by
  apply (h.continuousOn.integrableOn_compact
    (isCompact_Icc (a := fun _ : Fin 3 => -rad) (b := fun _ => rad))).mono_set
  intro y hy
  have h' (i : Fin 3) : |y i| ≤ rad := by
    apply le_of_sq_le_sq _ rad_pos.le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_of_lt hy)
  exact ⟨fun i => (abs_le.mp (h' i)).1,fun i => (abs_le.mp (h' i)).2⟩

def mon (a b c : ℕ) (x : Vec 3) := (x 0 ^ 2)^a * (x 1 ^ 2)^b * (x 2 ^ 2)^c
def bm (a b c : ℕ) := ∫ x in ball, mon a b c x

lemma cyclic (a b c : ℕ) : bm a b c = bm b c a := by
  let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 2)
  have hs (x : Vec 3) : size (permute σ x) = size x := by
    unfold size; exact Equiv.sum_comp σ (fun i => x i ^ 2)
  have e (x : Vec 3) : mon a b c (permute σ x) = mon b c a x := by
    change (x (σ 0)^2)^a * (x (σ 1)^2)^b * (x (σ 2)^2)^c = _
    rw [show σ 0 = 2 by rfl,show σ 1 = 0 by rfl,show σ 2 = 1 by rfl]
    unfold mon; ring
  have h := integral_map (μ := volume) (perm_law σ).measurable.aemeasurable
    (f := ball.indicator (mon a b c)) ((by unfold mon; fun_prop :
      Measurable (mon a b c)).indicator measurable_ball).aestronglyMeasurable
  rw [(perm_law σ).map_eq,integral_indicator measurable_ball] at h
  rw [bm,h,bm,← integral_indicator measurable_ball]
  apply integral_congr_ae
  filter_upwards with x
  have hmem : permute σ x ∈ ball ↔ x ∈ ball := by unfold ball; simp [hs]
  by_cases hx : x ∈ ball
  · rw [indicator_of_mem (hmem.mpr hx),indicator_of_mem hx,e]
  · rw [indicator_of_notMem (mt hmem.mp hx),indicator_of_notMem hx]

lemma chord_int (a : ℕ) (u : ℝ) :
    (∫ t in {t : ℝ | t^2 < u},
      ((2*(a:ℝ)+1)*(t^2)^a*(u-t^2) - 2*(t^2)^(a+1))) = 0 := by
  by_cases hu : 0 < u
  · have he : {t : ℝ | t^2 < u} = Ioo (-√u) (√u) := by
      ext t; simp only [mem_ofPred_eq,mem_Ioo,← abs_lt,Real.lt_sqrt (abs_nonneg _),sq_abs]
    rw [he,Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le
      (by linarith [Real.sqrt_nonneg u])]
    let f := fun t : ℝ => t^(2*a+1)*(u-t^2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) _ (by
      exact Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp [f,Real.sq_sqrt hu.le]
    intro t _
    unfold f
    convert (hasDerivAt_pow (2*a+1) t).mul ((hasDerivAt_pow 2 t).const_sub u) using 1
    norm_num; ring
  · rw [show {t : ℝ | t^2 < u} = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun t => (le_trans (le_of_not_gt hu) (sq_nonneg t)).not_gt),setIntegral_empty]

lemma ball_step (a b c : ℕ) :
    2*bm (a+1) b c = (2*(a:ℝ)+1)*
      (rad^2 * bm a b c - bm (a+1) b c - bm a (b+1) c - bm a b (c+1)) := by
  let f := fun x => (2*(a:ℝ)+1)*(rad^2 * mon a b c x - mon (a+1) b c x -
    mon a (b+1) c x - mon a b (c+1) x) - 2*mon (a+1) b c x
  have hf : Continuous f := by unfold f mon; fun_prop
  have h : (∫ x in ball, f x) = 0 := by
    have hp := join_law (m := 2)
    have hi := (integrable_ball hf).integrable_indicator measurable_ball
    have hh := integral_map hp.measurable.aemeasurable
      (f := ball.indicator f) (by rw [hp.map_eq]; exact hi.aestronglyMeasurable)
    rw [hp.map_eq,integral_indicator measurable_ball] at hh
    rw [hh,integral_prod_symm (fun x => ball.indicator f (join x.1 x.2)) (hp.integrable_comp_of_integrable hi)]
    suffices ∀ y : Vec 2, (∫ t : ℝ, ball.indicator f (join t y)) = 0 by
      simp_rw [this]; simp
    intro y
    let u := rad^2 - y 0^2 - y 1^2
    have he : (fun t => ball.indicator f (join t y)) =
        {t : ℝ | t^2 < u}.indicator (fun t =>
          ((2*(a:ℝ)+1)*(t^2)^a*(u-t^2)-2*(t^2)^(a+1)) * ((y 0^2)^b*(y 1^2)^c)) := by
      ext t
      have hj : join t y = ![t,y 0,y 1] := by ext i; fin_cases i <;> rfl
      have hm : join t y ∈ ball ↔ t^2 < u := by
        simp [hj,ball,size,Fin.sum_univ_three,u]; constructor <;> intro <;> linarith
      simp only [indicator,hm,mem_ofPred_eq]
      split
      · simp [f,hj,mon,u,pow_succ]; ring
      · rfl
    rw [he,integral_indicator (measurableSet_lt (by fun_prop) measurable_const),
      integral_mul_const,chord_int,zero_mul]
  have hi (a b c : ℕ) : Integrable (mon a b c) (volume.restrict ball) :=
    integrable_ball (by unfold mon; fun_prop)
  have hs {f g : Vec 3 → ℝ} (hf : Integrable f (volume.restrict ball))
      (hg : Integrable g (volume.restrict ball)) :
      Integrable (fun x => f x-g x) (volume.restrict ball) := hf.sub hg
  have h₁ := hs ((hi a b c).const_mul (rad^2)) (hi (a+1) b c)
  have h₂ := hs h₁ (hi a (b+1) c)
  have h₃ := hs h₂ (hi a b (c+1))
  unfold f at h
  rw [integral_sub (h₃.const_mul _) ((hi _ _ _).const_mul _),integral_const_mul,
    integral_const_mul,integral_sub h₂ (hi _ _ _),integral_sub h₁ (hi _ _ _),
    integral_sub ((hi _ _ _).const_mul _) (hi _ _ _),integral_const_mul] at h
  exact (sub_eq_zero.mp h).symm

lemma ball_raise (a b c : ℕ) :
    bm (a+1) b c = (2*(a:ℝ)+1)*rad^2*bm a b c/(2*(a+b+c:ℝ)+5) := by
  have h₁ := ball_step a b c
  have h₂ := ball_step b c a
  have h₃ := ball_step c a b
  rw [← cyclic a (b+1) c,← cyclic a b c,← cyclic a b (c+1),← cyclic (a+1) b c] at h₂
  rw [cyclic (c+1) a b,cyclic c a b,cyclic c (a+1) b,cyclic c a (b+1)] at h₃
  rw [eq_div_iff (by positivity)]
  linear_combination (b+c+2 : ℝ)*h₁ - ((a:ℝ)+1/2)*h₂ - ((a:ℝ)+1/2)*h₃

def oddProd : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+1)*oddProd n

lemma odd_pos (n : ℕ) : 0 < oddProd n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [oddProd]; positivity

def basis (d : ℕ) := 4*π*rad^3*(rad^2)^d/oddProd (d+2)

theorem ball_monomial (a b c : ℕ) :
    bm a b c = oddProd a*oddProd b*oddProd c*basis (a+b+c) := by
  have h (a b c : ℕ) (h : bm 0 b c = oddProd b*oddProd c*basis (b+c)) :
      bm a b c = oddProd a*oddProd b*oddProd c*basis (a+b+c) := by
    induction a with
    | zero => simp [h,oddProd]
    | succ a ih =>
      rw [ball_raise,ih,oddProd,show a.succ+b+c = a+b+c+1 by omega,basis,basis,
        show a+b+c+1+2 = a+b+c+2+1 by omega,oddProd.eq_2 (a+b+c+2),pow_succ (rad^2)]
      push_cast
      rw [div_mul_eq_div_div]; ring
  apply h
  rw [cyclic]
  have e : bm 0 0 0 = basis 0 := by
    have h₀ := polar (fun _ => 1)
    simp only [mul_one, integral_pow] at h₀
    simp [bm,mon,h₀,basis,oddProd]; ring
  rw [h b c 0 (by rw [cyclic,h c 0 0 (by simp [e,oddProd])]; simp [oddProd])]
  simp [oddProd]
end Ngon.Quad
