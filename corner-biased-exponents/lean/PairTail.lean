import LateAxis
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {M k j h : ℕ} {d a : ℤ}
lemma axis_square (p q : Bias) (b : Bool) (a : ℤ) (hd : d=1 ∨ d= -1) (u : 0<h) :
    (law p q).real (excursionEvent b d h a) * (h:ℝ)^2 ≤ 16 := by
  by_cases y : h=1
  · subst h; simpa using (show (law p q).real (excursionEvent b d 1 a) ≤ 1 from measureReal_le_one).trans
      (by norm_num : (1:ℝ)≤16)
  rw [excursion_probability p q hd (by omega : (0:ℤ)<h)]
  let P := effective p q b d a
  have hp : 0<P ∧ P<1 := effective_ok ..
  have e : (2:ℝ) ≤ h := by exact_mod_cast (show 2≤h by omega)
  have r : (h:ℝ)/2 ≤ resistance P h := by
    unfold resistance; push_cast; split <;> linarith
  have x := resistance_pos hp (by omega : (0:ℤ)<h)
  have z := resistance_inc hp (by omega : (h:ℤ)<h+1)
  have t := x.trans z
  have f : flux P ≤ 2 := by unfold flux; nlinarith
  have g : resistance P (h+1)-resistance P h ≤ 2 := by
    rw [(resistance_diff P h).1]; unfold upProb; split <;> linarith
  have w := mul_le_mul f g (sub_nonneg.mpr z.le) (by norm_num)
  have l := mul_le_mul r (r.trans z.le) (by positivity) x.le
  change excursionMass P h * _ ≤ _
  unfold excursionMass
  field_simp
  linarith only [l,mul_le_mul_of_nonneg_right w (sq_nonneg (h:ℝ))]
def stripe (d : ℤ) (a : Bounds) (k h : ℕ) (b : Bool) :=
  late b d h (a b) k ∩ excursionEvent (!b) d h (a (!b))
lemma stripe_bound (v : WideEnough p q M) (b : Bool) (a : Bounds) (hd : d=1 ∨ d= -1)
    (u : 0<h) (r : M*h^2*j ≤ k) :
    (law p q).real (stripe d a k h b) * (h:ℝ)^4 ≤ 512*(1/2:ℝ)^j := by
  have dis : Disjoint (band b) (band (!b)) :=
    Set.disjoint_left.mpr fun i e f => (show b ≠ (!b) by cases b <;> decide) ((show i.1=b from e).symm.trans f)
  rw [stripe,disjoint_factor p q (late_meas ..) (excursion_meas ..)
    (late_dep (by omega : (0:ℤ)<h) b d _ _) (axis_dep (!b) d _ _) dis]
  have g := mul_le_mul_of_nonneg_right (late_bound v b (a b) hd u r) (sq_nonneg (h:ℝ))
  rw [mul_assoc (2*_)] at g
  have t := g.trans (mul_le_mul_of_nonneg_left (axis_square p q b (a b) hd u) (by positivity))
  have f := mul_le_mul t (axis_square p q (!b) (a (!b)) hd u)
    (mul_nonneg measureReal_nonneg (sq_nonneg _)) (by positivity)
  linarith only [f]
end Corner.Duration
