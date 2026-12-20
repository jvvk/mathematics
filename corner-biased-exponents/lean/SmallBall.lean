import WindowTransfer
open MeasureTheory Set
noncomputable section
namespace Corner.Bands
def kernel (D x : ℝ) := D/(D+x^2)
def avg (a : ℝ) (f : ℝ → ℝ) (x : ℝ) := f x + a*(f (x+2)+f (x-2)-2*f x)
lemma rational_step {D a : ℝ} (hd : 128 ≤ D) (ha : 0 < a) (hb : a ≤ 1) (x : ℝ) :
    (1+a/D)*avg a (kernel D) x ≤ kernel (D+128) x := by
  have h : 0 < D := by linarith
  have g : 0 < D+x^2 := by positivity
  let R := (D+(x+2)^2)*(D+(x-2)^2)
  have e : 0 < R := by unfold R; positivity
  have r : (D+x^2)^2/2 ≤ R := by
    unfold R
    nlinarith [sq_nonneg (D+x^2),mul_nonneg (show 0 ≤ D-16 by linarith) (sq_nonneg x)]
  have s : R ≤ 2*(D+x^2)^2 := by
    unfold R; nlinarith [sq_nonneg (D-8),sq_nonneg (x^2),mul_nonneg h.le (sq_nonneg x)]
  have eq : avg a (kernel D) x = D/(D+x^2) * (1 + 8*a*(3*x^2-D-4)/R) := by
    unfold avg kernel R
    field_simp; ring
  have k : (1+a/D)*(1 + 8*a*(3*x^2-D-4)/R) ≤ 1 + 64*x^2/(D*(D+x^2)) := by
    field_simp
    have u : a*R + (D+a)*8*a*(3*x^2-D-4) ≤ 32*x^2*(D+x^2) := by
      have l : a*a ≤ 1 := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left s ha.le,
        mul_le_mul_of_nonneg_right hb (show 0 ≤ D*x^2 by positivity),
        mul_le_mul_of_nonneg_right l (sq_nonneg x),
        mul_nonneg ha.le (sq_nonneg D),mul_nonneg ha.le h.le,sq_nonneg a,
        mul_nonneg (sq_nonneg a) h.le,sq_nonneg (x^2),
        mul_le_mul_of_nonneg_right hb (sq_nonneg (x^2)),
        mul_le_mul_of_nonneg_right hd (sq_nonneg x),mul_nonneg h.le (sq_nonneg x)]
    linear_combination (D+x^2)*u + (64*x^2)*r
  rw [eq,mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left k (by positivity))
  unfold kernel
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ D-128 by linarith) (sq_nonneg x),sq_nonneg (x^2)]
#print axioms rational_step
end Corner.Bands

