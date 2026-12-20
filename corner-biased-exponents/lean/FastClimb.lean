import VertexLaw
noncomputable section
namespace Corner
namespace Duration
lemma cube_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (l : -2 ≤ y-x) (u : y-x ≤ 2) :
    y^3 ≤ x^3 + 3*x^2*(y-x) + 4*(y+2*x) := by
  have b : (y-x)^2 ≤ 4 := by nlinarith
  linear_combination (y+2*x)*b
lemma cube_avg {p x y z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ 1-p)
    (e : p*y+(1-p)*z=x)
    (u : y^3 ≤ x^3 + 3*x^2*(y-x) + 4*(y+2*x))
    (v : z^3 ≤ x^3 + 3*x^2*(z-x) + 4*(z+2*x)) :
    p*y^3 + (1-p)*z^3 ≤ x^3 + 12*x := by
  linear_combination p*u + (1-p)*v + (3*x^2+4)*e
variable {p : ℝ} {H i : ℤ}
lemma cubic (hp : 0 < p ∧ p < 1) (hi : 0 < i) :
    upProb p i * resistance p (i+1)^3 + (1-upProb p i)*resistance p (i-1)^3 ≤
      resistance p i ^ 3 + 12 * resistance p i := by
  obtain ⟨a,b⟩ := resistance_diff p i
  have h : 0 < upProb p i ∧ upProb p i < 1 := by unfold upProb; split <;> constructor <;> linarith
  have u : 0 ≤ resistance p (i-1) := by simpa using (resistance_inc hp).monotone (by omega : 0 ≤ i-1)
  have v := (resistance_pos hp hi).le
  exact cube_avg h.1.le (by linarith) (harmonic p i)
    (cube_step v (resistance_pos hp (by omega)).le (by linarith) (by linarith))
    (cube_step v u (by linarith) (by linarith))
theorem fast (hp : 0 < p ∧ p < 1) (hh : 0 < H) (t : ℕ) (hi : 0 ≤ i) (hu : i ≤ H) :
    (resistance p H)^3 * success p H t i ≤
      (resistance p i)^3 + 12*t*resistance p i := by
  induction t generalizing i with
  | zero =>
    rw [success]
    split
    · simp [show i=H by omega]
    · have : 0 ≤ resistance p i := by simpa using (resistance_inc hp).monotone hi
      simp only [mul_zero,Nat.cast_zero,zero_mul,add_zero]
      positivity
  | succ t ih =>
    rw [success]
    split
    · rw [show i=H by omega,mul_one]
      exact le_add_of_nonneg_right (by have := resistance_pos hp hh; positivity)
    split
    · simp [show i=0 by omega]
    have h : 0 < upProb p i ∧ upProb p i < 1 := by unfold upProb; split <;> constructor <;> linarith
    have u : 0 < upProb p i := h.1
    have v : 0 < 1-upProb p i := by linarith
    have a := ih (i:=i+1) (by omega) (by omega)
    have b := ih (i:=i-1) (by omega) (by omega)
    rw [Nat.cast_succ]
    linear_combination (upProb p i)*a + (1-upProb p i)*b + cubic hp (by omega : 0 < i)
      + (12*t : ℝ)*harmonic p i
#print axioms fast
end Duration
end Corner

