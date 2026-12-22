/-
The recurrence of the paper's Section 4 and its two closing rules.

Fix `t` with `t ^ 2 * Q = P` (in the paper `t = p / q`, `P = p ^ 2`, `Q = q ^ 2`) and `H = A ^ h D` with
`D = diag (-1, 1)`. After `i` pairs `B ^ x A ^ z` the scaled matrix `Q ^ i • (H * X)` has the shape
`state r s u v = !![-r, t s; t u, v]`; one more pair with targets `a, b` gives the state of `step_state`.
-/
import LeanProofs.Guyot.Basic

namespace Guyot

open Matrix

/-- The scaled state matrix. -/
def state (t r s u v : ℚ) : M2 := !![-r, t * s; t * u, v]

/-- `H = A ^ h D` as a matrix with shear parameter `a = t h`. -/
def Hm (a : ℚ) : M2 := !![-1, a; 0, 1]

lemma Hm_eq (t : ℚ) (h : ℕ) : Hm (t * h) = eval t (List.replicate h true) * !![-1, 0; 0, 1] := by
  rw [eval_replicate_true]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Hm, shA, Matrix.mul_apply, Fin.sum_univ_two]

/-- One pair `B ^ x A ^ z` of the recurrence (paper, Section 4). -/
lemma step_state {t P Q r s u v a b x z : ℚ} (ht : t ^ 2 * Q = P)
    (hx : P * s * x = Q * r - a) (hz : a * z = Q * s - b) :
    Q • (state t r s u v * shB (t * x) * shA (t * z)) =
      state t a b (Q * (u + x * v)) (Q * v + P * z * (u + x * v)) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [state, shA, shB, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hx + s * x * ht
  · linear_combination t * z * hx + t * z * s * x * ht - t * hz
  · ring
  · linear_combination z * (u + x * v) * ht

/-- Closing with target `1` (paper, Section 4): after `B ^ x` with `P s x = Q r - 1` and
`z = Q (s + u + x v)`, the off-diagonal entries of the new state cancel. -/
lemma close_one {t P Q r s u v x z : ℚ} (ht : t ^ 2 * Q = P)
    (hx : P * s * x = Q * r - 1) (hz : z = Q * (s + u + x * v)) :
    let N := Q • (state t r s u v * shB (t * x) * shA (t * z))
    N 0 1 + N 1 0 = 0 := by
  simp only [state, shA, shB, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  simp
  linear_combination t * z * hx + t * z * s * x * ht - t * hz

/-- Closing with a negative target (paper, Section 4): from state `(a, -k, u, v)`, appending `B ^ n`
with `P k n = Q (v - a)` makes the trace zero. -/
lemma close_neg {t P Q a k u v n : ℚ} (ht : t ^ 2 * Q = P) (hQ : Q ≠ 0)
    (hn : P * k * n = Q * (v - a)) :
    let N := state t a (-k) u v * shB (t * n)
    N 0 0 + N 1 1 = 0 := by
  simp only [state, shB, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  have : t ^ 2 * k * n = v - a := by
    apply mul_left_cancel₀ hQ
    linear_combination k * n * ht + hn
  linear_combination -this

/-- Rule (i): if `H X` has trace zero then `X A ^ h` has equal diagonal entries. -/
lemma diag_of_trace (c : ℚ) (E : M2) (h : (Hm c * E) 0 0 + (Hm c * E) 1 1 = 0) :
    (E * shA c) 0 0 = (E * shA c) 1 1 := by
  simp [Hm, shA, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  linear_combination -h

/-- Rule (ii): if `H X J` has trace zero then `X B ^ h` has equal off-diagonal entries. -/
lemma offdiag_of_trace (c : ℚ) (E : M2) (h : (Hm c * E) 0 1 + (Hm c * E) 1 0 = 0) :
    (E * shB c) 0 1 = (E * shB c) 1 0 := by
  simp [Hm, shB, Matrix.mul_apply, Fin.sum_univ_two] at h ⊢
  linear_combination -h

/-- The initial state: `H` itself is `state t 1 h 0 1`. -/
lemma Hm_state (t : ℚ) (h : ℚ) : Hm (t * h) = state t 1 h 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Hm, state]

/-- One pair applied to the running product: if `c • (Hm a0 * E)` is a state, so is the next one. -/
lemma step_word {t P Q r s u v a b x z c a0 : ℚ} {E : M2} (ht : t ^ 2 * Q = P)
    (hx : P * s * x = Q * r - a) (hz : a * z = Q * s - b)
    (hE : c • (Hm a0 * E) = state t r s u v) :
    (Q * c) • (Hm a0 * (E * shB (t * x) * shA (t * z))) =
      state t a b (Q * (u + x * v)) (Q * v + P * z * (u + x * v)) := by
  rw [← step_state ht hx hz, ← hE]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, smul_smul, mul_comm Q c]

end Guyot
