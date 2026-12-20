import MissBlocks
open MeasureTheory
noncomputable section
namespace Corner.Duration
variable {H d : ℤ}
lemma first_flux (p : ℝ) : p * resistance p 1 = flux p := by
  norm_num [resistance,flux]; ring
theorem first_upper (P Q : Bias) (hd : d=1 ∨ d= -1) (a : 10 ≤ H) (b : Bool) (x : ℤ)
    (n t j : ℕ) (e : t*j ≤ n)
    (g : resistance (effective P Q b d x) H^2 ≤ t*flux (effective P Q b d x)) :
    (law P Q).real (first b d H x (n+2)) * (H:ℝ)^2 * resistance (effective P Q b d x) H ≤
      Real.exp 512 * (1/2:ℝ)^j * flux (effective P Q b d x) := by
  let p := effective P Q b d x
  have h := effective_ok P Q b d x
  have u : 0 < H := by omega
  have k := (atom_upper h a n).trans (miss_decay h u g e (by decide : (0:ℤ) ≤ 1) (by omega))
  rw [Real.exp_neg] at k
  rw [first_mass P Q hd u,←first_flux]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr (Real.exp_pos 512))
  rw [show (Real.exp 512)⁻¹ * (Real.exp 512 * (1/2:ℝ)^j *
      (p*resistance p 1)) = p*((1/2:ℝ)^j*resistance p 1) by
    field_simp]
  linarith [mul_le_mul_of_nonneg_left k h.1.le]
theorem first_lower (P Q : Bias) (hd : d=1 ∨ d= -1) (a : 10 ≤ H) (b : Bool) (x : ℤ)
    (n : ℕ) (K : ℝ) (r : (↑(n+1:ℕ):ℝ) ≤ K*(H:ℝ)^2)
    (e : (↑(n+1:ℕ):ℤ)%2=(H-1)%2)
    (g : resistance (effective P Q b d x) H^2 ≤ ↑(n+1:ℕ)*flux (effective P Q b d x)) :
    Real.exp (-(256*K)) * flux (effective P Q b d x) / 2 ≤
      (law P Q).real (first b d H x (n+2)) * K * (H:ℝ)^2 * resistance (effective P Q b d x) H := by
  have h := effective_ok P Q b d x
  have u : 0 < H := by omega
  have w := (atom_lower_sum h a _ r e).trans (mul_le_mul_of_nonneg_right r (atom_nn h ..))
  have v := miss_half h u (by decide : (0:ℤ) ≤ 1) (by omega) g
  unfold miss at v
  rw [first_mass P Q hd u,←first_flux]
  have d := mul_le_mul_of_nonneg_left w (resistance_pos h u).le
  have b' := mul_le_mul_of_nonneg_left v (Real.exp_pos (-(256*K))).le
  linarith [mul_le_mul_of_nonneg_left d h.1.le,mul_le_mul_of_nonneg_left b' h.1.le]
#print axioms first_upper
#print axioms first_lower
end Corner.Duration

