import PassageRatio
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ}
lemma speed_exp (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) :
    Real.exp (-(256/(H:ℝ)^2)) ≤ speed p H^2 := by
  have e : (8:ℝ) ≤ resistance p H :=
    le_trans (by norm_num [resistance] : (8:ℝ) ≤ resistance p 8)
      ((resistance_inc hp).monotone (by omega))
  have y : (10:ℝ) ≤ H := by exact_mod_cast a
  have d : 0 < (H:ℝ)^2 := by nlinarith
  have g : 0 < resistance p H := by linarith
  have k : Real.exp (-(128/(H:ℝ)^2)) ≤ speed p H := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _),mul_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (speed_pos hp a).le)
    unfold speed
    field_simp
    nlinarith [show (H:ℝ)^2 ≤ 2*resistance p H^2 by
      have h : (H:ℝ) ≤ resistance p H+1 := by unfold resistance; split <;> linarith
      nlinarith]
  rw [show -(256/(H:ℝ)^2) = 2* -(128/(H:ℝ)^2) by ring,two_mul,Real.exp_add,←sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le k _
lemma atom_compare (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n j : ℕ) :
    Real.exp (-(256/(H:ℝ)^2))^j * atom p H n 1 ≤ atom p H (n+2*j) 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_assoc,show n+2*(j+1) = n+2*j+2 by omega]
    exact (mul_le_mul (speed_exp hp a) ih (mul_nonneg (by positivity) (atom_nn hp ..))
      (sq_nonneg _)).trans (atom_ratio hp a _)
lemma atom_window (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) {n m : ℕ} {K : ℝ}
    (l : n ≤ m) (w : (↑m:ℝ) - n ≤ K*(H:ℝ)^2) (e : n%2=m%2) :
    Real.exp (-(256*K)) * atom p H n 1 ≤ atom p H m 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, m=n+2*j := ⟨(m-n)/2,by omega⟩
  apply le_trans _ (atom_compare hp a n j)
  apply mul_le_mul_of_nonneg_right _ (atom_nn hp ..)
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  have z : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  push_cast at w
  field_simp
  linarith
#print axioms atom_window
end Corner.Duration

