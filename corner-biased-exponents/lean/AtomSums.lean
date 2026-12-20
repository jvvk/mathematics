import AtomCompare
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ}
lemma atom_upper (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n : ℕ) :
    (H:ℝ)^2 * Real.exp (-512) * atom p H (n+1) 1 * resistance p H ≤ miss p H n 1 := by
  have f : 0 < H := by omega
  let T := H.toNat^2
  have eq : (T:ℝ) = (H:ℝ)^2 := by
    unfold T; rw [Nat.cast_pow,←Int.cast_natCast,Int.toNat_of_nonneg f.le]
  have g (k : ℕ) (h : k ≤ T) :
      (k:ℝ)*Real.exp (-512)*atom p H (n+1) 1 + success p H n 1 ≤ success p H (n+2*k) 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have t : (k:ℝ) ≤ T := by exact_mod_cast (show k ≤ T by omega)
      have w := atom_window hp a (n:=n+1) (m:=n+2*k+1) (K:=2) (by omega)
        (by push_cast; linarith) (by omega)
      norm_num at w
      rw [show n+2*(k+1)=n+2*k+1+1 by omega,atom_inc f,atom_inc f,Nat.cast_succ]
      linarith [ih (by omega),atom_nn hp H (n+2*k+1+1) 1]
  have u := g T le_rfl
  rw [eq] at u
  have z := (success_error hp f (by decide : (0:ℤ) ≤ 1) (by omega) (n+2*T)).1
  unfold miss at *
  linarith [mul_le_mul_of_nonneg_left u (resistance_pos hp f).le]
lemma atom_lower_sum (hp : 0 < p ∧ p < 1) (a : 10 ≤ H) (n : ℕ) {K : ℝ}
    (r : (n:ℝ) ≤ K*(H:ℝ)^2) (e : (n:ℤ)%2=(H-1)%2) :
    Real.exp (-(256*K))*success p H n 1 ≤ (n:ℝ)*atom p H n 1 := by
  have g (k : ℕ) (h : k ≤ n) :
      Real.exp (-(256*K))*success p H k 1 ≤ (k:ℝ)*atom p H n 1 := by
    induction k with
    | zero => simp [success,show ¬ H ≤ 1 by omega]
    | succ k ih =>
      have d : Real.exp (-(256*K)) * atom p H (k+1) 1 ≤ atom p H n 1 := by
        by_cases u : 0 < atom p H (k+1) 1
        · have l := (atom_support (by omega : 3 ≤ H) hp _ (by decide : (0:ℤ)<1) (by omega)).mp u
          exact atom_window hp a h (by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]) (by omega)
        · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (le_of_not_gt u)).trans (atom_nn hp ..)
      rw [atom_inc (by omega : 0 < H),Nat.cast_succ]
      linarith [ih (by omega)]
  exact g _ le_rfl
#print axioms atom_upper
#print axioms atom_lower_sum
end Corner.Duration

