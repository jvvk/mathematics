import PassageAtom
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H : ℤ}
lemma atom_order (hp : 0 < p ∧ p < 1) (H : ℤ) (n : ℕ) {i j : ℤ}
    (u : i ≤ j) (e : i%2=j%2) :
    atom p H n i * atom p H (n+2) j ≤ atom p H (n+2) i * atom p H n j := by
  induction n generalizing i j with
  | zero =>
    have k := mul_nonneg (atom_nn hp H 2 i) (atom_nn hp H 0 j)
    by_cases g : i=H
    · have t : atom p H 2 j = 0 := by rw [atom,ite_eq_right (by omega)]
      rw [t,mul_zero]; exact k
    · rw [show atom p H 0 i = 0 by simp [atom,g],zero_mul]; exact k
  | succ n ih =>
    by_cases a : i=j
    · rw [a,mul_comm]
    by_cases b : 0 < i ∧ i < H
    case neg =>
      rw [atom,ite_eq_right b,zero_mul]
      exact mul_nonneg (atom_nn hp ..) (atom_nn hp ..)
    by_cases c : 0 < j ∧ j < H
    case neg =>
      rw [show atom p H (n+1+2) j = 0 by rw [atom,ite_eq_right c],mul_zero]
      exact mul_nonneg (atom_nn hp ..) (atom_nn hp ..)
    have w (x : ℤ) (m : 0 < x ∧ x < H) (t : ℕ) :
        atom p H (t+1) x =
        upProb p x * atom p H t (x+1) + (1-upProb p x)*atom p H t (x-1) := by
      rw [atom,ite_eq_left m]
    rw [show n+1+2=n+2+1 by omega,w i b n,w j c (n+2),w i b (n+2),w j c n]
    obtain ⟨l,r⟩ := up_valid hp i
    obtain ⟨s,t⟩ := up_valid hp j
    have x : 0 < 1-upProb p i := by linarith
    have y : 0 < 1-upProb p j := by linarith
    linear_combination
      (upProb p i*upProb p j)*ih (i:=i+1) (j:=j+1) (by omega) (by omega) +
      (upProb p i*(1-upProb p j))*ih (i:=i+1) (j:=j-1) (by omega) (by omega) +
      ((1-upProb p i)*upProb p j)*ih (i:=i-1) (j:=j+1) (by omega) (by omega) +
      ((1-upProb p i)*(1-upProb p j))*ih (i:=i-1) (j:=j-1) (by omega) (by omega)
#print axioms atom_order
end Corner.Duration

