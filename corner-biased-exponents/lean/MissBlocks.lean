import CrestAtom
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H i : ℤ} {t : ℕ}
lemma miss_step (p : ℝ) (l : 0 < i) (r : i < H) (n : ℕ) :
    miss p H (n+1) i = upProb p i*miss p H n (i+1) +
      (1-upProb p i)*miss p H n (i-1) := by
  unfold miss
  rw [success,ite_eq_right r.not_ge,ite_eq_right l.not_ge]
  linear_combination -harmonic p i
lemma miss_half (hp : 0 < p ∧ p < 1) (a : 0 < H) (l : 0 ≤ i) (r : i ≤ H)
    (g : resistance p H^2 ≤ t*flux p) :
    miss p H t i ≤ resistance p i / 2 := by
  obtain ⟨b,e⟩ := success_error hp a l r t
  have d : 0 < resistance p H := resistance_pos hp a
  apply le_of_mul_le_mul_left _ (pow_pos d 2)
  unfold barrierMass at e
  linarith [mul_le_mul_of_nonneg_right g b,mul_nonneg d.le (sq_nonneg (resistance p i))]
lemma miss_shift (hp : 0 < p ∧ p < 1) (a : 0 < H)
    (g : resistance p H^2 ≤ t*flux p) (n : ℕ) (l : 0 ≤ i) (r : i ≤ H) :
    miss p H (t+n) i ≤ miss p H n i / 2 := by
  induction n generalizing i with
  | zero =>
    by_cases u : H ≤ i
    · rw [show i=H by omega]
      cases t <;> simp [miss,success]
    rw [Nat.add_zero,show miss p H 0 i = resistance p i by simp [miss,success,u]]
    exact miss_half hp a l r g
  | succ n ih =>
    rw [←Nat.add_assoc]
    by_cases u : i=H
    · simp [u,miss,success]
    by_cases v : i=0
    · simp [v,miss,success,a.not_ge]
    have x : 0 < i := by omega
    have y : i < H := by omega
    rw [miss_step p x y,miss_step p x y]
    obtain ⟨b,d⟩ := up_valid hp i
    have z : 0 < 1-upProb p i := by linarith
    linear_combination (upProb p i)*ih (i:=i+1) (by omega) (by omega) +
      (1-upProb p i)*ih (i:=i-1) (by omega) (by omega)
lemma miss_decay (hp : 0 < p ∧ p < 1) (a : 0 < H) (g : resistance p H^2 ≤ t*flux p)
    {j n : ℕ} (e : t*j ≤ n) (l : 0 ≤ i) (r : i ≤ H) :
    miss p H n i ≤ (1/2:ℝ)^j*resistance p i := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero,one_mul,miss]
    exact sub_le_self _ (mul_nonneg (resistance_pos hp a).le (success_bound hp ..).1)
  | succ j ih =>
    rw [Nat.mul_succ] at e
    have x := miss_shift hp a g (n-t) l r
    rw [show t+(n-t)=n by omega] at x
    rw [pow_succ]
    linarith [ih (n:=n-t) (by omega)]
#print axioms miss_decay
end Corner.Duration

