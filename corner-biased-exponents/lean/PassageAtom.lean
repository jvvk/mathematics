import DiameterLaw
noncomputable section
namespace Corner.Duration
variable {p : ℝ} {H i : ℤ}
def atom (p : ℝ) (H : ℤ) : ℕ → ℤ → ℝ
  | 0,i => if i = H then 1 else 0
  | n+1,i => if 0 < i ∧ i < H then
      upProb p i * atom p H n (i+1) + (1-upProb p i)*atom p H n (i-1) else 0
lemma up_valid (hp : 0 < p ∧ p < 1) (i : ℤ) : 0 < upProb p i ∧ upProb p i < 1 := by
  unfold upProb; split <;> constructor <;> linarith
lemma atom_nn (hp : 0 < p ∧ p < 1) (H : ℤ) (n : ℕ) (i : ℤ) : 0 ≤ atom p H n i := by
  induction n generalizing i with
  | zero => rw [atom]; split <;> norm_num
  | succ n ih =>
    obtain ⟨x,y⟩ := up_valid hp i
    rw [atom]
    split
    · exact add_nonneg (mul_nonneg x.le (ih _)) (mul_nonneg (by linarith) (ih _))
    · exact le_rfl
lemma atom_inc (_hh : 0 < H) (p : ℝ) (n : ℕ) (i : ℤ) :
    success p H (n+1) i = success p H n i + atom p H (n+1) i := by
  induction n generalizing i with
  | zero =>
    simp only [success,atom]
    split_ifs <;> first | omega | ring
  | succ n ih =>
    rw [success,atom]
    conv_rhs => lhs; rw [success]
    split_ifs <;> first | omega | ring1 | (rw [ih,ih]; ring)
lemma atom_support (big : 3 ≤ H) (hp : 0 < p ∧ p < 1) (n : ℕ) (l : 0 < i) (r : i < H) :
    0 < atom p H n i ↔ H-i ≤ n ∧ (n:ℤ)%2=(H-i)%2 := by
  induction n generalizing i with
  | zero => simp [atom,ne_of_lt r]; omega
  | succ n ih =>
    obtain ⟨x,y⟩ := up_valid hp i
    rw [atom,ite_eq_left ⟨l,r⟩]
    have a : 0 < atom p H n (i+1) ↔ (H-(i+1) ≤ n ∧ (n:ℤ)%2=(H-(i+1))%2 ∧
        (i+1=H → n=0)) := by
      by_cases e : i+1=H
      · cases n <;> simp [atom,e]
      · rw [ih (by omega) (by omega)]; omega
    have d : 0 < atom p H n (i-1) → H-(i-1) ≤ n ∧ (n:ℤ)%2=(H-(i-1))%2 := by
      by_cases e : 0 < i-1
      · exact (ih e (by omega)).mp
      · cases n <;> simp [atom,show ¬1 < i by omega,show i-1 ≠ H by omega]
    constructor
    · intro t
      by_cases g : 0 < atom p H n (i+1)
      · have := a.mp g; omega
      · have b : 0 < atom p H n (i-1) := by
          by_contra! j
          nlinarith
        have := d b; omega
    · intro k
      by_cases e : i+1=H ∧ n ≠ 0
      · have z : 0 < i-1 := by omega
        have b := (ih z (by omega)).mpr (by omega)
        exact add_pos_of_nonneg_of_pos (mul_nonneg x.le (atom_nn hp ..))
          (mul_pos (by linarith) b)
      · exact add_pos_of_pos_of_nonneg (mul_pos x (a.mpr (by omega)))
          (mul_nonneg (by linarith) (atom_nn hp ..))
end Corner.Duration

