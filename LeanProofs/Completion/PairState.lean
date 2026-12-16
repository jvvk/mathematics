import LeanProofs.Completion.Generators

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
def pairState (a : m → ℂ) (b : n → ℂ) : m × n → ℂ := fun i => a i.1 * b i.2
def reshape (v : m × n → ℂ) : Matrix m n ℂ := fun i j => v (i,j)
omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
lemma reshape_inj : Function.Injective (reshape (m:=m) (n:=n)) := by
  intro v w e
  funext i
  exact congrArg (fun X : Matrix m n ℂ => X i.1 i.2) e
omit [DecidableEq m] [DecidableEq n] in
lemma pair_action (A : Matrix m m ℂ) (B : Matrix n n ℂ) (a : m → ℂ) (b : n → ℂ) :
    (A ⊗ₖ B) *ᵥ pairState a b = pairState (A *ᵥ a) (B *ᵥ b) := by
  funext ⟨i,j⟩
  simp only [mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,pairState,
    Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring
omit [DecidableEq m] [DecidableEq n] in
lemma reshape_action (A : Matrix m m ℂ) (B : Matrix n n ℂ) (v : m × n → ℂ) :
    reshape ((A ⊗ₖ B) *ᵥ v) = A * reshape v * Bᵀ := by
  ext i j
  simp only [reshape,mulVec,dotProduct,Fintype.sum_prod_type,kronecker_apply,
    Matrix.mul_apply,transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma reshape_spectrum {H : Matrix (m × n) (m × n) ℂ} (h : H.IsHermitian) (v : m × n → ℂ) :
    ∃ (S : Finset ℝ) (W : ℝ → Matrix m n ℂ), (∀ s ∈ S, W s ≠ 0) ∧
      (∀ s r, s ≠ r → ∑ i, ∑ j, star (W s i j) * W r i j = 0) ∧
      ∀ t, reshape (evolve H v t) = ∑ s ∈ S, ch s t • W s := by
  obtain ⟨S,X,u,_,o,e⟩ := resolve h v
  refine ⟨S,fun s => reshape (X s),?_,?_,?_⟩
  · intro s g b
    exact u s g (reshape_inj (b.trans (show 0 = reshape (0 : m × n → ℂ) from rfl)))
  · intro s r d
    have y := o s r d
    rw [dotProduct,Fintype.sum_prod_type] at y
    exact y
  · intro t
    rw [e]
    ext i j
    simp [reshape,Matrix.sum_apply,Finset.sum_apply]
end ProductTrajectory
end
