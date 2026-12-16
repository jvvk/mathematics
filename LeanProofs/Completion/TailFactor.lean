import LeanProofs.Completion.ManyBody

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
namespace Many
lemma absorb (m : ℕ) (ds : List ℕ) (a : Factors m ds) (c : ℂ) :
    ∃ b : Factors m ds, c • initial m ds a = initial m ds b := by
  cases ds with
  | nil =>
    change Fin m → ℂ at a
    exact ⟨c • a,rfl⟩
  | cons n ds =>
    change (Fin m → ℂ) × Factors n ds at a
    obtain ⟨x,y⟩ := a
    refine ⟨(c • x,y),?_⟩
    change c • pairState x (initial n ds y) = pairState (c • x) (initial n ds y)
    funext i
    exact (mul_assoc _ _ _).symm

lemma tail_factor {m n : ℕ} {ds : List ℕ} {x : Fin m → ℂ} {y : Index n ds → ℂ}
    (hx : x ≠ 0) (e : ∃ a, pairState x y = initial m (n :: ds) a) :
    ∃ b, y = initial n ds b := by
  obtain ⟨a,u⟩ := e
  change (Fin m → ℂ) × Factors n ds at a
  obtain ⟨f,g⟩ := a
  change pairState x y = pairState f (initial n ds g) at u
  obtain ⟨i,d⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at d
  obtain ⟨b,v⟩ := absorb n ds g (f i / x i)
  refine ⟨b,?_⟩
  rw [←v]
  funext j
  change y j = (f i / x i) * initial n ds g j
  rw [div_mul_eq_mul_div,eq_div_iff d,mul_comm]
  exact congrFun u (i,j)
end Many

lemma evolve_nonzero {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ)
    {v : m → ℂ} (z : v ≠ 0) (t : ℝ) : evolve A v t ≠ 0 := by
  intro h
  apply z
  apply Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp (-((t:ℂ)*I) • A))
  rw [mulVec_zero]
  exact h
end ProductTrajectory
end
