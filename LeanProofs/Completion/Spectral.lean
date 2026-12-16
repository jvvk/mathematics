import LeanProofs.Completion.Evolution

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Combine equal frequencies before dropping zero components. -/
theorem resolve (h : A.IsHermitian) (v : n → ℂ) :
    ∃ (S : Finset ℝ) (W : ℝ → n → ℂ),
      (∀ s ∈ S, W s ≠ 0) ∧ (∀ s ∈ S, A *ᵥ W s = (s:ℂ) • W s) ∧
      (∀ s r, s ≠ r → star (W s) ⬝ᵥ W r = 0) ∧
      ∀ t, evolve A v t = ∑ s ∈ S, ch s t • W s := by
  classical
  let U := (h.eigenvectorUnitary : Matrix n n ℂ)
  have a : star U * U = 1 := Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2
  have b : U * star U = 1 := Unitary.mul_star_self_of_mem h.eigenvectorUnitary.2
  let w := star U *ᵥ v
  let Z := fun (s : ℝ) i => if h.eigenvalues i = s then w i else 0
  let W := fun s => U *ᵥ Z s
  let T := Finset.univ.image h.eigenvalues
  have sum : ∑ s ∈ T, W s = v := by
    unfold W
    rw [←mulVec_sum]
    have e : ∑ s ∈ T, Z s = w := by
      funext i
      simp [Finset.sum_apply,Z,T]
    rw [e,show w = star U *ᵥ v from rfl,mulVec_mulVec,b,one_mulVec]
  have eig (s : ℝ) : A *ᵥ W s = (s:ℂ) • W s := by
    let D := diagonal (fun i => (h.eigenvalues i : ℂ))
    have r : D *ᵥ Z s = (s:ℂ) • Z s := by
      funext i
      rw [show D = _ from rfl,mulVec_diagonal,Pi.smul_apply,smul_eq_mul]
      unfold Z; split <;> simp_all only [mul_zero]
    have d : A = U * D * star U := spectrum_eq h
    unfold W
    rw [d,mulVec_mulVec,Matrix.mul_assoc _ (star U),a,Matrix.mul_one,←mulVec_mulVec,r,mulVec_smul]
  refine ⟨T.filter (fun s => W s ≠ 0),W,fun s g => (Finset.mem_filter.mp g).2,fun s _ => eig s,
    fun s r d => eigen_orthogonal h (eig s) (eig r) d,fun t => ?_⟩
  calc
    evolve A v t = evolve A (∑ s ∈ T, W s) t := by rw [sum]
    _ = ∑ s ∈ T, ch s t • W s := by
      rw [evolve,mulVec_sum]
      exact Finset.sum_congr rfl fun s _ => evolve_eigen h (eig s) t
    _ = _ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset ..)
      intro s y g
      have e : W s = 0 := by by_contra e; exact g (Finset.mem_filter.mpr ⟨y,e⟩)
      rw [e,smul_zero]
end ProductTrajectory
end
