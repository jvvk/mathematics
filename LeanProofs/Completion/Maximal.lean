import LeanProofs.Completion.Bipartite

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {m : Type} [Fintype m] [DecidableEq m]
lemma propagator_transpose (A : Matrix m m ℂ) (t : ℝ) :
    propagator Aᵀ t = (propagator A t)ᵀ := by
  rw [propagator,propagator,←transpose_smul,Matrix.exp_transpose]

abbrev QubitPair := Fin 2 × Fin 2
/-- The reduced density matrix is proportional to the identity. -/
def maximal (v : QubitPair → ℂ) :=
  ∃ r : ℂ, reshape v * (reshape v)ᴴ = r • (1 : SO4.M2)

/-- Theorem 10 directly for the Hamiltonian, with the second local action transposed
when passing between matrix and tensor coordinates. -/
theorem maximal_local (H : Matrix QubitPair QubitPair ℂ) (h : H.IsHermitian)
    (v : QubitPair → ℂ) (hp : ∀ t, maximal (evolve H v t)) :
    ∃ A B : SO4.M2, A.IsHermitian ∧ B.IsHermitian ∧ ∀ t,
      evolve H v t = (propagator A t ⊗ₖ propagator B t) *ᵥ v := by
  obtain ⟨S,W,u,o,e⟩ := reshape_spectrum h v
  have g (t : ℝ) : reshape (evolve H v t) = MaxEnt.Nt S W t := e t
  have f (t : ℝ) : ∃ r : ℂ, MaxEnt.Nt S W t * (MaxEnt.Nt S W t)ᴴ = r • 1 := by
    rw [←g]; exact hp t
  obtain ⟨A,C,hA,hC,a⟩ := MaxEnt.maxent S W u (fun s _ r _ => o s r) f
  refine ⟨A,Cᵀ,hA,hC.transpose,fun t => reshape_inj ?_⟩
  rw [reshape_action,propagator_transpose,transpose_transpose,g,a,←g,evolve_zero]
  rfl
end ProductTrajectory
end
