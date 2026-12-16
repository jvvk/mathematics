import LeanProofs.Completion.Multipartite

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
namespace Heisenberg
lemma pauli : σx.IsHermitian ∧ σy.IsHermitian ∧ σz.IsHermitian := by
  refine ⟨?_,?_,?_⟩ <;> rw [IsHermitian] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [σx,σy,σz]

def exchange := (σx ⊗ₖ σx) + (σy ⊗ₖ σy) + (σz ⊗ₖ σz)
def fieldTerm := localSum σz σz
lemma herm_exchange : exchange.IsHermitian := by
  rw [IsHermitian,exchange,conjTranspose_add,conjTranspose_add]
  simp only [conjTranspose_kronecker,pauli.1.eq,pauli.2.1.eq,pauli.2.2.eq]
lemma herm_field : fieldTerm.IsHermitian := by
  rw [IsHermitian,fieldTerm,localSum,conjTranspose_add]
  simp only [conjTranspose_kronecker,pauli.2.2.eq,conjTranspose_one]
lemma herm_Hh : Hh.IsHermitian := by
  exact ((herm_exchange.smul (k:=(1/2:ℂ)) (by simp [IsSelfAdjoint])).sub
    (herm_field.smul (k:=(1/2:ℂ)) (by simp [IsSelfAdjoint]))).add
    (isHermitian_one.smul (k:=(3/2:ℂ)) (by simp [IsSelfAdjoint]))

def psi : QubitPair → ℂ := fun i => Mt 0 i.1 i.2
lemma initial_sum : psi = ∑ k, vecV k := by
  funext i
  simp [psi,M_eq_sum,Matrix.sum_apply,Finset.sum_apply,zz,vecV]
lemma actual_motion (t : ℝ) : reshape (evolve Hh psi t) = Mt t := by
  have e (k : Fin 4) : propagator Hh t *ᵥ vecV k = zz t ^ k.val • vecV k := by
    rw [zz_pow]
    exact evolve_eigen herm_Hh (s:=(k.val:ℝ)) (by push_cast; exact H_mulVec k) t
  rw [initial_sum,evolve,mulVec_sum,M_eq_sum]
  ext i j
  simp only [reshape,Finset.sum_apply,Matrix.sum_apply,Matrix.smul_apply,e,Pi.smul_apply,vecV]
lemma no_constant_local : ¬ ∃ A B : SO4.M2, A.IsHermitian ∧ B.IsHermitian ∧ ∀ t,
    evolve Hh psi t = (propagator A t ⊗ₖ propagator B t) *ᵥ psi := by
  rintro ⟨A,B,hA,hB,e⟩
  apply not_local
  refine ⟨A,Bᵀ,hA,hB.transpose,fun t => ?_⟩
  rw [←actual_motion t,e,reshape_action]
  change _ = propagator A t * Mt 0 * propagator Bᵀ t
  rw [propagator_transpose]; rfl
end Heisenberg
end ProductTrajectory
end
