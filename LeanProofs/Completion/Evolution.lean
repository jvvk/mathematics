import LeanProofs.ProductTrajectory

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}

/-- Evolution of a state in the specified product basis. -/
def propagator (A : Matrix n n ℂ) (t : ℝ) := NormedSpace.exp (-((t:ℂ)*I) • A)
def evolve (A : Matrix n n ℂ) (v : n → ℂ) (t : ℝ) := propagator A t *ᵥ v

@[simp] lemma evolve_zero (A : Matrix n n ℂ) (v : n → ℂ) : evolve A v 0 = v := by
  simp [evolve, propagator]

lemma spectrum_eq (h : A.IsHermitian) :
    A = (h.eigenvectorUnitary : Matrix n n ℂ) *
      diagonal (fun k => (h.eigenvalues k : ℂ)) * star (h.eigenvectorUnitary : Matrix n n ℂ) := by
  have g := h.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at g
  simpa [Function.comp_def] using g

lemma evolve_eigen (h : A.IsHermitian) {v : n → ℂ} {s : ℝ}
    (e : A *ᵥ v = (s:ℂ) • v) (t : ℝ) : evolve A v t = ch s t • v := by
  let U := (h.eigenvectorUnitary : Matrix n n ℂ)
  have a : star U * U = 1 := Unitary.star_mul_self_of_mem h.eigenvectorUnitary.2
  have b : U * star U = 1 := Unitary.mul_star_self_of_mem h.eigenvectorUnitary.2
  let w := star U *ᵥ v
  have hw : U *ᵥ w = v := by rw [show w = _ from rfl, mulVec_mulVec, b, one_mulVec]
  have eq : diagonal (fun k => (h.eigenvalues k : ℂ)) *ᵥ w = (s:ℂ) • w := by
    have r := congrArg (fun y => star U *ᵥ y) e
    conv_lhs at r => rw [spectrum_eq h]
    change star U *ᵥ ((U * _ * star U) *ᵥ v) = _ at r
    rw [←mulVec_mulVec,←mulVec_mulVec,mulVec_mulVec _ (star U) U,a,one_mulVec,mulVec_smul] at r
    exact r
  have g : diagonal (fun k => ch (h.eigenvalues k) t) *ᵥ w = ch s t • w := by
    funext i
    have y := congrFun eq i
    simp only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at y ⊢
    by_cases z : w i = 0
    · simp [z]
    rw [ofReal_injective (mul_right_cancel₀ z y)]
  rw [evolve,propagator,Heisenberg.exp_hermitian h t,←mulVec_mulVec,←mulVec_mulVec]
  change U *ᵥ (diagonal (fun k => ch (h.eigenvalues k) t) *ᵥ w) = _
  rw [g,mulVec_smul,hw]

omit [DecidableEq n] in
lemma eigen_orthogonal (h : A.IsHermitian) {x y : n → ℂ} {s r : ℝ}
    (u : A *ᵥ x = (s:ℂ) • x) (v : A *ᵥ y = (r:ℂ) • y) (d : s ≠ r) :
    star x ⬝ᵥ y = 0 := by
  have e : star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (A *ᵥ y) := by
    rw [star_mulVec,h.eq,dotProduct_mulVec]
  rw [u,v,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,Complex.star_def,conj_ofReal] at e
  exact (mul_eq_zero.mp (show ((s:ℂ)-r)*(star x ⬝ᵥ y) = 0 by rw [sub_mul,e,sub_self])).resolve_left
    (sub_ne_zero.mpr (ofReal_injective.ne d))
end ProductTrajectory
end
