import LeanProofs.Completion.Spectral

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
open scoped ComplexOrder
variable {n ι : Type} [Fintype n] [DecidableEq n]

/-- Zero vectors contribute a zero projector. -/
def piece (s : ℝ) (v : n → ℂ) : Matrix n n ℂ :=
  ((s:ℂ) / (star v ⬝ᵥ v)) • vecMulVec v (star v)

omit [DecidableEq n] in
lemma piece_hermitian (s : ℝ) (v : n → ℂ) : (piece s v).IsHermitian := by
  have a := (Matrix.star_dotProduct v v).symm
  rw [IsHermitian,piece,conjTranspose_smul,conjTranspose_vecMulVec,star_star,star_div₀,a,
    Complex.star_def,conj_ofReal]

omit [DecidableEq n] in
lemma piece_action (s : ℝ) (v w : n → ℂ) :
    piece s v *ᵥ w = (((s:ℂ)/(star v ⬝ᵥ v))*(star v ⬝ᵥ w)) • v := by
  rw [piece,smul_mulVec,vecMulVec_mulVec,←smul_smul]
  congr 1
  funext i
  change v i * _ = _ * v i
  exact mul_comm ..

lemma generators (S : Finset ι) (f : ι → ℝ) (x : ι → n → ℂ)
    (orth : ∀ i j, i ≠ j → ∑ l, star (x i l) * x j l = 0) :
    ∃ A : Matrix n n ℂ, A.IsHermitian ∧
      ∀ t, evolve A (∑ i ∈ S, x i) t = ∑ i ∈ S, ch (f i) t • x i := by
  classical
  let A := ∑ i ∈ S, piece (f i) (x i)
  have h : A.IsHermitian := by
    rw [IsHermitian,show A = _ from rfl,conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (piece_hermitian _ _).eq
  refine ⟨A,h,fun t => ?_⟩
  rw [evolve,mulVec_sum]
  apply Finset.sum_congr rfl
  intro i u
  apply evolve_eigen h
  unfold A
  rw [sum_mulVec,Finset.sum_eq_single_of_mem i u]
  · by_cases z : x i = 0
    · simp [z]
    have m : star (x i) ⬝ᵥ x i ≠ 0 := mt dotProduct_star_self_eq_zero.mp z
    rw [piece_action,div_mul_cancel₀ _ m]
  · intro j _ d
    rw [piece_action,show star (x j) ⬝ᵥ x i = 0 from orth j i d,mul_zero,zero_smul]
end ProductTrajectory
end
