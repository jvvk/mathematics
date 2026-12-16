import LeanProofs.Completion.Spin

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
namespace Heisenberg
/-- Divide the rank-one density operator by its trace before reducing it. -/
def reduced (v : QubitPair → ℂ) : SO4.M2 :=
  let R := reshape v * (reshape v)ᴴ
  R.trace⁻¹ • R
def concurrence (v : QubitPair → ℂ) : ℝ :=
  2 * ‖(reshape v).det‖ / (∑ i, ∑ j, normSq (reshape v i j))

lemma gram_trace (t : ℝ) : (Mt t * (Mt t)ᴴ).trace = 6 := by
  have k := congrArg Complex.ofReal (normSq_M t)
  simp only [Complex.ofReal_sum,Complex.ofReal_ofNat,←Complex.mul_conj] at k
  simpa only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.star_def] using k

lemma reduced_invariants (t : ℝ) :
    (reduced (evolve Hh psi t)).trace = 1 ∧ (reduced (evolve Hh psi t)).det = 1/36 := by
  simp only [reduced,actual_motion,gram_trace t,trace_smul,smul_eq_mul,det_smul,
    Fintype.card_fin,det_mul,det_conjTranspose,det_M,star_one]
  norm_num

lemma schmidt (t : ℝ) (s : ℂ) :
    s ∈ spectrum ℂ (reduced (evolve Hh psi t)) ↔
    s = 1/2 + ↑(Real.sqrt 2)/3 ∨ s = 1/2 - ↑(Real.sqrt 2)/3 := by
  obtain ⟨u,v⟩ := reduced_invariants t
  have y : (↑(Real.sqrt 2):ℂ)^2=2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_fin_two,u,v]
  change Polynomial.eval s _ = 0 ↔ _
  rw [←sub_eq_zero (a:=s),←sub_eq_zero (a:=s),←mul_eq_zero]
  refine eq_iff_eq_cancel_right.mpr ?_
  simp only [Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_mul,Polynomial.eval_C]
  linear_combination y/9

lemma constant_concurrence (t : ℝ) : concurrence (evolve Hh psi t) = 1/3 := by
  simp only [concurrence,actual_motion,det_M,norm_one,normSq_M]
  norm_num
end Heisenberg
end ProductTrajectory
end
