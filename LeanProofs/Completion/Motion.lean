import LeanProofs.Completion.Maximal

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
lemma ch_deriv (s t : ℝ) : HasDerivAt (ch s) (ch s t * (-(I*s))) t := by
  have k := (((((hasDerivAt_id' t).ofReal_comp).const_mul (s:ℂ)).const_mul I).neg).cexp
  simpa [ch] using! k

lemma component_deriv {A : Matrix n n ℂ} (h : A.IsHermitian) (v : n → ℂ) (i : n) (t : ℝ) :
    HasDerivAt (fun u => evolve A v u i) (-I * (A *ᵥ evolve A v t) i) t := by
  obtain ⟨S,W,_,e,_,r⟩ := resolve h v
  simp_rw [r]
  rw [mulVec_sum,Finset.sum_apply,Finset.mul_sum]
  simp_rw [Finset.sum_apply]
  apply HasDerivAt.fun_sum
  intro s y
  rw [mulVec_smul,e s y]
  simp only [Pi.smul_apply,smul_eq_mul]
  convert (ch_deriv s t).mul_const (W s i) using 1
  ring

def localSum (A : Matrix m m ℂ) (B : Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  (A ⊗ₖ (1 : Matrix n n ℂ)) + ((1 : Matrix m m ℂ) ⊗ₖ B)

lemma on_orbit {H : Matrix (m × n) (m × n) ℂ} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (h : H.IsHermitian) (u : A.IsHermitian) (v : B.IsHermitian) {a : m → ℂ} {b : n → ℂ}
    (e : ∀ t, evolve H (pairState a b) t = pairState (evolve A a t) (evolve B b t)) (t : ℝ) :
    H *ᵥ evolve H (pairState a b) t = localSum A B *ᵥ evolve H (pairState a b) t := by
  funext ⟨i,j⟩
  have g := component_deriv h (pairState a b) (i,j) t
  simp_rw [e] at g
  have p := g.unique ((component_deriv u a i t).mul (component_deriv v b j t))
  rw [e,localSum,add_mulVec,pair_action,pair_action,one_mulVec,one_mulVec]
  apply mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero)
  rw [p]
  simp only [Pi.add_apply,pairState]
  ring
end ProductTrajectory
end
