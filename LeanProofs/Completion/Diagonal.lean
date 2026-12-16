import LeanProofs.Completion.Schmidt

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
namespace Heisenberg
lemma diagonal_wave {n : Type} [Fintype n] [DecidableEq n]
    (f : n → ℝ) (v : n → ℂ) (t : ℝ) (i : n) :
    evolve (diagonal fun j => (f j : ℂ)) v t i = ch (f i) t * v i := by
  rw [evolve,propagator,←diagonal_smul,Matrix.exp_diagonal,Pi.exp_def,mulVec_diagonal,
    ← Complex.exp_eq_exp_ℂ,Pi.smul_apply,smul_eq_mul,ch]
  congr 2
  ring

def signZ (i : Fin 2) : ℝ := if i = 0 then 1 else -1

lemma zz_example (v : Fin 2 → ℂ) (t : ℝ) :
    evolve (σz ⊗ₖ σz) (pairState ![1,0] v) t = pairState ![1,0] (evolve σz v t) := by
  have a : σz ⊗ₖ σz = diagonal fun p : QubitPair => ((signZ p.1 * signZ p.2 : ℝ) : ℂ) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [σz,signZ,kroneckerMap_apply]
  have b : σz = diagonal fun i => (signZ i : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σz,signZ]
  rw [a,b]
  funext ⟨i,j⟩
  rw [diagonal_wave,pairState,pairState,diagonal_wave]
  fin_cases i <;> simp [signZ]

def spinField (J B : ℝ) : SO4.M2 := (B:ℂ) • σz + (J:ℂ) • 1
lemma spin_wave (J B : ℝ) (v : Fin 2 → ℂ) (t : ℝ) (i : Fin 2) :
    evolve (spinField J B) v t i = ch (J + B * signZ i) t * v i := by
  have d : spinField J B = diagonal fun j => ((J + B * signZ j : ℝ) : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinField,signZ,σz,one_apply] <;> ring
  rw [d,diagonal_wave]
end Heisenberg
end ProductTrajectory
end
