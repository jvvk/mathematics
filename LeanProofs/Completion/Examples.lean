import LeanProofs.Completion.Diagonal

noncomputable section
namespace ProductTrajectory
open Complex Matrix
open scoped Kronecker
namespace Heisenberg
def coupling (J B : ℝ) := (J:ℂ) • exchange + (B:ℂ) • fieldTerm
lemma herm_coupling (J B : ℝ) : (coupling J B).IsHermitian :=
  (herm_exchange.smul (k:=(J:ℂ)) (by simp [IsSelfAdjoint])).add
    (herm_field.smul (k:=(B:ℂ)) (by simp [IsSelfAdjoint]))

lemma exchange_sym (w : QubitPair → ℂ) (hw : w (1,0) = w (0,1)) :
    exchange *ᵥ w = w := by
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [exchange,σx,σy,σz,mulVec,dotProduct,Fintype.sum_prod_type,
      Fin.sum_univ_two,kroneckerMap_apply,hw] <;> ring

def sector (a : Fin 2 → ℂ) (r : ℝ) (p : QubitPair) : ℂ :=
  if signZ p.1 + signZ p.2 = r then a p.1 * a p.2 else 0
lemma sector_eigen (a : Fin 2 → ℂ) (J B r : ℝ) :
    coupling J B *ᵥ sector a r = ((J + B*r:ℝ):ℂ) • sector a r := by
  have e := exchange_sym (sector a r) (by simp [sector,add_comm,mul_comm])
  have d : fieldTerm = diagonal fun p : QubitPair => ((signZ p.1 + signZ p.2:ℝ):ℂ) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [fieldTerm,localSum,σz,signZ,one_apply,kroneckerMap_apply]
  rw [coupling,add_mulVec,smul_mulVec,smul_mulVec,e,d]
  funext p
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec_diagonal,sector]
  split
  · next h => rw [h]; push_cast; ring
  · simp

theorem exchange_example (a : Fin 2 → ℂ) (J B t : ℝ) :
    evolve (coupling J B) (pairState a a) t =
      pairState (evolve (spinField J B) a t) (evolve ((B:ℂ) • σz) a t) := by
  have s : pairState a a = sector a 2 + sector a 0 + sector a (-2) := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> norm_num [sector,pairState,signZ]
  have l (x y : QubitPair → ℂ) : evolve (coupling J B) (x+y) t =
      evolve (coupling J B) x t + evolve (coupling J B) y t := mulVec_add _ _ _
  have m (r : ℝ) := evolve_eigen (herm_coupling J B) (s:=J+B*r) (sector_eigen a J B r) t
  rw [s,l,l,m,m,m,show (B:ℂ) • σz = spinField 0 B by simp [spinField]]
  funext ⟨i,j⟩
  rw [pairState,spin_wave,spin_wave,mul_mul_mul_comm,ch_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [sector,signZ,Pi.smul_apply] <;> ring_nf <;> simp
end Heisenberg
end ProductTrajectory
end
