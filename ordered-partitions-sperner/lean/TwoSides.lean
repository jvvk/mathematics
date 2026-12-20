import Runs
import OuterCuts
import Diagonal
open Finset
noncomputable section
namespace OrderedCuts
set_option maxHeartbeats 1600000
variable {ι : Type*} [LinearOrder ι]
def rate (U : Finset ι) (u : ι) : ℝ := r (leftN U u) (rightN U u)
variable {U T : Finset ι} {j u : ι}

lemma rate_anti (U V : Finset ι) (j : ι) (h : U ⊆ V) : rate V j ≤ rate U j := by
  unfold rate
  apply (rmono (left_mono h j) _).trans
  rw [rsym,rsym (leftN U j)]
  exact rmono (right_mono h j) _

lemma rate_dual (U : Finset ι) (u : ι) : rate (ι:=ιᵒᵈ) U u = rate U u := by
  exact (congrArg₂ r (dual_left U u) (dual_right U u)).trans (rsym _ _)

lemma far_left (lt : j < u) (h : ¬adjacent U j u) : rate (insert u U) j = rate U j := by
  unfold rate
  rw [before_fixed U lt,after_fixed lt h]

lemma far_right (lt : u < j) (h : ¬adjacent U u j) : rate (insert u U) j = rate U j := by
  have k : ¬adjacent (ι:=ιᵒᵈ) U j u := fun a => h fun z uz zj => a z zj uz
  exact (rate_dual _ _).symm.trans ((far_left (ι:=ιᵒᵈ) (U:=U) (u:=u) (j:=j) lt k).trans (rate_dual _ _))

lemma near_left (hu : u ∉ U) (hj : j ∉ U) (lt : j < u) (h : adjacent U j u) :
    rate U j = r (leftN U u) (leftN U j) ∧
    rate (insert u U) j = r (leftN U u + rightN U u) (leftN U j) := by
  unfold rate
  rw [before_fixed U lt,after_merge hu lt h,adjacent_len hj hu lt h]
  exact ⟨rsym ..,rsym ..⟩

lemma near_right (hu : u ∉ U) (hj : j ∉ U) (lt : u < j) (h : adjacent U u j) :
    rate U j = r (rightN U u) (rightN U j) ∧
    rate (insert u U) j = r (rightN U u + leftN U u) (rightN U j) := by
  obtain ⟨a,b⟩ := near_left (ι:=ιᵒᵈ) (U:=U) (j:=j) (u:=u) hu hj lt (fun z zj uz => h z uz zj)
  exact ⟨(rate_dual U j).symm.trans (a.trans (congrArg₂ r (dual_left U u) (dual_left U j))),
    (rate_dual (insert u U) j).symm.trans (b.trans
      (congrArg₂ r (congrArg₂ (·+·) (dual_left U u) (dual_right U u)) (dual_left U j)))⟩

variable [Fintype ι]
lemma sum_left {g : ι → ℝ} {G : ℕ → ℝ} (_hu : u ∉ U)
    (zero : ∀ j ∉ U, j < u → ¬adjacent U j u → g j = 0)
    (eq : ∀ j ∉ U, j < u → adjacent U j u → g j = G (leftN U j))
    (hp : 0 ≤ G 1) :
    ∃ d, 1 ≤ d ∧ d ≤ U.card+2 ∧
      ∑ j ∈ ((insert u U)ᶜ).filter (· < u), g j ≤ G d := by
  by_cases y : ∃ j ∉ U, j < u ∧ adjacent U j u
  · obtain ⟨j,hj,lt,h⟩ := y
    refine ⟨leftN U j,left_pos ..,by have := runs_le U j; omega,?_⟩
    have k : j ∈ ((insert u U)ᶜ).filter (· < u) := by simp [hj,lt.ne,lt]
    rw [sum_eq_single_of_mem j k,eq j hj lt h]
    intro i hi nij
    obtain ⟨nx,ix⟩ := mem_filter.mp hi
    have ni : i ∉ U := fun e => mem_compl.mp nx (mem_insert_of_mem e)
    apply zero i ni ix
    intro hy
    exact (lt_or_gt_of_ne nij).elim (fun t => hj (hy j t lt)) (fun t => ni (h i t ix))
  · refine ⟨1,le_rfl,by omega,?_⟩
    rw [sum_eq_zero]
    · exact hp
    intro i hi
    obtain ⟨nx,ix⟩ := mem_filter.mp hi
    have ni : i ∉ U := fun e => mem_compl.mp nx (mem_insert_of_mem e)
    exact zero i ni ix (fun h => y ⟨i,ni,ix,h⟩)

lemma side_sums (hu : u ∉ U) {g : ι → ℝ} {G H : ℕ → ℝ} (gp : 0 ≤ G 1) (hp : 0 ≤ H 1)
    (z : ∀ j ∉ U, j < u → ¬adjacent U j u → g j = 0)
    (z' : ∀ j ∉ U, u < j → ¬adjacent U u j → g j = 0)
    (e : ∀ j ∉ U, j < u → adjacent U j u → g j = G (leftN U j))
    (e' : ∀ j ∉ U, u < j → adjacent U u j → g j = H (rightN U j)) :
    ∃ d f, 1 ≤ d ∧ d ≤ U.card+2 ∧ 1 ≤ f ∧ f ≤ U.card+2 ∧
        ∑ j ∈ (insert u U)ᶜ, g j ≤ G d + H f := by
  obtain ⟨d,d1,d2,h1⟩ := sum_left hu z e gp
  have h2 : ∃ f, 1 ≤ f ∧ f ≤ U.card+2 ∧
      ∑ j ∈ ((insert u U)ᶜ).filter (u < ·), g j ≤ H f := by
    apply sum_left (ι:=ιᵒᵈ) (U:=U) (u:=u) (g:=g) (G:=H) hu _ _ hp
    · exact fun j hj t h => z' j hj t (fun a => h fun i ij ui => a i ui ij)
    · exact fun j hj t h => (e' j hj t (fun i ui ij => h i ij ui)).trans (congrArg H (dual_left U j).symm)
  obtain ⟨f,f1,f2,hf⟩ := h2
  refine ⟨d,f,d1,d2,f1,f2,?_⟩
  refine le_trans ?_ (add_le_add h1 hf)
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have ne : j ≠ u := fun a => mem_compl.mp hj (a.symm ▸ mem_insert_self ..)
  rcases lt_or_gt_of_ne ne with k|k <;> simp [k,k.not_gt]

end OrderedCuts
