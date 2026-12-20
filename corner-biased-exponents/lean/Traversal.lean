import Incidence
open Finset MeasureTheory
noncomputable section
namespace Corner
lemma mean_start (p q : Bias) (b : Bool) (d H a c : ℤ) :
    stepMean p q b d H a c 0 = 2 * (law p q).real (single b d H a c) := by
  by_cases v : a+1 < c
  · have k (j : ℤ) (hj : j ∈ Ioc a c) : atStep b d H a c 0 j =
        if j=a+1 ∨ j=c then single b d H a c else ∅ := by
      ext w
      obtain ⟨l,r⟩ := mem_Ioc.mp hj
      by_cases t : w ∈ single b d H a c
      · have e : walk w d b c = walk w d b a := t.2.1
        have f := t.2.2.1
        simp only [atStep,Set.mem_inter_iff,t,true_and,Set.mem_ofPred_eq,low]
        split
        next g =>
          refine iff_of_true ?_ t
          rcases g with rfl|rfl
          · rw [add_sub_cancel_right]; have := f _ l v; omega
          · have := f (j-1) (by omega) (by omega); omega
        next g =>
          have := f j l (by omega)
          have := f (j-1) (by omega) (by omega)
          exact iff_of_false (by omega) (Set.notMem_empty _)
      · split <;> simp [atStep,t]
    have g (j : ℤ) (hj : j ∈ Ioc a c) : (law p q).real (atStep b d H a c 0 j) =
        (if j=a+1 then (law p q).real (single b d H a c) else 0) +
        (if j=c then (law p q).real (single b d H a c) else 0) := by
      rw [k j hj]; split_ifs <;> first | omega | simp
    rw [stepMean,sum_congr rfl g,sum_add_distrib,two_mul]
    simp [le_of_lt v,show a < c by omega]
  · have s : single b d H a c = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ h => v h.1
    simp [stepMean,atStep,s]
lemma Mesh.traverse_add {p : ℝ} (hp : 0 < p ∧ p < 1) (h i : ℕ) :
    traverse p h i + traverse p h (i+1) = 2 * visit p h (i+1) := by
  have g := flux_pos hp
  have e : upProb p i + upProb p (i+1) = 1 := by
    unfold upProb; split_ifs <;> first | omega | ring
  have f : flux p = 2*upProb p i*(1-upProb p i) := by
    unfold flux upProb; split <;> ring
  have a := (resistance_diff p i).1
  have t := (resistance_diff p (i+1)).1
  simp only [traverse,visit,Nat.cast_succ]
  rw [show resistance p i = resistance p (i+1)-2*(1-upProb p i) by linarith,
    show resistance p ((i:ℤ)+1+1)=resistance p (i+1)+2*(1-upProb p (i+1)) by linarith,
    show upProb p (i+1) = 1-upProb p i by linarith]
  field_simp
  rw [f]
  ring
theorem step_mean_sum (p q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1)
    {H i : ℕ} (hu : i < H) :
    HasSum (fun c => stepMean p q b d H a c i)
      (excursionMass (effective p q b d a) H * Mesh.traverse (effective p q b d a) H i) := by
  induction i with
  | zero =>
    have g := single_sum p q b a hd (by omega : 0 < (H:ℤ))
    simpa [mean_start,Mesh.traverse,mul_comm] using g.mul_left 2
  | succ i ih =>
    have e := visit_mean_sum p q b a hd (show 0 < i+1 by omega) hu.le
    have z := (e.mul_left 2).sub (ih (by omega))
    have f := Mesh.traverse_add (effective_ok p q b d a) H i
    rw [show 2*(excursionMass (effective p q b d a) H * Mesh.visit (effective p q b d a) H (i+1)) -
        excursionMass (effective p q b d a) H * Mesh.traverse (effective p q b d a) H i =
        excursionMass (effective p q b d a) H * Mesh.traverse (effective p q b d a) H (i+1)
        by linear_combination -excursionMass (effective p q b d a) H*f] at z
    refine z.congr_fun ?_
    intro c
    have r := mean_incidence p q b hd H a c ((i:ℤ)+1) (by omega)
    rw [add_sub_cancel_right] at r
    rw [Nat.cast_succ]; linarith
#print axioms step_mean_sum
end Corner
