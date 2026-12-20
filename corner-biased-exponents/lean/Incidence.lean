import VisitTimes
open Finset MeasureTheory
noncomputable section
namespace Corner
def atStep (b : Bool) (d H a c i j : ℤ) := single b d H a c ∩
  {w : Pattern | low w d b j - walk w d b a = i}
def stepMean (p q : Bias) (b : Bool) (d H a c i : ℤ) :=
  ∑ j ∈ Ioc a c, (law p q).real (atStep b d H a c i j)
lemma atStep_meas (b : Bool) (d H a c i j : ℤ) : MeasurableSet (atStep b d H a c i j) :=
  (fixed_exc_meas ..).inter (measurableSet_eq_fun
    (((walk_meas b d j).min (walk_meas b d (j-1))).sub (walk_meas b d a)) measurable_const)
lemma visit_outside (b : Bool) (d H a c i j : ℤ) (h : j ≤ a ∨ c ≤ j) :
    atVisit b d H a c i j = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro w ⟨_,l,u,_⟩; omega
lemma step_incidence (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1)
    (H a c i j : ℤ) (hi : 0 < i) (l : a < j) (u : j ≤ c) :
    (law p q).real (atStep b d H a c (i-1) j) + (law p q).real (atStep b d H a c i j) =
    (law p q).real (atVisit b d H a c i (j-1)) + (law p q).real (atVisit b d H a c i j) := by
  have ds : Disjoint (atStep b d H a c (i-1) j) (atStep b d H a c i j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨_,v⟩ ⟨_,z⟩
    change low w d b j - walk w d b a = i-1 at v
    change low w d b j - walk w d b a = i at z
    omega
  have dv : Disjoint (atVisit b d H a c i (j-1)) (atVisit b d H a c i j) := by
    apply Set.disjoint_left.mpr
    rintro w ⟨_,_,_,v⟩ ⟨_,_,_,z⟩
    have := walk_step hd w b j; omega
  rw [←measureReal_union ds (atStep_meas ..),←measureReal_union dv (atVisit_meas ..)]
  congr 1
  ext w
  by_cases he : w ∈ single b d H a c
  · have e : walk w d b c = walk w d b a := he.2.1
    have f : j=c → walk w d b j = walk w d b a := by rintro rfl; exact e
    have g : j-1=a → walk w d b (j-1) = walk w d b a := by intro h; rw [h]
    have := walk_step hd w b j
    simp only [atStep,atVisit,he,low,Set.mem_union,Set.mem_inter_iff,Set.mem_ofPred_eq,true_and]
    omega
  · simp [atStep,atVisit,he]
lemma mean_incidence (p q : Bias) (b : Bool) {d : ℤ} (hd : d=1 ∨ d= -1)
    (H a c i : ℤ) (hi : 0 < i) :
    stepMean p q b d H a c (i-1) + stepMean p q b d H a c i =
    2*visitMean p q b d H a c i := by
  let f := fun j => (law p q).real (atVisit b d H a c i j)
  have A : ∑ j ∈ Ioc a c, f j = ∑ j ∈ Ioo a c,f j := by
    symm
    apply sum_subset (fun _ hj => mem_Ioc.mpr ⟨(mem_Ioo.mp hj).1,(mem_Ioo.mp hj).2.le⟩)
    intro j hj h
    simp only [mem_Ioc,mem_Ioo] at hj h
    simp [f,visit_outside b d H a c i j (by omega)]
  have B : ∑ j ∈ Ioc a c, f (j-1) = ∑ j ∈ Ioo a c,f j := by
    trans ∑ j ∈ Ico a c, f j
    · apply sum_bij' (fun j _ => j-1) (fun j _ => j+1)
      all_goals simp only [mem_Ico,mem_Ioc]; intros; first | trivial | omega
    symm
    apply sum_subset (fun _ hj => mem_Ico.mpr ⟨(mem_Ioo.mp hj).1.le,(mem_Ioo.mp hj).2⟩)
    intro j hj h
    simp only [mem_Ico,mem_Ioo] at hj h
    simp [f,visit_outside b d H a c i j (by omega)]
  unfold stepMean visitMean
  rw [←sum_add_distrib]
  trans ∑ j ∈ Ioc a c, (f (j-1)+f j)
  · exact sum_congr rfl fun j hj => step_incidence p q b hd H a c i j hi (mem_Ioc.mp hj).1 (mem_Ioc.mp hj).2
  · rw [sum_add_distrib,B,A,two_mul]
#print axioms mean_incidence
end Corner
