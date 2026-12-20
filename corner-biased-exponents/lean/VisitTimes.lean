import Tonelli
open Set MeasureTheory
open scoped Function
noncomputable section
namespace Corner
def single (b : Bool) (d H a c : ℤ) := {w : Pattern | Exc (walk w d b) a c H}
def atVisit (b : Bool) (d H a c i j : ℤ) := single b d H a c ∩
  {w : Pattern | a < j ∧ j < c ∧ walk w d b j - walk w d b a = i}
def visitCount (w : Pattern) (b : Bool) (d a c i : ℤ) :=
  ((Finset.Ioo a c).filter (fun j => walk w d b j - walk w d b a = i)).card
def visitMean (p q : Bias) (b : Bool) (d H a c i : ℤ) :=
  ∑ j ∈ Finset.Ioo a c, (law p q).real (atVisit b d H a c i j)
lemma single_sum (p q : Bias) (b : Bool) (a : ℤ) {d H : ℤ} (hd : d=1 ∨ d= -1) (hh : 0 < H) :
    HasSum (fun c => (law p q).real (single b d H a c))
      (excursionMass (effective p q b d a) H) := by
  have e : (⋃ c, single b d H a c) = excursionEvent b d H a := by
    ext; simp [single,excursionEvent]
  rw [←excursion_probability p q hd hh b a,←e]
  exact event_sum p q (fun _ => fixed_exc_meas ..) (fun _ _ z =>
    Set.disjoint_left.mpr fun _ x y => z (Exc.finish x y))
lemma atVisit_meas (b : Bool) (d H a c i j : ℤ) : MeasurableSet (atVisit b d H a c i j) := by
  simp only [atVisit,single,ofPred_and]
  exact (fixed_exc_meas ..).inter ((MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (measurableSet_eq_fun ((walk_meas b d j).sub (walk_meas b d a)) measurable_const)))
lemma visit_over_time (p q : Bias) (b : Bool) (d H a c i : ℤ) :
    HasSum (fun j => (law p q).real (atVisit b d H a c i j)) (visitMean p q b d H a c i) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have e : atVisit b d H a c i j = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ h => hj (Finset.mem_Ioo.mpr ⟨h.2.1,h.2.2.1⟩)
  simp [e]
lemma visit_over_end (p q : Bias) (b : Bool) (d H a i j : ℤ) :
    HasSum (fun c => (law p q).real (atVisit b d H a c i j))
      (if a < j then (law p q).real (mark b d H a j i) else 0) := by
  have k := event_sum p q (E:=fun c => atVisit b d H a c i j) (fun _ => atVisit_meas ..)
    (fun _ _ z => Set.disjoint_left.mpr fun _ x y => z (Exc.finish x.1 y.1))
  split
  next e =>
    have u : (⋃ c, atVisit b d H a c i j) = mark b d H a j i := by
      ext w
      rw [mem_iUnion]
      exact ⟨fun ⟨c,r,_,s,t⟩ => ⟨t,c,s,r⟩,fun ⟨t,c,s,r⟩ => ⟨c,r,e,s,t⟩⟩
    rw [u] at k; exact k
  next e =>
    have u : (⋃ c, atVisit b d H a c i j) = ∅ := by ext w; simp [atVisit,e]
    simpa only [u,measureReal_empty] using k
theorem visit_mean_sum (p q : Bias) (b : Bool) (a : ℤ) {d : ℤ} (hd : d=1 ∨ d= -1) {H i : ℕ}
    (hi : 0 < i) (hu : i ≤ H) :
    HasSum (fun c => visitMean p q b d H a c i)
      (excursionMass (effective p q b d a) H * Mesh.visit (effective p q b d a) H i) := by
  refine swap_sum (F:=fun j c => (law p q).real (atVisit b d H a c i j))
    (fun _ _ => measureReal_nonneg) (visit_over_end p q b d H a i)
    (fun c => visit_over_time p q b d H a c i) ?_
  have inj : Function.Injective (fun n : ℕ => a+(n:ℤ)) := by intro n m; dsimp; omega
  refine (inj.hasSum_iff ?_).mp ?_
  · intro j hj
    have t : ¬a < j := fun u => hj ⟨(j-a).toNat,by dsimp; omega⟩
    exact ite_eq_right t
  · refine (visit_mass p q b a hd hi hu).congr_fun ?_
    intro n
    simp only [Function.comp_apply]
    split
    · rfl
    next e =>
      have f : mark b d H a (a+n) i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro w hw
        have u := hw.1
        rw [show a+(n:ℤ)=a by omega] at u; omega
      simp [f]
#print axioms visit_mean_sum
end Corner
