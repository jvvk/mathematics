import VisitFormula
open MeasureTheory Set
open scoped Function
namespace Corner
lemma joint_sum {α β : Type} {F : α × β → ℝ} {g : α → ℝ} {a : ℝ}
    (p : 0 ≤ F) (r : ∀ i, HasSum (fun j => F (i,j)) (g i)) (h : HasSum g a) :
    HasSum F a := by
  have t : (fun i => ∑' j, F (i,j)) = g := funext fun i => (r i).tsum_eq
  have s := (summable_prod_of_nonneg p).mpr ⟨fun i => (r i).summable,by rw [t]; exact h.summable⟩
  have e := s.tsum_prod
  rw [show ∑' i, ∑' j, F (i,j) = a by change ∑' i, (fun i => ∑' j, F (i,j)) i = a;
                                       rw [t]; exact h.tsum_eq] at e
  exact e ▸ s.hasSum
lemma swap_sum {α β : Type} {F : α → β → ℝ} {g : α → ℝ} {h : β → ℝ} {a : ℝ}
    (p : ∀ i j, 0 ≤ F i j) (r : ∀ i, HasSum (F i) (g i)) (s : ∀ j, HasSum (fun i => F i j) (h j))
    (t : HasSum g a) : HasSum h a := by
  have z : HasSum (Function.uncurry F) a := joint_sum (fun x => p x.1 x.2) r t
  have k : HasSum (fun x : β × α => F x.2 x.1) a :=
    (Equiv.prodComm β α).hasSum_iff.mpr z
  exact k.prod_fiberwise s
lemma event_sum {ι : Type} [Countable ι] (p q : Bias) {E : ι → Set Pattern}
    (m : ∀ i, MeasurableSet (E i)) (dis : Pairwise (Disjoint on E)) :
    HasSum (fun i => (law p q).real (E i)) ((law p q).real (⋃ i,E i)) := by
  have t := measure_iUnion (μ:=law p q) dis m
  have s := ENNReal.hasSum_toReal (ne_of_eq_of_ne t.symm (measure_ne_top _ _))
  rw [←ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _),←t] at s
  exact s
lemma Exc.finish {X : ℤ → ℤ} {a c d h k : ℤ}
    (p : Exc X a c h) (q : Exc X a d k) : c=d := by
  have u := p.1
  have v := q.1
  rcases lt_trichotomy c d with r|r|r
  · exact ((q.2.2.1 c (by omega) r).1.ne p.2.1.symm).elim
  · exact r
  · exact ((p.2.2.1 d (by omega) r).1.ne q.2.1.symm).elim
end Corner
