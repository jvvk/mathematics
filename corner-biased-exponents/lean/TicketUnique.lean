import AdmissibleCut
open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
variable {f g : Cut} {o : Mark} {b l : Bool} {n h : ℕ} {w : Pattern}
lemma ticket_unique (a : f.valid o b l n h) (c : g.valid o b l n h)
    (u : w ∈ f.ticket b l n (root o)) (v : w ∈ g.ticket b l n (root o)) : f=g := by
  obtain ⟨p,e,k,s⟩ := u
  obtain ⟨q,j,t,r⟩ := v
  obtain ⟨A,C,d,H⟩ := mark_unique p q ⟨a.2.2.1,s⟩ ⟨c.2.2.1,r⟩
  have ha : f.a=g.a := by simpa [start] using congrFun A b
  have hc : f.c=g.c := by simpa [stop] using congrFun C b
  have hz : f.z=g.z := by
    cases l
    · simpa [stop,high] using congrFun C (!b)
    · simpa [start,low] using congrFun A (!b)
  have ht : f.tip l n=g.tip l n := by unfold tip; rw [hz]
  have h0 : f.H=g.H := by omega
  rw [d,h0,ht] at k
  have hy : f.y=g.y := by
    simp only [Peak,start,stop,Bool.not_eq_self,ite_false] at e j
    rw [ht,hz,d,h0] at e
    cases l
    · simp only [leg,low,high,ite_false,Bool.false_eq_true] at e j k t
      have := first_unique q.2.2.1 k t
      omega
    · simp only [leg,low,high,ite_true] at e j k t
      have z (x : ℤ) : walk w (-g.d) (!b) x = -walk w g.d (!b) x := by simp [walk]
      rcases lt_trichotomy f.y g.y with h|h|h
      · have m := k.2 g.y h (by omega)
        rw [z,z] at m; omega
      · exact h
      · have m := t.2 f.y h (by omega)
        rw [z,z] at m; omega
  cases f; cases g
  simp only at d h0 ha hc hz hy; congr
#print axioms ticket_unique
end Corner.Duration.Cut

