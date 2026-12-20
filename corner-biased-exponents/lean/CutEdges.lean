import PassageBounds
namespace Corner
variable {w v : Pattern} {d h y : ℤ} {a c A C : Bounds}
  {s t : Finset Site} {o : Site} {b : Bool}
lemma Pair.span_point (p : Pair w d a c h) (m : Spans w a c s) (x : o ∈ s) :
    OnContour w d a c h o := by
  obtain ⟨⟨z,l⟩,f,rfl,rfl⟩ := m
  have k := l.change_base x
  obtain ⟨rfl,rfl⟩ := p.unique (k.pair f)
  exact ⟨f.inside _ x,k.threshold_eq f⟩
lemma Pair.cut_marks (p : Pair w d a c h) (m : Spans w a c s)
    (e : Peak w d a c h (!b) y) :
    view b (a b+1,y) ∈ s ∧ view b (c b,y) ∈ s := by
  obtain ⟨⟨z,l⟩,f,rfl,rfl⟩ := m
  have k := p.span_point (s:=s) ⟨⟨z,l⟩,f,rfl,rfl⟩ ((l.mem _).mpr (self _ _))
  exact (p.flanks l f k b e e.1 e.2.1).2.2
lemma cut_edge {x z : Site} (u : (view b x).2 ≤ y) (r : y < (view b z).2)
    (m : edge w x z) :
    (view b x).2 = y ∧ z=across w b x ∧ partner (w (b,(view b x).1)) y = y+1 := by
  have e : z=across w b x := by
    cases b <;> rcases m with rfl|rfl <;>
      simp only [view,across,vertical,horizontal,ite_true,Bool.false_eq_true,ite_false,
        Prod.snd_swap] at * <;> first | rfl | omega
  rw [e,view_across] at r
  simp only at r
  refine ⟨?_,e,?_⟩
  · unfold partner at r; split at r <;> omega
  · have i : (view b x).2 = y := by unfold partner at r; split at r <;> omega
    rw [i] at r
    unfold partner at r ⊢; split at r <;> split <;> first | omega | contradiction
theorem Pair.transfer_crossing (p : Pair w d a c h) (m : Spans w a c s)
    (q : Pair v d A C h) (n : Spans v A C t)
    (e : Peak w d a c h (!b) y) (g : Peak v d A C h (!b) y)
    (l : a b = A b) (r : c b = C b) (same : ∀ i, w (b,i) = v (b,i))
    {x z : Site} (k : x ∈ s) (u : (view b x).2 ≤ y) (j : y < (view b z).2)
    (f : edge w x z) : x ∈ t ∧ z ∈ t := by
  obtain ⟨a1,a2,a3⟩ := cut_edge u j f
  have cnt := p.span_point m k
  have i := cnt.1 b
  have eq : view b ((view b x).1,y) = x := by rw [←a1,Prod.mk.eta,view_view]
  have w1 := (p.crossing b (x:=(view b x).1) e i.1 i.2).mp ⟨a3,by rw [eq]; exact cnt.2⟩
  have w2 := q.cut_marks n g
  have xt : x ∈ t := by
    rw [←l,←r] at w2
    exact eq ▸ (show view b ((view b x).1,y) ∈ t by
      rcases w1 with h|h <;> rw [h]; exact w2.1; exact w2.2)
  have c1 : across w b x = across v b x := by
    apply_fun view b using Function.LeftInverse.injective (view_view b)
    rw [view_across,view_across,same]
  obtain ⟨_,j⟩ := n.1
  exact ⟨xt,j.hc _ xt _ (by rw [a2,c1]; exact across_edge ..)⟩
#print axioms Pair.transfer_crossing
end Corner

