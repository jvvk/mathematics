import CutData
open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
variable {f : Cut} {w v : Pattern} {b l : Bool} {n m : ℕ} {o : Option Site}
lemma extend (k : w ∈ f.ticket b l n o) (a : n ≤ m) (r : n%2=m%2)
    (pos : ∀ x, o=some x → chosen l (view b x).2 f.y)
    (g : EqOn w v (fixedLines b l f.y))
    (j : v ∈ leg b l f.d f.H (f.tip l m) f.y) : v ∈ f.ticket b l m o := by
  obtain ⟨p,e,_,s,t,seen⟩ := k
  have d := p.2.2.2 (!b)
  simp only [Peak,start,stop,Bool.not_eq_self,ite_false] at e d
  have x : if l then f.y < f.tip l m else f.tip l m < f.y := by
    unfold low high tip at e; unfold tip
    cases l <;> simp only [Bool.false_eq_true,ite_false,ite_true] at e ⊢ <;> omega
  obtain ⟨u,z⟩ := join_leg e.1 e.2.1 d e.2.2 g j x
  have q : Pair v f.d (f.start b l m) (f.stop b l m) f.H := by
    refine ⟨p.1,?_,p.2.2.1,?_⟩
    · have c := p.2.1
      cases b <;> cases l <;> simp [compatible,start,low,tip] at c ⊢ <;> omega
    intro i
    by_cases h : i=b
    · subst i
      have c := p.2.2.2 b
      have eq := walk_band (w:=w) (v:=v) (b:=b) (fun _ h => g (Or.inl h)) f.d
      simpa [eq,start,stop] using c
    · have hi : i=(!b) := by cases b <;> cases i <;> first | rfl | contradiction
      simpa [hi,start,stop] using u
  have y : Peak v f.d (f.start b l m) (f.stop b l m) f.H (!b) f.y := by
    simp only [Peak,start,stop,Bool.not_eq_self,ite_false]
    refine ⟨?_,?_,z⟩ <;> cases l <;> simp only [low,high,ite_true,Bool.false_eq_true,ite_false]
      at e x ⊢ <;> tauto
  obtain ⟨t',s'⟩ := q.exists_spanning
  refine ⟨q,y,j,t',s',?_⟩
  intro i hi
  exact p.fixed_mem t q s' (by simpa [Peak,start,stop] using e) y (by simp [start])
    (by simp [stop]) g (seen i hi) (pos i hi)
#print axioms extend
end Corner.Duration.Cut

