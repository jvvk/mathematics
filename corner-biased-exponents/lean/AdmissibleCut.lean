import LastPeak
open Set MeasureTheory
noncomputable section
namespace Corner.Duration.Cut
def valid (f : Cut) (o : Mark) (b l : Bool) (n h : ℕ) : Prop :=
  f.H=h ∧ f.c-f.a-1 ≤ n ∧ tag o (f.start b l n) ∧
  (∀ x, root o=some x → chosen l (view b x).2 f.y) ∧ (l=false → o=none)
lemma valid.later {f : Cut} {o : Mark} {b l : Bool} {n h : ℕ} (g : f.valid o b l n h)
    {m : ℕ} (e : n ≤ m) : f.valid o b l m h := by
  refine ⟨g.1,by have := g.2.1; omega,?_,g.2.2.2⟩
  intro x r
  have := g.2.2.2.2
  cases l
  · simp [r] at this
  · have u := g.2.2.1 x r
    exact u
lemma diam_eq {f : Cut} {o : Mark} {b l : Bool} {n h : ℕ} (g : f.valid o b l n h) :
    diam (f.start b l n) (f.stop b l n)=n := by
  have := g.2.1
  cases b <;> cases l <;> simp [diam,start,stop,low,high,tip] <;> omega
lemma covered {o : Mark} {n h : ℕ} {w : Pattern} (k : w ∈ record o n h) :
    ∃ (b l : Bool) (f : Cut), f.valid o b l n h ∧ w ∈ f.ticket b l n (root o) := by
  obtain ⟨d,a,c,p,g,rfl⟩ := k
  obtain ⟨b,t,r⟩ : ∃ b, c (!b)-a (!b)=↑(diam a c)+1 ∧ c b-a b-1 ≤ diam a c := by
    have := (p.2.2.2 true).1
    have := (p.2.2.2 false).1
    by_cases e : c true-a true ≤ c false-a false
    · exact ⟨true,by simp only [Bool.not_true,diam]; omega,by unfold diam; omega⟩
    · exact ⟨false,by simp only [Bool.not_false,diam]; omega,by unfold diam; omega⟩
  obtain ⟨l,y,u,v,e,m,j,k⟩ := free_peak p.2.2.1 (p.2.2.2 (!b)) o
  let f : Cut := ⟨d,h,a b,c b,if l then a (!b) else c (!b),y⟩
  have d1 : f.tip l (diam a c) = if l then c (!b) else a (!b) := by
    cases l <;> simp [tip,f] <;> omega
  have d2 : f.start b l (diam a c)=a := by
    funext i; unfold start; rw [d1]
    cases i <;> cases b <;> cases l <;> rfl
  have d3 : f.stop b l (diam a c)=c := by
    funext i; unfold stop; rw [d1]
    cases i <;> cases b <;> cases l <;> rfl
  refine ⟨b,l,f,?_,?_⟩
  · rw [valid,d2]; exact ⟨rfl,r,g.1,j,k⟩
  · simp only [ticket,mem_ofPred_eq,d1,d2,d3]
    exact ⟨p,⟨u,v,e⟩,m,g.2⟩
#print axioms covered
end Corner.Duration.Cut

