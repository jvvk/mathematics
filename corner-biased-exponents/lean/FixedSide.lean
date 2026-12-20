import CutEdges
open Set
namespace Corner
def chosen (left : Bool) (x y : ℤ) : Prop := if left then x ≤ y else y < x
def fixedLines (b left : Bool) (y : ℤ) :=
  {i : Line | i.1=b ∨ chosen left i.2 y}
variable {w v : Pattern} {d h y : ℤ} {a c A C : Bounds}
  {s t : Finset Site} {o : Site} {b left : Bool}
theorem Pair.fixed_mem (p : Pair w d a c h) (m : Spans w a c s)
    (q : Pair v d A C h) (n : Spans v A C t)
    (e : Peak w d a c h (!b) y) (g : Peak v d A C h (!b) y)
    (l : a b = A b) (r : c b = C b) (same : EqOn w v (fixedLines b left y))
    (k : o ∈ s) (u : chosen left (view b o).2 y) : o ∈ t := by
  obtain ⟨_,L⟩ := m.1
  obtain ⟨_,R⟩ := n.1
  have z := (p.cut_marks m e).1
  have z' := (q.cut_marks n g).1
  rw [←l] at z'
  have ax (i : ℤ) : w (b,i) = v (b,i) := same (Or.inl rfl)
  have local_edge (x : Site) (h : chosen left (view b x).2 y) (j : Site) :
      edge w x j ↔ edge v x j := by
    have s1 : w (!b,(view b x).2) = v (!b,(view b x).2) := same (Or.inr h)
    cases b <;> simp only [edge,vertical,horizontal,view,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,Prod.snd_swap] at s1 ax ⊢ <;>
      rw [ax,s1]
  have D := L.change_base z
  obtain ⟨j,jr⟩ := (D.mem _).mp k
  clear k
  induction j generalizing o with
  | zero => change o = _ at jr; rwa [jr]
  | succ j ih =>
    rcases jr with v1|⟨x,hx,f⟩
    · exact ih u v1
    by_cases s1 : chosen left (view b x).2 y
    · exact R.hc x (ih s1 hx) o ((local_edge x s1 o).mp f)
    have a1 := (D.mem x).mpr ⟨j,hx⟩
    cases left <;> simp only [chosen,Bool.false_eq_true,ite_true,ite_false,not_lt,not_le] at u s1
    · exact (p.transfer_crossing m q n e g l r ax a1 s1 u f).2
    · exact (p.transfer_crossing m q n e g l r ax (D.hc _ a1 _ f) u s1 (edge_symm w f)).1
#print axioms Pair.fixed_mem
end Corner

