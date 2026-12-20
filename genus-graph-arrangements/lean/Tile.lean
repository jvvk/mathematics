import Splice
/- All sixteen restrictions of the four-arc tile. Each proof exhibits
the full boundary update for every surviving crossing. -/
namespace Ribbon
abbrev Pin := Fin 4
def ports : List Pin := [0,1,2,3]
def tile : Word Pin := [(3,2),(1,2),(3,0),(1,3),(2,0),(1,0)]
def intact (k : Pin → Bool) : ℕ :=
  if k 0 && k 1 && k 2 && k 3 then 1 else 0

private theorem tile0000 : Outcome (A := Pin) [] [] [] 0 := by
  have t0 := Trace.start ([] : List Pin)
  exact ⟨.refl _,0,t0,by decide⟩

private theorem tile0001 : Outcome (A := Pin) [3] [] [3] 0 := by
  have t0 := Trace.start ([3] : List Pin)
  exact ⟨.refl _,0,t0,by decide⟩

private theorem tile0010 : Outcome (A := Pin) [2] [] [2] 0 := by
  have t0 := Trace.start ([2] : List Pin)
  exact ⟨.refl _,0,t0,by decide⟩

private theorem tile0011 : Outcome (A := Pin) [2, 3] [(3, 2)] [2, 3] 0 := by
  have t0 := Trace.start ([2, 3] : List Pin)
  have h0 : Trace _ _ ([[3], [2]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 3 2 [] [] [] [] h0
  exact ⟨.refl _,0,t1,by decide⟩

private theorem tile0100 : Outcome (A := Pin) [1] [] [1] 0 := by
  have t0 := Trace.start ([1] : List Pin)
  exact ⟨.refl _,0,t0,by decide⟩

private theorem tile0101 : Outcome (A := Pin) [1, 3] [(1, 3)] [1, 3] 0 := by
  have t0 := Trace.start ([1, 3] : List Pin)
  have h0 : Trace _ _ ([[1], [3]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 1 3 [] [] [] [] h0
  have last := Trace.rotate [3] [1] t1
  exact ⟨.refl _,0,last,by decide⟩

private theorem tile0110 : Outcome (A := Pin) [1, 2] [(1, 2)] [1, 2] 0 := by
  have t0 := Trace.start ([1, 2] : List Pin)
  have h0 : Trace _ _ ([[1], [2]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 1 2 [] [] [] [] h0
  have last := Trace.rotate [2] [1] t1
  exact ⟨.refl _,0,last,by decide⟩

private theorem tile0111 : Outcome (A := Pin) [1, 2, 3] [(3, 2), (1, 2), (1, 3)] [1, 2, 3] 0 := by
  have t0 := Trace.start ([1, 2, 3] : List Pin)
  have h0 : Trace _ _ ([[3], [2], [1]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 3 2 [] [] [] [] h0
  have h1 : Trace _ _ ([[1], [2, 3]] : Faces Pin) := t1.perm (by decide)
  have t2 := Trace.join 1 2 [] [] [] [3] h1
  have h2 : Trace _ _ ([[2, 1, 3]] : Faces Pin) := t2.perm (by decide)
  have u2 := Trace.rotate [2] [1, 3] h2
  have t3 := Trace.cut 1 3 [] [] [2] u2
  have last := Trace.rotate [3] [1, 2] t3
  exact ⟨.refl _,1,last,by decide⟩

private theorem tile1000 : Outcome (A := Pin) [0] [] [0] 0 := by
  have t0 := Trace.start ([0] : List Pin)
  exact ⟨.refl _,0,t0,by decide⟩

private theorem tile1001 : Outcome (A := Pin) [0, 3] [(3, 0)] [0, 3] 0 := by
  have t0 := Trace.start ([0, 3] : List Pin)
  have h0 : Trace _ _ ([[3], [0]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 3 0 [] [] [] [] h0
  exact ⟨.refl _,0,t1,by decide⟩

private theorem tile1010 : Outcome (A := Pin) [0, 2] [(2, 0)] [0, 2] 0 := by
  have t0 := Trace.start ([0, 2] : List Pin)
  have h0 : Trace _ _ ([[2], [0]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 2 0 [] [] [] [] h0
  exact ⟨.refl _,0,t1,by decide⟩

private theorem tile1011 : Outcome (A := Pin) [0, 2, 3] [(3, 2), (3, 0), (2, 0)] [0, 2, 3] 0 := by
  have t0 := Trace.start ([0, 2, 3] : List Pin)
  have h0 : Trace _ _ ([[3], [2], [0]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 3 2 [] [] [] [] h0
  have h1 : Trace _ _ ([[2, 3], [0]] : Faces Pin) := t1.perm (by decide)
  have t2 := Trace.join 3 0 [2] [] [] [] h1
  have h2 : Trace _ _ ([[2, 0, 3]] : Faces Pin) := t2.perm (by decide)
  have u2 := Trace.rotate [] [2, 0, 3] h2
  have t3 := Trace.cut 2 0 [] [] [3] u2
  exact ⟨.refl _,1,t3,by decide⟩

private theorem tile1100 : Outcome (A := Pin) [0, 1] [(1, 0)] [0, 1] 0 := by
  have t0 := Trace.start ([0, 1] : List Pin)
  have h0 : Trace _ _ ([[1], [0]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 1 0 [] [] [] [] h0
  exact ⟨.refl _,0,t1,by decide⟩

private theorem tile1101 : Outcome (A := Pin) [0, 1, 3] [(3, 0), (1, 3), (1, 0)] [0, 1, 3] 0 := by
  have t0 := Trace.start ([0, 1, 3] : List Pin)
  have h0 : Trace _ _ ([[3], [0], [1]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 3 0 [] [] [] [] h0
  have h1 : Trace _ _ ([[1], [0, 3]] : Faces Pin) := t1.perm (by decide)
  have t2 := Trace.join 1 3 [] [] [0] [] h1
  have h2 : Trace _ _ ([[3, 1, 0]] : Faces Pin) := t2.perm (by decide)
  have u2 := Trace.rotate [3] [1, 0] h2
  have t3 := Trace.cut 1 0 [] [] [3] u2
  exact ⟨.refl _,1,t3,by decide⟩

private theorem tile1110 : Outcome (A := Pin) [0, 1, 2] [(1, 2), (2, 0), (1, 0)] [0, 1, 2] 0 := by
  have t0 := Trace.start ([0, 1, 2] : List Pin)
  have h0 : Trace _ _ ([[1], [2], [0]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 1 2 [] [] [] [] h0
  have h1 : Trace _ _ ([[2, 1], [0]] : Faces Pin) := t1.perm (by decide)
  have t2 := Trace.join 2 0 [] [1] [] [] h1
  have h2 : Trace _ _ ([[0, 2, 1]] : Faces Pin) := t2.perm (by decide)
  have u2 := Trace.rotate [0, 2] [1] h2
  have t3 := Trace.cut 1 0 [] [] [2] u2
  exact ⟨.refl _,1,t3,by decide⟩

private theorem tile1111 : Outcome (A := Pin) [0, 1, 2, 3] [(3, 2), (1, 2), (3, 0), (1, 3), (2, 0), (1, 0)] [0, 1, 2, 3] 1 := by
  have t0 := Trace.start ([0, 1, 2, 3] : List Pin)
  have h0 : Trace _ _ ([[3], [2], [0], [1]] : Faces Pin) := t0.perm (by decide)
  have t1 := Trace.join 3 2 [] [] [] [] h0
  have h1 : Trace _ _ ([[1], [2, 3], [0]] : Faces Pin) := t1.perm (by decide)
  have t2 := Trace.join 1 2 [] [] [] [3] h1
  have h2 : Trace _ _ ([[2, 1, 3], [0]] : Faces Pin) := t2.perm (by decide)
  have t3 := Trace.join 3 0 [2, 1] [] [] [] h2
  have h3 : Trace _ _ ([[2, 1, 0, 3]] : Faces Pin) := t3.perm (by decide)
  have u3 := Trace.rotate [2] [1, 0, 3] h3
  have t4 := Trace.cut 1 3 [] [0] [2] u3
  have h4 : Trace _ _ ([[3, 1, 2], [0]] : Faces Pin) := t4.perm (by decide)
  have t5 := Trace.join 2 0 [3, 1] [] [] [] h4
  have h5 : Trace _ _ ([[3, 1, 0, 2]] : Faces Pin) := t5.perm (by decide)
  have u5 := Trace.rotate [3] [1, 0, 2] h5
  have t6 := Trace.cut 1 0 [] [] [2, 3] u5
  exact ⟨.refl _,1,t6,by decide⟩

theorem tile_outcome (k : Pin → Bool) :
    Outcome (ports.filter k) (pick k tile) (ports.filter k) (intact k) := by
  cases a : k 0 <;> cases b : k 1 <;> cases c : k 2 <;> cases d : k 3 <;>
    simp only [ports,pick,tile,List.filter_cons,List.filter_nil,intact,a,b,c,d,
      Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_true,ite_false]
  · exact tile0000
  · exact tile0001
  · exact tile0010
  · exact tile0011
  · exact tile0100
  · exact tile0101
  · exact tile0110
  · exact tile0111
  · exact tile1000
  · exact tile1001
  · exact tile1010
  · exact tile1011
  · exact tile1100
  · exact tile1101
  · exact tile1110
  · exact tile1111
end Ribbon
