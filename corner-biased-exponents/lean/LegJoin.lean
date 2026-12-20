import FreeLeg
open Set
namespace Corner.Duration
def low (l : Bool) (x z : ℤ) := if l then z else x
def high (l : Bool) (x z : ℤ) := if l then x else z
variable {w v : Pattern} {b l : Bool} {x y z X d H : ℤ}
lemma join_leg (a : low l x z < y) (c : y < high l x z)
    (f : Exc (walk w d (!b)) (low l x z) (high l x z) H)
    (e : walk w d (!b) y = walk w d (!b) (low l x z) + H)
    (g : EqOn w v (fixedLines b l y))
    (j : v ∈ leg b l d H X y)
    (r : if l then y < X else X < y) :
    Exc (walk v d (!b)) (low l X z) (high l X z) H ∧
      walk v d (!b) y = walk v d (!b) (low l X z)+H := by
  have k := f.2.1
  have m := f.2.2.1
  clear f
  cases l
  · simp only [leg,low,high,Bool.false_eq_true,ite_false] at *
    have q (i : ℤ) (hi : y ≤ i) := walk_on (w:=w) (v:=v) (b:=!b) hi d
      (fun t ht _ => g (show (!b,t) ∈ fixedLines b false y by simp [fixedLines,chosen,ht]))
    obtain ⟨s,t⟩ := j
    rw [show X+↑(y-X).toNat=y by omega] at s t
    have := q z c.le
    refine ⟨⟨by omega,by omega,?_,y,r,c,s⟩,s⟩
    intro i h h'
    by_cases p : i<y
    · exact ⟨(t i h p).1,(t i h p).2.le⟩
    have := q i (by omega)
    have := m i (by omega) h'
    omega
  · simp only [leg,low,high,ite_true] at *
    have q (i : ℤ) (hi : z ≤ i) (r : i ≤ y) := walk_on (w:=w) (v:=v) (b:=!b) hi d
      (fun t _ ht => g (show (!b,t) ∈ fixedLines b true y by
        simp [fixedLines,chosen]; omega))
    obtain ⟨s,t⟩ := j
    rw [show y+↑(X-y).toNat=X by omega] at s t
    have neg (i : ℤ) : walk v (-d) (!b) i = -walk v d (!b) i := by simp [walk]
    simp only [neg] at s t
    have := q y a.le le_rfl
    refine ⟨⟨by omega,by omega,?_,y,a,r,by omega⟩,by omega⟩
    intro i h h'
    by_cases p : y < i
    · have := t i p h'; omega
    have := q i h.le (by omega)
    have := m i h (by omega)
    omega
#print axioms join_leg
end Corner.Duration

