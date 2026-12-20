import Spanning
namespace Corner
variable {w : Pattern} {s : Finset Site} {o : Site}
def diam (a c : Bool → ℤ) :=
  max (c true - a true - 1).toNat (c false - a false - 1).toNat
lemma Loop.long_iff (l : Loop w s o) (f : Frame s) (n : ℕ) :
    w ∈ long o n ↔ n < diam f.lo f.hi := by
  unfold diam
  constructor
  · rintro ⟨x,y,hx,hy,e⟩
    have u := f.inside x ((l.mem _).mpr hx)
    have v := f.inside y ((l.mem _).mpr hy)
    have a := u true
    have b := u false
    have c := v true
    have d := v false
    simp only [view,ite_true,Bool.false_eq_true,ite_false,Prod.fst_swap] at a b c d
    unfold boxDist at e; omega
  · intro e
    rw [lt_max_iff] at e
    rcases e with g|g
    · obtain ⟨x,hx,r⟩ := f.left true
      obtain ⟨y,hy,t⟩ := f.right true
      change x.1 = _ at r
      change y.1 = _ at t
      exact ⟨x,y,(l.mem _).mp hx,(l.mem _).mp hy,by unfold boxDist; omega⟩
    · obtain ⟨x,hx,r⟩ := f.left false
      obtain ⟨y,hy,t⟩ := f.right false
      change x.2 = _ at r
      change y.2 = _ at t
      exact ⟨x,y,(l.mem _).mp hx,(l.mem _).mp hy,by unfold boxDist; omega⟩
lemma Loop.odd (l : Loop w s o) (f : Frame s) : Odd (diam f.lo f.hi) := by
  have p := l.pair f
  have par (b : Bool) : (f.hi b - f.lo b - 1).toNat % 2 = 1 := by
    have u := walk_parity p.1 w b (f.hi b)
    have v := walk_parity p.1 w b (f.lo b)
    have t := (p.2.2.2 b).2.1
    have g := f.width l.hc b
    omega
  rw [Nat.odd_iff]
  unfold diam
  have := par true
  have := par false
  omega
lemma Loop.exact_iff (l : Loop w s o) (f : Frame s) (n : ℕ) :
    w ∈ exactDiam o n ↔ diam f.lo f.hi = n := by
  have e := Nat.odd_iff.mp (l.odd f)
  rw [exactDiam,Set.mem_sdiff,l.long_iff f,l.long_iff f]
  omega
theorem exact_odd {n : ℕ} (h : w ∈ exactDiam o n) : Odd n := by
  have l := loop_of_finite ((finite_iff w o).mpr ⟨n,h.2⟩)
  obtain ⟨f⟩ := l.frame
  rw [←(l.exact_iff f _).mp h]
  exact l.odd f
theorem loop_correspondence (w : Pattern) (a c : Bool → ℤ) :
    (∃ d h, Pair w d a c h) ↔ ∃! s, Spans w a c s := by
  constructor
  · rintro ⟨_,_,p⟩; exact p.spanning
  · rintro ⟨s,⟨⟨o,l⟩,f,rfl,rfl⟩,_⟩; exact ⟨_,_,l.pair f⟩
#print axioms exact_odd
#print axioms loop_correspondence
end Corner
