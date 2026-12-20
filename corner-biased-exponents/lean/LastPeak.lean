import BoxMark
open Set
namespace Corner.Duration
variable {w : Pattern} {b : Bool} {d H a c : ℤ}
lemma last_of_exc (_hh : 0 < H) (e : Exc (walk w d b) a c H) :
    ∃ y, a < y ∧ y < c ∧ walk w d b y = walk w d b a+H ∧
      w ∈ first b (-d) H y (c-y).toNat := by
  classical
  let P (n : ℕ) := a < c-n ∧ c-n < c ∧ walk w d b (c-n) = walk w d b a+H
  have v : ∃ n, P n := by
    obtain ⟨j,l,r,k⟩ := e.2.2.2
    exact ⟨(c-j).toNat,by unfold P; rw [show c-↑(c-j).toNat=j by omega]; exact ⟨l,r,k⟩⟩
  let y := c-↑(Nat.find v)
  obtain ⟨l,r,g⟩ := Nat.find_spec v
  change a < y at l
  change y < c at r
  change walk w d b y = _ at g
  refine ⟨y,l,r,g,?_⟩
  have neg (i : ℤ) : walk w (-d) b i = -walk w d b i := by simp [walk]
  simp only [first,mem_ofPred_eq,neg,show y+↑(c-y).toNat=c by omega]
  refine ⟨by have := e.2.1; omega,?_⟩
  intro i u t
  have z := Nat.find_min v (m:=(c-i).toNat) (by unfold y at u; omega)
  unfold P at z
  rw [show c-↑(c-i).toNat=i by omega] at z
  have := e.2.2.1 i (by omega) t
  omega
lemma free_peak (hh : 0 < H) (e : Exc (walk w d (!b)) a c H) (o : Mark) :
    ∃ (l : Bool) (y : ℤ), a < y ∧ y < c ∧ walk w d (!b) y = walk w d (!b) a+H ∧
      w ∈ leg b l d H (if l then c else a) y ∧
      (∀ x, root o=some x → chosen l (view b x).2 y) ∧ (l=false → o=none) := by
  obtain ⟨y,u,v,k,t⟩ := last_of_exc hh e
  by_cases r : ∀ x, root o=some x → (view b x).2 ≤ y
  · exact ⟨true,y,u,v,k,t,r,by simp⟩
  push Not at r
  obtain ⟨x,h,j⟩ := r
  obtain ⟨n,p,g⟩ := first_of_exc hh e
  have m : a+n ≤ y := by
    by_contra! z
    exact (p.2 y u z).2.ne k
  refine ⟨false,a+n,by have := first_pos hh p; omega,g,p.1,?_,?_,?_⟩
  · simpa [leg] using p
  · intro z e; obtain rfl := Option.some.inj (h.symm.trans e)
    exact (show a+n < (view b x).2 by omega)
  · cases o <;> simp [root] at h ⊢
#print axioms free_peak
end Corner.Duration

