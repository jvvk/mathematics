import Diameter
namespace Corner
variable {w : Pattern} {d e h m : ℤ} {a c r t : Bool → ℤ}
def baseRise (w : Pattern) (d : ℤ) (a r : Bool → ℤ) (b : Bool) :=
  walk w d b (r b) - walk w d b (a b)
def proper (a c r t : Bool → ℤ) := ∀ b, a b < r b ∧ t b < c b
def Child (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h e : ℤ) (r : Bool → ℤ) (m : ℤ) :=
  let i := baseRise w d a r
  m < h ∧ ((e = d ∧ (∀ b, 1 ≤ i b) ∧ i true+i false = h-m) ∨
    (e = -d ∧ (∀ b, m < i b ∧ i b ≤ h) ∧ i true+i false = h+1+m))
def matchLevel (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h e : ℤ) (r : Bool → ℤ) (m : ℤ) :=
  threshold w d a h =
    if e = d then threshold w e r m else -threshold w e r m - 1
lemma Pair.nested_up (p : Pair w d a c h) (q : Pair w d r t m)
    (u : a ≤ r) (v : t ≤ c) (b : Bool) :
    0 ≤ baseRise w d a r b ∧ baseRise w d a r b + m ≤ h ∧
    (baseRise w d a r b = 0 → r b = a b ∧ t b = c b ∧ m = h) ∧
    (0 < baseRise w d a r b → a b < r b ∧ t b < c b) := by
  obtain ⟨_,pc,bp,j,jl,jr,je⟩ := p.2.2.2 b
  obtain ⟨_,qt,bq,k,kl,kr,ke⟩ := q.2.2.2 b
  have l : a b ≤ r b := u b
  have z : t b ≤ c b := v b
  have g := bp k (by omega) (by omega)
  unfold baseRise
  by_cases e : a b = r b
  · have f : t b = c b := by
      by_contra n
      have := bp (t b) (by omega) (by omega)
      rw [e] at this; omega
    have i := bq j (by omega) (by omega)
    rw [e] at je g ⊢; omega
  · have i := bp (r b) (by omega) (by omega)
    have f : t b ≠ c b := by intro f; rw [f] at qt; omega
    omega
lemma Pair.nested_down (p : Pair w d a c h) (q : Pair w (-d) r t m)
    (u : a ≤ r) (v : t ≤ c) (b : Bool) :
    (a b < r b ∧ t b < c b) ∧ (m < baseRise w d a r b ∧ baseRise w d a r b ≤ h) := by
  obtain ⟨_,pc,bp,_⟩ := p.2.2.2 b
  obtain ⟨_,qt,_,k,kl,kr,ke⟩ := q.2.2.2 b
  have l : a b ≤ r b := u b
  have z : t b ≤ c b := v b
  have g := bp k (by omega) (by omega)
  have M := q.2.2.1
  have flip (x : ℤ) : walk w (-d) b x = -walk w d b x := neg_mul _ _
  simp only [flip] at qt ke
  have i : a b < r b := by
    by_contra n
    rw [show r b = a b by omega] at ke
    omega
  have j := bp (r b) i (by omega)
  have k' : t b ≠ c b := by intro f; rw [f] at qt; omega
  unfold baseRise
  omega
lemma Pair.classify (p : Pair w d a c h) (q : Pair w e r t m)
    (u : a ≤ r) (v : t ≤ c) (L : matchLevel w d a h e r m) :
    (r = a ∧ t = c) ∨ (proper a c r t ∧ Child w d a h e r m) := by
  unfold matchLevel threshold at L
  have E : e = d ∨ e = -d := by have := p.1; have := q.1; omega
  rcases E with f|f <;> subst e
  · rw [ite_eq_left rfl] at L
    have n := p.nested_up q u v
    have sum : baseRise w d a r true + baseRise w d a r false = h-m := by unfold baseRise; omega
    have eq (g : h = m) : r = a ∧ t = c := by
      have z (b : Bool) := (n b).2.2.1 (by have := n b; omega)
      exact ⟨funext fun b => (z b).1,funext fun b => (z b).2.1⟩
    by_cases g : h = m
    · exact .inl (eq g)
    have i (b : Bool) : 0 < baseRise w d a r b := by
      have k := n b
      by_contra! z
      exact g (k.2.2.1 (by omega)).2.2.symm
    exact .inr ⟨fun b => (n b).2.2.2 (i b),by have := i true; have := i false; omega,
      .inl ⟨rfl,fun b => i b,sum⟩⟩
  · have n := p.nested_down q u v
    have hd := p.1
    rw [ite_eq_right (by omega : -d ≠ d)] at L
    refine .inr ⟨fun b => (n b).1,by have := n true; omega,.inr ⟨rfl,fun b => (n b).2,?_⟩⟩
    unfold baseRise walk
    simp only [walk,neg_mul] at L
    omega
#print axioms Pair.classify
end Corner
