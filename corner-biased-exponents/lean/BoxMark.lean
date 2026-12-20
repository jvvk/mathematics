import CutCompare
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
abbrev Mark := Option Bounds
def root : Mark → Option Site
  | none => some origin
  | some _ => none
def tag (o : Mark) (a : Bounds) := ∀ t, o=some t → a=t
def marked (o : Mark) (w : Pattern) (a c : Bounds) :=
  tag o a ∧ ∃ s, Spans w a c s ∧ Cut.seen s (root o)
def record (o : Mark) (n h : ℕ) := {w : Pattern |
  ∃ d a c, Pair w d a c h ∧ marked o w a c ∧ diam a c=n}
variable {o : Mark} {w : Pattern} {d e H G : ℤ} {a c A C : Bounds}
theorem mark_unique (p : Pair w d a c H) (q : Pair w e A C G)
    (u : marked o w a c) (v : marked o w A C) :
    a=A ∧ c=C ∧ d=e ∧ H=G := by
  obtain ⟨l,s,m,t⟩ := u
  obtain ⟨r,z,n,h⟩ := v
  suffices a=A ∧ c=C by
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨rfl,rfl,p.unique q⟩
  cases o with
  | none =>
    obtain ⟨⟨x,f⟩,i,rfl,rfl⟩ := m
    obtain ⟨⟨y,g⟩,j,rfl,rfl⟩ := n
    obtain rfl := f.equal g (t origin rfl) (h origin rfl)
    exact frame_unique i j
  | some b =>
    obtain rfl := (l b rfl).trans (r b rfl).symm
    have k := p.2.2.2 true
    have j := q.2.2.2 true
    have m := k.2.2.1 (a true+1) (by omega) k.1
    have n := j.2.2.1 (a true+1) (by omega) j.1
    have de : d=e := by
      unfold walk at m n
      rcases p.1 with rfl|rfl <;> rcases q.1 with rfl|rfl <;> omega
    subst e; exact ⟨rfl,funext fun i => (p.2.2.2 i).finish (q.2.2.2 i)⟩
lemma record_meas (o : Mark) (n h : ℕ) : MeasurableSet (record o n h) := by
  have t : record o n h =
      ⋃ (d : ℤ) (a : Bounds) (c : Bounds) (s : Finset Site), boxEvent d h a c s ∩
        {_w : Pattern | tag o a ∧ Cut.seen s (root o) ∧ diam a c=n} := by
    ext w
    simp only [record,mem_iUnion,mem_inter_iff,boxEvent,mem_ofPred_eq,marked]
    constructor
    · rintro ⟨d,a,c,p,⟨f,s,u,k⟩,r⟩; exact ⟨d,a,c,s,⟨p,u⟩,f,k,r⟩
    · rintro ⟨d,a,c,s,⟨p,u⟩,f,k,r⟩; exact ⟨d,a,c,p,⟨f,s,u,k⟩,r⟩
  rw [t]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => (box_meas ..).inter (MeasurableSet.const _)
#print axioms mark_unique
end Corner.Duration

