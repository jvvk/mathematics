import Subloops
open Finset
noncomputable section
namespace Corner
open scoped Classical
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s : Finset Site}
def rectangle (a c : Bool → ℤ) := Ioc (a true) (c true) ×ˢ Ioc (a false) (c false)
def contour (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) :=
  (rectangle a c).filter (fun z => stratum w d z = threshold w d a h)
def inners (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) :=
  (rectangle a c).powerset.filter (Inner w d a c h)
lemma rect_mem (a c : Bool → ℤ) (z : Site) : z ∈ rectangle a c ↔ InBox a c z := by
  simp [rectangle,InBox,view,Bool.forall_bool,and_comm]
lemma contour_mem (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (z : Site) :
    z ∈ contour w d a c h ↔ OnContour w d a c h z := by
  simp [contour,rect_mem,OnContour]
lemma Pair.inner_iff (p : Pair w d a c h) (t : Finset Site) :
    t ∈ inners w d a c h ↔ Inner w d a c h t := by
  refine ⟨fun e => (mem_filter.mp e).2,fun k => mem_filter.mpr ⟨mem_powerset.mpr ?_,k⟩⟩
  exact fun z hz => (rect_mem _ _ _).mpr (p.submember k z hz).1

lemma no_overlap (u : Spans w a c s) (v : Inner w d a c h s) : False := by
  obtain ⟨_,f,rfl,rfl⟩ := u
  obtain ⟨_,_,_,_,_,r,_,_,g,rfl,rfl⟩ := v
  obtain ⟨z,hz,e⟩ := f.left true
  have t := (g.inside _ hz true).1
  have k := (r true).1
  omega
lemma Pair.cover (p : Pair w d a c h) (u : Spans w a c s) :
    contour w d a c h = (insert s (inners w d a c h)).biUnion id := by
  ext z
  rw [contour_mem,mem_biUnion]
  constructor
  · intro v
    have l := loop_of_finite (p.finite v)
    obtain ⟨f⟩ := l.frame
    refine ⟨_,?_,(l.mem _).mpr (self w z)⟩
    rcases p.decompose l f v with r|r
    · exact mem_insert.mpr (.inl (p.spanning.unique r u))
    · exact mem_insert.mpr (.inr ((p.inner_iff _).mpr r))
  · rintro ⟨t,ht,hz⟩
    rcases mem_insert.mp ht with rfl|r
    · exact p.member u _ hz
    · exact p.submember ((p.inner_iff t).mp r) _ hz
theorem Pair.lengths (p : Pair w d a c h) (u : Spans w a c s) :
    (contour w d a c h).card = s.card + ∑ t ∈ inners w d a c h, t.card := by
  let A := insert s (inners w d a c h)
  have L (t : Finset Site) (ht : t ∈ A) : ∃ o, Loop w t o := by
    rcases mem_insert.mp ht with rfl|r
    · exact u.1
    · obtain ⟨_,_,_,_,_,_,_,g⟩ := (p.inner_iff _).mp r
      exact g.1
  have dis : (↑A : Set (Finset Site)).PairwiseDisjoint id := by
    intro x hx y hy e
    obtain ⟨_,l⟩ := L x hx
    obtain ⟨_,m⟩ := L y hy
    exact disjoint_left.mpr fun _ a b => e (l.equal m a b)
  have ne : s ∉ inners w d a c h := fun v => no_overlap u ((p.inner_iff s).mp v)
  rw [p.cover u,card_biUnion dis,sum_insert ne]
  rfl
#print axioms Pair.lengths
end Corner
