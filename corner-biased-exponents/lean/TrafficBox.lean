import CornerLower
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def baseAt (y : Site) : Bounds := fun b => (view b y).1 - 1
variable {n : ℕ} {w : Pattern} {x y : Site} {s : Finset Site}
lemma base_lower (f : Frame s) : f.lo=baseAt (lower f) := by
  funext b; cases b <;> simp [baseAt,lower,view]
lemma lower_base (f : Frame s) (e : f.lo=baseAt y) : lower f=y := by
  simp [lower,e,baseAt,view]
lemma traffic_pair (e : w ∈ traffic n x y) :
    ∃ (r : Finset Site) (f : Frame r), Loop w r x ∧ f.lo=baseAt y ∧ diam f.lo f.hi=n := by
  have l := loop_of_finite ((finite_iff w x).mpr ⟨n,e.1.2⟩)
  obtain ⟨f⟩ := l.frame
  exact ⟨_,f,l,(base_lower f).trans (congrArg baseAt (anchor_unique (l.anchor f) e.2)),(l.exact_iff f n).mp e.1⟩
lemma base_marked (l : Loop w s x) (f : Frame s) :
    marked (some f.lo) w f.lo f.hi :=
  ⟨by simp [tag],s,⟨⟨x,l⟩,f,rfl,rfl⟩,by simp [Cut.seen,root]⟩
lemma traffic_cell (e : w ∈ traffic n x y) : w ∈ cells (some (baseAt y)) n univ := by
  obtain ⟨r,f,l,g,t⟩ := traffic_pair e
  have u := l.pair f
  have k := u.2.2.1
  rw [←g,←t]
  refine cell_mem.mpr ⟨(height w r x f).toNat,mem_univ _,direction w r x,f.lo,f.hi,?_,base_marked l f,rfl⟩
  rwa [Int.toNat_of_nonneg k.le]
lemma traffic_loop (l : Loop w s x) (f : Frame s) (g : f.lo=baseAt y)
    (t : diam f.lo f.hi=n) (z : Site) : w ∈ traffic n z y ↔ z ∈ s := by
  constructor
  · intro e
    obtain ⟨r,i,u,a,b⟩ := traffic_pair e
    have j := g.trans a.symm
    have k := base_marked u i
    rw [←j] at k
    have h := base_marked l f
    have ii := u.pair i
    rw [←j] at ii
    obtain ⟨_,e,_,_⟩ := mark_unique (l.pair f) ii h k
    have v : Spans w f.lo f.hi r := ⟨⟨z,u⟩,i,j.symm,e.symm⟩
    have eq := (l.pair f).spanning.unique v (show Spans w f.lo f.hi s from ⟨⟨x,l⟩,f,rfl,rfl⟩)
    rw [←eq]
    exact (u.mem _).mpr (self ..)
  · intro e
    have u := l.change_base e
    exact ⟨(u.exact_iff f n).mpr t,by rw [←lower_base f g]; exact u.anchor f⟩
end Corner.Duration
