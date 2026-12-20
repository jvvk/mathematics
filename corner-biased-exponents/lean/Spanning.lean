import PeakCut
namespace Corner
open Finset
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s t : Finset Site} {o : Site}
def Spans (w : Pattern) (a c : Bool → ℤ) (s : Finset Site) : Prop :=
  (∃ o, Loop w s o) ∧ ∃ f : Frame s, f.lo = a ∧ f.hi = c
lemma Loop.subset_of_closed (l : Loop w s o) (m : closed w t) (u : o ∈ t) : s ⊆ t := by
  intro z hz
  obtain ⟨n,hn⟩ := (l.mem _).mp hz
  clear hz
  induction n generalizing z with
  | zero => change z=o at hn; rwa [hn]
  | succ n ih =>
    rcases hn with k|⟨x,hx,e⟩
    · exact ih k
    · exact m _ (ih hx) _ e
lemma Loop.equal {r : Site} (l : Loop w s o) (m : Loop w t r)
    {z : Site} (u : z ∈ s) (v : z ∈ t) : s = t := by
  have back {x y : Site} {a b : Finset Site} (p : Loop w a x) (q : Loop w b y)
      (k : z ∈ a) (g : z ∈ b) : x ∈ b := by
    obtain ⟨n,hn⟩ := (p.mem _).mp k
    clear u v k
    induction n generalizing z with
    | zero => change z=x at hn; rwa [←hn]
    | succ n ih =>
      rcases hn with j|⟨r,hr,e⟩
      · exact ih g j
      · exact ih (q.hc _ g _ (edge_symm w e)) hr
  exact Subset.antisymm (l.subset_of_closed m.hc (back l m u v))
    (m.subset_of_closed l.hc (back m l v u))

lemma Pair.exists_spanning (p : Pair w d a c h) : ∃ s, Spans w a c s := by
  obtain ⟨y,hy⟩ := p.peak false
  have e := (p.crossing true (x:=a true+1) hy (by omega)
    (p.2.2.2 true).1.le).mpr (.inl rfl)
  let z : Site := (a true+1,y)
  have k : OnContour w d a c h z := by
    refine ⟨(box_view _ _ true _ _).mpr ⟨⟨by omega,(p.2.2.2 true).1.le⟩,hy.1,hy.2.1.le⟩,e.2⟩
  have fin := p.finite k
  have l := loop_of_finite fin
  obtain ⟨f⟩ := l.frame
  have hz := (l.mem _).mpr (self _ _)
  have u := (f.inside z hz false).1
  have v := (f.inside _ (l.hc _ hz _ (across_edge w true z)) false).2
  change f.lo false < y at u
  change partner (w (true,a true+1)) y ≤ f.hi false at v
  rw [e.1] at v
  have m := p.flanks l f k true hy u v
  obtain ⟨x,hx⟩ := p.peak true
  have n := p.flanks l f k false hx (by rw [Bool.not_false,m.1]; exact hx.1)
    (by rw [Bool.not_false,m.2.1]; exact hx.2.1)
  exact ⟨_,⟨_,l⟩,f,funext (Bool.rec n.1 m.1),funext (Bool.rec n.2.1 m.2.1)⟩

lemma Pair.unique {d' h' : ℤ} (p : Pair w d a c h) (r : Pair w d' a c h') :
    d = d' ∧ h = h' := by
  obtain ⟨u,_,m,x,xl,xr,mx⟩ := p.2.2.2 true
  obtain ⟨_,_,n,y,yl,yr,ny⟩ := r.2.2.2 true
  have de : d = d' := by
    have e := (m x xl xr).1
    have g := (n x xl xr).1
    unfold walk at e g
    rcases p.1 with k|k <;> rcases r.1 with j|j <;> rw [k] at e <;> rw [j] at g <;> omega
  subst d'
  exact ⟨rfl,by have := (m y yl yr).2; have := (n x xl xr).2; omega⟩

lemma Pair.mark (p : Pair w d a c h) (t : Spans w a c s) {y : ℤ}
    (hy : Peak w d a c h false y) : (a true+1,y) ∈ s := by
  obtain ⟨⟨o,l⟩,f,rfl,rfl⟩ := t
  have ⟨e,g⟩ := p.unique (l.pair f)
  have k : OnContour w d f.lo f.hi h o := by
    refine ⟨f.inside _ ((l.mem _).mpr (self _ _)),?_⟩
    rw [e,g,threshold,height]
    have r : stratum w (direction w s o) o = offset w s o := by
      unfold stratum direction offset
      split_ifs <;> first | contradiction | omega
    rw [r]; ring
  exact (p.flanks l f k true hy hy.1 hy.2.1).2.2.1
theorem Pair.spanning (p : Pair w d a c h) : ∃! s, Spans w a c s := by
  obtain ⟨s,hs⟩ := p.exists_spanning
  refine ⟨s,hs,?_⟩
  intro t ht
  obtain ⟨y,hy⟩ := p.peak false
  obtain ⟨_,l⟩ := hs.1
  obtain ⟨_,m⟩ := ht.1
  exact m.equal l (p.mark ht hy) (p.mark hs hy)
#print axioms Pair.spanning
end Corner
