import Trapped
namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ} {s : Finset Site} {o : Site}
def Peak (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (b : Bool) (y : ℤ) :=
  a b < y ∧ y < c b ∧ walk w d b y = walk w d b (a b) + h
lemma Pair.peak (p : Pair w d a c h) (b : Bool) : ∃ y, Peak w d a c h b y :=
  (p.2.2.2 b).2.2.2

lemma Pair.crossing (p : Pair w d a c h) (b : Bool) {x y : ℤ}
    (g : Peak w d a c h (!b) y) (u : a b < x) (v : x ≤ c b) :
    partner (w (b,x)) y = y+1 ∧ stratum w d (view b (x,y)) = threshold w d a h ↔
    x = a b + 1 ∨ x = c b := by
  rw [←p.bar,threshold_flip _ _ _ _ b,←(p.low_range b x u v).2,g.2.2]
  omega

lemma active {b : Bool} {x y : ℤ} (hc : closed w s)
    (e : shadeB s b x y ≠ shadeB s b (x-1) y) :
    view b (x,y) ∈ s ∧ partner (w (b,x)) y = y+1 := by
  by_contra m
  have t := cross_bound hc b x y
  rw [ite_eq_right m] at t
  exact e (sub_eq_zero.mp t)

lemma Pair.flanks (p : Pair w d a c h) (l : Loop w s o) (f : Frame s)
    (u : OnContour w d a c h o) (b : Bool) {y : ℤ}
    (g : Peak w d a c h (!b) y) (yl : f.lo (!b) < y) (yr : y < f.hi (!b)) :
    f.lo b = a b ∧ f.hi b = c b ∧ view b (a b+1,y) ∈ s ∧ view b (c b,y) ∈ s := by
  have v (z : Site) (hz : z ∈ s) := p.trapped u ((l.mem _).mp hz)
  obtain ⟨r,hr,er⟩ := f.left b
  obtain ⟨t,ht,et⟩ := f.right b
  have al := ((v _ hr).1 b).1
  have cr := ((v _ ht).1 b).2
  obtain ⟨i,j,il,ij,jr,e,k,_⟩ := l.margins f b y yl yr
  have ai := active l.hc e
  have aj := active (x:=j+1) l.hc (by rw [add_sub_cancel_right]; exact k : 
    shadeB s b (j+1) y ≠ shadeB s b (j+1-1) y)
  have ti := (p.crossing b (x:=i) g (by omega) (by omega)).mp ⟨ai.2,(v _ ai.1).2⟩
  have tj := (p.crossing b (x:=j+1) g (by omega) (by omega)).mp ⟨aj.2,(v _ aj.1).2⟩
  exact ⟨by omega,by omega,by rw [show a b+1=i by omega]; exact ai.1,
    by rw [show c b=j+1 by omega]; exact aj.1⟩
#print axioms Pair.flanks
end Corner
