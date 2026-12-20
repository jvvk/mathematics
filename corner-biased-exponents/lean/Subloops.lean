import Nested
namespace Corner
variable {w : Pattern} {d e h m : ℤ} {a c r t : Bool → ℤ} {s : Finset Site} {o : Site}
lemma child_match (hd : d = 1 ∨ d = -1) (k : Child w d a h e r m) :
    matchLevel w d a h e r m := by
  unfold matchLevel threshold
  rcases k.2 with ⟨g,_,u⟩|⟨g,_,u⟩ <;> subst e <;> unfold baseRise at u
  · rw [ite_eq_left rfl]; omega
  · rw [ite_eq_right (by omega : -d ≠ d)]
    simp only [walk,neg_mul] at u ⊢
    omega
lemma match_iff (hd : d = 1 ∨ d = -1) (he : e = 1 ∨ e = -1)
    (b : stratum w e o = threshold w e r m) (a : Bool → ℤ) (h : ℤ) :
    matchLevel w d a h e r m ↔ stratum w d o = threshold w d a h := by
  unfold matchLevel
  rw [←b]
  unfold stratum
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> norm_num <;> omega
lemma Loop.threshold_eq (_l : Loop w s o) (f : Frame s) :
    stratum w (direction w s o) o = threshold w (direction w s o) f.lo (height w s o f) := by
  rw [threshold,height]
  have r : stratum w (direction w s o) o = offset w s o := by
    unfold stratum direction offset
    split_ifs <;> first | contradiction | omega
  rw [r]; ring
lemma Pair.contains (p : Pair w d a c h) (l : Loop w s o) (f : Frame s)
    (k : OnContour w d a c h o) : a ≤ f.lo ∧ f.hi ≤ c := by
  have v (z : Site) (hz : z ∈ s) := (p.trapped k ((l.mem _).mp hz)).1
  constructor
  · intro b
    obtain ⟨x,hx,g⟩ := f.left b
    have u := (v x hx b).1
    rw [g] at u
    exact Int.lt_add_one_iff.mp u
  · intro b
    obtain ⟨x,hx,g⟩ := f.right b
    rw [←g]; exact (v x hx b).2
def Inner (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) (s : Finset Site) :=
  ∃ e r t m, Pair w e r t m ∧ proper a c r t ∧ Child w d a h e r m ∧ Spans w r t s
lemma Pair.decompose (p : Pair w d a c h) (l : Loop w s o) (f : Frame s)
    (k : OnContour w d a c h o) : Spans w a c s ∨ Inner w d a c h s := by
  have q := l.pair f
  have ⟨u,v⟩ := p.contains l f k
  have g := (match_iff p.1 q.1 (l.threshold_eq f) a h).mpr k.2
  rcases p.classify q u v g with ⟨i,j⟩|⟨i,j⟩
  · exact .inl ⟨⟨o,l⟩,f,i,j⟩
  · exact .inr ⟨_,_,_,_,q,i,j,⟨o,l⟩,f,rfl,rfl⟩
lemma Pair.member (p : Pair w d a c h) (k : Spans w a c s) (z : Site) (hz : z ∈ s) :
    OnContour w d a c h z := by
  obtain ⟨⟨o,l⟩,f,rfl,rfl⟩ := k
  have ⟨i,j⟩ := p.unique (l.pair f)
  apply p.trapped (o:=o) _ ((l.mem _).mp hz)
  exact ⟨f.inside _ ((l.mem _).mpr (self _ _)),by rw [i,j]; exact l.threshold_eq f⟩
lemma Pair.submember (p : Pair w d a c h) (k : Inner w d a c h s) (z : Site) (hz : z ∈ s) :
    OnContour w d a c h z := by
  obtain ⟨e,r,t,m,q,u,v,g⟩ := k
  have n := q.member g z hz
  refine ⟨?_,(match_iff p.1 q.1 n.2 a h).mp (child_match p.1 v)⟩
  intro b
  exact ⟨lt_trans (u b).1 (n.1 b).1,(n.1 b).2.trans (u b).2.le⟩
#print axioms Pair.decompose
#print axioms Pair.submember
end Corner
