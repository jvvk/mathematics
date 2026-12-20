import FaceShift
open MeasureTheory Set
noncomputable section
namespace Corner
variable {w : Pattern} {x : Site} {s : Finset Site}
def spread (w : Pattern) (_x : Site) (i j : ℤ) :=
  |altitude w true i - altitude w true j|
lemma Loop.spanHeight (l : Loop w s x) (f : Frame s) :
    (∀ i j, covered w x i → covered w x j → spread w x i j ≤ height w s x f) ∧
    ∃ i j, covered w x i ∧ covered w x j ∧ spread w x i j = height w s x f := by
  let d := direction w s x
  let X := walk w d true
  let h := height w s x f
  let a := f.lo true
  let c := f.hi true
  have p : Pair w d f.lo f.hi h := l.pair f
  have q : Exc X a c h := p.2.2.2 true
  have b (i : ℤ) (e : covered w x i) : X a ≤ X i ∧ X i ≤ X a+h := by
    have t : a ≤ i ∧ i ≤ c := (covered_frame l f i).mp e
    have y := q.2.1
    have := p.2.2.1
    by_cases g : a < i ∧ i < c
    · have := q.2.2.1 i g.1 g.2; omega
    · rcases (show i=a ∨ i=c by omega) with rfl|rfl <;> omega
  have r (i j : ℤ) : spread w x i j = |X i-X j| := by
    have : d=1 ∨ d= -1 := p.1
    rcases this with g|g <;> simp [spread,X,walk,g,neg_add_eq_sub,abs_sub_comm]
  constructor
  · intro i j u v
    rw [r,abs_le]
    have := b i u; have := b j v
    change -h ≤ _ ∧ _ ≤ h
    omega
  · obtain ⟨i,u,v,t⟩ := q.2.2.2
    refine ⟨i,a,(covered_frame l f i).mpr ⟨u.le,v.le⟩,
      (covered_frame l f a).mpr ⟨le_rfl,u.le.trans v.le⟩,?_⟩
    rw [r,t,add_sub_cancel_left,abs_of_pos p.2.2.1]
lemma spread_shift (u : Site) (w : Pattern) (x : Site) (i j : ℤ) :
    spread (pull u w) x i j = spread w (move u x) (faceMap u.1 i) (faceMap u.1 j) := by
  simp only [spread,face_alt,sub_sub_sub_cancel_right]
lemma height_shift {u : Site} {t : Finset Site} (l : Loop (pull u w) s x) (f : Frame s)
    (k : Loop w t (move u x)) (g : Frame t) :
    height (pull u w) s x f = height w t (move u x) g := by
  obtain ⟨e,i,j,a,b,h⟩ := l.spanHeight f
  obtain ⟨d,r,v,z,y,m⟩ := k.spanHeight g
  obtain ⟨r,rfl⟩ := (faceMap u.1).surjective r
  obtain ⟨v,rfl⟩ := (faceMap u.1).surjective v
  rw [←h,←m,spread_shift]
  exact le_antisymm ((d _ _ ((covered_shift ..).mp a) ((covered_shift ..).mp b)).trans_eq m.symm)
    (by rw [←spread_shift,←spread_shift]; exact (e _ _ ((covered_shift ..).mpr z)
      ((covered_shift ..).mpr y)).trans_eq h.symm)
lemma atHeight_pull (u x : Site) (h : ℕ) :
    pull u ⁻¹' atHeight x h = atHeight (move u x) h := by
  ext w
  have fin : (component (pull u w) x).Finite ↔ (component w (move u x)).Finite := by
    rw [←comp_image,Set.finite_image_iff (move u).injective.injOn]
  by_cases b : (component (pull u w) x).Finite
  · have l := loop_of_finite b
    have k := loop_of_finite (fin.mp b)
    obtain ⟨f⟩ := l.frame
    obtain ⟨g⟩ := k.frame
    rw [mem_preimage,l.atHeight_iff f,k.atHeight_iff g,height_shift l f k g]
  · exact iff_of_false (fun e => b (height_partition e).1)
      (fun e => b (fin.mpr (height_partition e).1))
#print axioms atHeight_pull
end Corner

