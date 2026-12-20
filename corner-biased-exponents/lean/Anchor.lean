import Diameter
open MeasureTheory Set
noncomputable section
namespace Corner
def anchored (x y : Site) := {w : Pattern |
  (∀ z ∈ component w x, y ≤ z) ∧ (∃ z ∈ component w x, z.1 = y.1) ∧
    (∃ z ∈ component w x, z.2 = y.2)}
def traffic (n : ℕ) (x y : Site) := exactDiam x n ∩ anchored x y
def offsets (n : ℕ) := Finset.Icc (0:Site) ((n:ℤ), (n:ℤ))
lemma anchor_meas (x y : Site) : MeasurableSet (anchored x y) := by
  have e : anchored x y =
      (⋂ z, ({w | z ∈ component w x}ᶜ ∪ { _w : Pattern | y ≤ z})) ∩
      ((⋃ z, {w | z ∈ component w x} ∩ { _w : Pattern | z.1 = y.1}) ∩
       (⋃ z, {w | z ∈ component w x} ∩ { _w : Pattern | z.2 = y.2})) := by
    ext w
    simp only [anchored,mem_ofPred_eq,mem_inter_iff,mem_union,mem_iInter,mem_iUnion,
      mem_compl_iff,or_iff_not_imp_left,not_not]
  rw [e]
  exact (MeasurableSet.iInter fun z => (member_meas x z).compl.union
    (MeasurableSet.const _)).inter ((MeasurableSet.iUnion fun z =>
    (member_meas x z).inter (MeasurableSet.const _)).inter
    (MeasurableSet.iUnion fun z => (member_meas x z).inter (MeasurableSet.const _)))
lemma traffic_meas (n : ℕ) (x y : Site) : MeasurableSet (traffic n x y) :=
  (diam_meas x n).inter (anchor_meas x y)

lemma anchor_le {w : Pattern} {x y z : Site} (u : w ∈ anchored x y) (v : w ∈ anchored x z) :
    y ≤ z := by
  obtain ⟨_,⟨a,ha,h⟩,⟨b,hb,k⟩⟩ := v
  exact ⟨h ▸ (u.1 _ ha).1,k ▸ (u.1 _ hb).2⟩
lemma anchor_unique {w : Pattern} {x y z : Site} (u : w ∈ anchored x y) (v : w ∈ anchored x z) :
    y = z := le_antisymm (anchor_le u v) (anchor_le v u)
def lower {s : Finset Site} (f : Frame s) : Site := (f.lo true+1,f.lo false+1)
lemma Loop.anchor {w : Pattern} {s : Finset Site} {x : Site} (l : Loop w s x)
    (f : Frame s) : w ∈ anchored x (lower f) := by
  obtain ⟨a,ha,h⟩ := f.left true
  obtain ⟨b,hb,k⟩ := f.left false
  refine ⟨?_,⟨a,(l.mem _).mp ha,h⟩,⟨b,(l.mem _).mp hb,k⟩⟩
  intro z hz
  have m := f.inside _ ((l.mem _).mpr hz)
  exact ⟨(m true).1,(m false).1⟩
lemma traffic_offset {w : Pattern} {x y : Site} {n : ℕ} (u : w ∈ traffic n x y) :
    x-y ∈ offsets n := by
  have l := u.2.1 x (self w x)
  obtain ⟨a,ha,h⟩ := u.2.2.1
  obtain ⟨b,hb,k⟩ := u.2.2.2
  have m (z : Site) (hz : z ∈ component w x) : boxDist x z ≤ n :=
    le_of_not_gt fun g => u.1.2 ⟨x,z,self w x,hz,g⟩
  have i := m a ha
  have j := m b hb
  unfold boxDist at i j
  rw [offsets,Finset.mem_Icc]
  exact ⟨sub_nonneg.mpr l,⟨by change x.1-y.1 ≤ ↑n; omega,by change x.2-y.2 ≤ ↑n; omega⟩⟩
lemma exact_traffic (x : Site) (n : ℕ) :
    exactDiam x n = ⋃ r ∈ offsets n, traffic n x (x-r) := by
  ext w
  simp only [mem_iUnion]
  constructor
  · intro hw
    have l := loop_of_finite ((finite_iff w x).mpr ⟨n,hw.2⟩)
    obtain ⟨f⟩ := l.frame
    have t : w ∈ traffic n x (lower f) := ⟨hw,l.anchor f⟩
    exact ⟨_,traffic_offset t,by rw [sub_sub_cancel]; exact t⟩
  · rintro ⟨_,_,t⟩; exact t.1
#print axioms exact_traffic
end Corner
