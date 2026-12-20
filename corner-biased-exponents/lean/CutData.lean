import LegJoin
open Set MeasureTheory
noncomputable section
namespace Corner.Duration
structure Cut where
  d : ℤ
  H : ℕ
  a : ℤ
  c : ℤ
  z : ℤ
  y : ℤ
  deriving Countable
namespace Cut
def tip (f : Cut) (l : Bool) (n : ℕ) : ℤ := if l then f.z+n+1 else f.z-n-1
def start (f : Cut) (b l : Bool) (n : ℕ) : Bounds :=
  fun i => if i=b then f.a else low l (f.tip l n) f.z
def stop (f : Cut) (b l : Bool) (n : ℕ) : Bounds :=
  fun i => if i=b then f.c else high l (f.tip l n) f.z
def seen (s : Finset Site) (o : Option Site) : Prop := ∀ x, o=some x → x ∈ s
def ticket (f : Cut) (b l : Bool) (n : ℕ) (o : Option Site) :=
  {w : Pattern | Pair w f.d (f.start b l n) (f.stop b l n) f.H ∧
    Peak w f.d (f.start b l n) (f.stop b l n) f.H (!b) f.y ∧
    w ∈ leg b l f.d f.H (f.tip l n) f.y ∧
    ∃ s, Spans w (f.start b l n) (f.stop b l n) s ∧ seen s o}
lemma ticket_meas (f : Cut) (b l : Bool) (n : ℕ) (o : Option Site) :
    MeasurableSet (f.ticket b l n o) := by
  let a := f.start b l n
  let c := f.stop b l n
  have u : MeasurableSet {w : Pattern | Peak w f.d a c f.H (!b) f.y} :=
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_eq_fun (walk_meas ..) ((walk_meas ..).add measurable_const)))
  have g : f.ticket b l n o = (⋃ s, boxEvent f.d f.H a c s ∩ {_w : Pattern | seen s o}) ∩
      {w : Pattern | Peak w f.d a c f.H (!b) f.y} ∩ leg b l f.d f.H (f.tip l n) f.y := by
    ext w
    simp only [ticket,boxEvent,mem_inter_iff,mem_iUnion,mem_ofPred_eq,a,c]
    constructor
    · rintro ⟨p,e,h,s,m,r⟩; exact ⟨⟨⟨s,⟨p,m⟩,r⟩,e⟩,h⟩
    · rintro ⟨⟨⟨s,⟨p,m⟩,r⟩,e⟩,h⟩; exact ⟨p,e,h,s,m,r⟩
  rw [g]
  exact ((MeasurableSet.iUnion fun _ => (box_meas ..).inter (MeasurableSet.const _)).inter u).inter
    (leg_meas ..)
end Cut
end Corner.Duration

