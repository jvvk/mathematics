import SawBound.Vertical
noncomputable section
namespace SawBound
variable {k t : ℕ} {p : Port} {a b c d : Word}

theorem forced_left (h : LeftOK 1 p a c) (len : a.length + (c.length+1) = p.2.2.val + 3) :
    a = [Step.E] ∧ c = leftWire p := by
  obtain ⟨y,ea,ec,_⟩ := h
  have ha : a ≠ [] := by rintro rfl; have e := congrArg Prod.fst ea; simp at e
  have hl := List.length_pos_of_ne_nil ha
  have hu := line_unique c (1,y+dy p) p.1 (p.2.2.val+1) (congrArg Prod.snd ec)
  refine ⟨?_,hu.2 (by omega)⟩
  obtain ⟨s,rfl⟩ := List.length_eq_one_iff.mp (show a.length = 1 by omega)
  cases s <;> simp [dest_cons,stepAt,Step.delta] at ea ⊢

theorem forced_right (g : RightOK 1 p b d) (len : b.length+1 + (d.length+1) = p.2.1.val+3) :
    b = rightWire p ∧ d = [] := by
  have hu := line_unique b (1,0) p.1 (p.2.1.val+1) (by rw [g.1];simp; rfl)
  exact ⟨hu.2 (by omega),List.length_eq_zero_iff.mp (by omega)⟩

abbrev WestData (k : ℕ) (p : Port) := {z : Word × Word // LeftOK k p z.1 z.2}
abbrev EastData (t : ℕ) (p : Port) := {z : Word × Word // RightOK t p z.1 z.2}

def fullMap (ht : 1 ≤ t) (z : WestData k p × EastData t p) : Whole k t p :=
  ⟨alt z.1.val.1 z.2.val.1 z.1.val.2 z.2.val.2, make_whole z.1.property z.2.property ht⟩

theorem full_bij (hk : 1 ≤ k) (ht : 1 ≤ t) (p : Port) :
    Function.Bijective (fullMap (k := k) (p := p) ht) := by
  constructor
  · intro z w e
    have h := alt_unique z.1.property z.2.property w.1.property w.2.property
      (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext (Prod.ext h.1 h.2.1)) (Subtype.ext (Prod.ext h.2.2.1 h.2.2.2))
  · intro w
    obtain ⟨a,b,c,d,he,h,g⟩ := dissect w hk ht
    exact ⟨(⟨(a,c),h⟩,⟨(b,d),g⟩),Subtype.ext he.symm⟩

def westMap (z : WestData k p) : LeftHalf k p :=
  let w := make_whole (t := 1) z.property (right_wire p) le_rfl
  ⟨alt z.val.1 (rightWire p) z.val.2 [],w.1,w.2,by
    change occupancy (alt z.val.1 (rightWire p) z.val.2 []) (k+1) = _
    rw [length_high z.property (right_wire p)]
    simp [rightWire,straight,lineSteps]⟩

def eastMap (ht : 1 ≤ t) (z : EastData t p) : RightHalf t p :=
  let w := make_whole (k := 1) (left_wire p) z.property ht
  ⟨alt [Step.E] z.val.1 (leftWire p) z.val.2,w.1,w.2,by
    change occupancy (alt [Step.E] z.val.1 (leftWire p) z.val.2) 1 = _
    rw [length_low (left_wire p) z.property]
    simp [leftWire,straight,lineSteps]
    omega⟩

theorem west_bij (hk : 1 ≤ k) (p : Port) : Function.Bijective (westMap (k := k) (p := p)) := by
  constructor
  · intro z w e
    have h := alt_unique (t := 1) z.property (right_wire p) w.property (right_wire p)
      (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext h.1 h.2.1)
  · rintro ⟨w,hb,ho,hl⟩
    obtain ⟨a,b,c,d,he,h,g⟩ := dissect (p := p) ⟨w,hb,ho⟩ hk (le_refl 1)
    change w = alt a b c d at he
    change occupancy w (k+1) = _ at hl
    rw [he,length_high h g] at hl
    obtain ⟨rfl,rfl⟩ := forced_right g hl
    exact ⟨⟨(a,c),h⟩,Subtype.ext he.symm⟩

theorem east_bij (ht : 1 ≤ t) (p : Port) : Function.Bijective (eastMap (p := p) ht) := by
  constructor
  · intro z w e
    have h := alt_unique (k := 1) (left_wire p) z.property (left_wire p) w.property
      (congrArg Subtype.val e)
    exact Subtype.ext (Prod.ext h.2.2.1 h.2.2.2)
  · rintro ⟨w,hb,ho,hl⟩
    obtain ⟨a,b,c,d,he,h,g⟩ := dissect (p := p) ⟨w,hb,ho⟩ (le_refl 1) ht
    change w = alt a b c d at he
    change occupancy w 1 = _ at hl
    rw [he,length_low h g] at hl
    obtain ⟨rfl,rfl⟩ := forced_left h hl
    exact ⟨⟨(b,d),g⟩,Subtype.ext he.symm⟩
end SawBound
