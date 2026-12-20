import Families
import Diameter
open MeasureTheory Set
noncomputable section
namespace Corner
def loopAt (d H : ℤ) (a : Bool → ℤ) := {w : Pattern |
  ∃ (s : Finset Site) (x : Site) (f : Frame s), Loop w s x ∧ f.lo = a ∧
    direction w s x = d ∧ height w s x f = H}
lemma loopAt_iff (w : Pattern) (d H : ℤ) (a : Bool → ℤ) :
    w ∈ loopAt d H a ↔ ∃ c, Pair w d a c H := by
  constructor
  · rintro ⟨s,x,f,l,rfl,rfl,rfl⟩
    exact ⟨_,l.pair f⟩
  · rintro ⟨c,p⟩
    obtain ⟨s,⟨⟨x,l⟩,f,rfl,rfl⟩⟩ := p.exists_spanning
    have k := (l.pair f).unique p
    exact ⟨s,x,f,l,rfl,k.1,k.2⟩
lemma loopAt_eq {d H : ℤ} (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    {a : Bool → ℤ} (u : compatible d a H) :
    loopAt d H a = excursionEvent true d H (a true) ∩ excursionEvent false d H (a false) := by
  ext w
  rw [loopAt_iff]
  constructor
  · rintro ⟨c,p⟩
    exact ⟨⟨_,p.2.2.2 true⟩,⟨_,p.2.2.2 false⟩⟩
  · rintro ⟨⟨x,b⟩,⟨y,k⟩⟩
    exact ⟨fun i => if i then x else y,hd,u,hh,fun i => by cases i; exact k; exact b⟩
theorem loop_probability (p q : Bias) {d H : ℤ} (hd : d = 1 ∨ d = -1) (hh : 0 < H)
    (a : Bool → ℤ) :
    (law p q).real (loopAt d H a) =
    if (a true+a false+H)%2 = (if d=1 then 0 else 1) then
      excursionMass (effective p q true d (a true)) H *
      excursionMass (effective p q false d (a false)) H else 0 := by
  by_cases e : (a true+a false+H)%2 = (if d=1 then 0 else 1)
  · rw [ite_eq_left e,loopAt_eq hd hh (a:=a) e,pair_probability p q hd hh]
  · rw [ite_eq_right e]
    have z : loopAt d H a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w h
      obtain ⟨c,k⟩ := (loopAt_iff _ _ _ _).mp h
      exact e k.2.1
    simp [z]
#print axioms loop_probability
end Corner
