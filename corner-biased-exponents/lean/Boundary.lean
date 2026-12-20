import Orientation
open Finset
namespace Corner
set_option maxHeartbeats 1200000
structure Loop (w : Pattern) (s : Finset Site) (o : Site) : Prop where
  hc : closed w s
  mem : ∀ z, z ∈ s ↔ z ∈ component w o
variable {w : Pattern} {s : Finset Site} {o : Site}
lemma loop_of_finite (h : (component w o).Finite) : Loop w h.toFinset o := by
  constructor
  · intro x hx y e
    obtain ⟨n,t⟩ := h.mem_toFinset.mp hx
    exact h.mem_toFinset.mpr ⟨n+1,Or.inr ⟨x,t,e⟩⟩
  · exact fun _ => h.mem_toFinset
def direction (w : Pattern) (s : Finset Site) (o : Site) : ℤ :=
  if tint w s o = 0 then -1 else 1
def offset (w : Pattern) (s : Finset Site) (o : Site) : ℤ :=
  if tint w s o = 0 then -level w o - 1 else level w o
def walk (w : Pattern) (d : ℤ) (b : Bool) (x : ℤ) := d * altitude w b x
lemma flip_shade (s : Finset Site) (b : Bool) (x y : ℤ) :
    shadeB s (!b) y x = shadeB s b x y := by cases b <;> rfl
lemma dx_cases (w : Pattern) (b : Bool) (x : ℤ) : dx w b x = 1 ∨ dx w b x = -1 := by
  unfold dx sign; split_ifs <;> omega
lemma bit_split (a b : Bit) (h : a ≠ b) :
    a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = 0 := by revert a b; decide
lemma Loop.boundary (l : Loop w s o) (b : Bool) (x y : ℤ)
    (e : shadeB s b x y ≠ shadeB s b (x-1) y) :
    let f := walk w (direction w s o)
    let H := offset w s o
    f b x + f (!b) y = H + (if shadeB s b x y = 0 then 0 else 1) ∧
    f b (x-1) + f (!b) y = H + (if shadeB s b (x-1) y = 0 then 0 else 1) := by
  have t := cross_bound l.hc b x y
  split at t
  case isFalse => exact (e (sub_eq_zero.mp t)).elim
  case isTrue a =>
    have m := level_component ((l.mem _).mp a.1)
    have n := tint_component l.hc l.mem a.1
    have u : foot (w (b,x)) y = y := by
      rw [foot,a.2,min_eq_left (by omega : y ≤ y+1)]
    have r : altitude w b x + altitude w (!b) y - max 0 (dx w b x) = level w o ∧
        shadeB s b (side (dx w b x) x) y = tint w s o := by
      cases b
      · rw [level_h] at m
        rw [tint_h l.hc a.1] at n
        simp [view,u,add_comm] at m n
        exact ⟨by simpa [add_comm] using m,n⟩
      · simp [level,tint,view,u] at m n
        exact ⟨m,n⟩
    obtain ⟨r1,r2⟩ := r
    have k := alt_step w b x
    simp only [walk,direction,offset,←r2,side]
    rcases dx_cases w b x with g|g <;>
      rcases bit_split _ _ e with ⟨p,q⟩|⟨p,q⟩ <;>
      simp [p,q,g] at k r1 ⊢ <;> omega
#print axioms Loop.boundary
end Corner
