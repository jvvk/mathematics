import Slices
namespace Corner
open Finset
variable {w : Pattern} {s : Finset Site} {o : Site}
def Exc (X : ℤ → ℤ) (a c h : ℤ) : Prop :=
  a+1 < c ∧ X c = X a ∧
  (∀ j, a < j → j < c → X a < X j ∧ X j ≤ X a + h) ∧
  ∃ j, a < j ∧ j < c ∧ X j = X a + h

lemma alt_parity (w : Pattern) (b : Bool) (i : ℤ) : altitude w b i % 2 = i % 2 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have u := alt_step w b (↑n+1)
    rw [add_sub_cancel_right] at u
    have t := dx_cases w b (↑n+1)
    omega
  | pred n ih =>
    have u := alt_step w b (-↑n)
    have t := dx_cases w b (-↑n)
    omega
lemma level_even (w : Pattern) (o : Site) : level w o % 2 = 0 := by
  rw [level,foot_value]
  have u := alt_parity w true o.1
  have v := alt_parity w false o.2
  have a := dx_cases w false o.2
  unfold dx sign
  cases h : w (true,o.1) <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
    split_ifs <;> omega
lemma walk_parity {d : ℤ} (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (i : ℤ) :
    walk w d b i % 2 = i % 2 := by
  have h := alt_parity w b i
  rcases hd with rfl|rfl <;> unfold walk <;> omega
def compatible (d : ℤ) (a : Bool → ℤ) (h : ℤ) : Prop :=
  (a true + a false + h) % 2 = if d = 1 then 0 else 1
def Pair (w : Pattern) (d : ℤ) (a c : Bool → ℤ) (h : ℤ) : Prop :=
  (d = 1 ∨ d = -1) ∧ compatible d a h ∧ 0 < h ∧
    ∀ b, Exc (walk w d b) (a b) (c b) h
def height (w : Pattern) (s : Finset Site) (o : Site) (f : Frame s) :=
  offset w s o - walk w (direction w s o) true (f.lo true) -
    walk w (direction w s o) false (f.lo false)
lemma dir_cases (w : Pattern) (s : Finset Site) (o : Site) :
    direction w s o = 1 ∨ direction w s o = -1 := by unfold direction; split <;> omega
theorem Loop.pair (l : Loop w s o) (f : Frame s) :
    Pair w (direction w s o) f.lo f.hi (height w s o f) := by
  let X := walk w (direction w s o)
  let h := height w s o f
  have hdef (b : Bool) : h = offset w s o - X b (f.lo b) - X (!b) (f.lo (!b)) := by
    cases b <;> simp only [h,height,X,Bool.not_true,Bool.not_false]; ring
  have both (b : Bool) : Exc (X b) (f.lo b) (f.hi b) h := by
    obtain ⟨y,_,_,_,r,t,high⟩ := l.peak f b
    have p := l.peak f (!b)
    simp only [Bool.not_not] at p
    obtain ⟨x,xl,xr,mx,eq,_,_⟩ := p
    have u := hdef b
    unfold X at *
    refine ⟨f.width l.hc b,by omega,?_,x,xl,xr,by omega⟩
    intro j jl jr
    have := high j jl jr
    have := mx j jl jr
    omega
  have hd := dir_cases w s o
  refine ⟨hd,?_,?_,both⟩
  · have u := walk_parity hd w true (f.lo true)
    have v := walk_parity hd w false (f.lo false)
    have k := level_even w o
    unfold compatible height
    by_cases g : tint w s o = 0 <;>
      simp only [offset,direction,g,ite_false,ite_true] at u v ⊢ <;> norm_num <;> omega
  · obtain ⟨_,_,m,j,a,b,c⟩ := both true
    have := m j a b
    change 0 < h
    omega
#print axioms Loop.pair
end Corner
