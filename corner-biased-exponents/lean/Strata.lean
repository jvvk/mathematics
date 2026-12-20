import Excursion
namespace Corner
variable {w : Pattern} {d h : ℤ} {a c : Bool → ℤ}
def stratum (w : Pattern) (d : ℤ) (z : Site) := if d = 1 then level w z else -level w z - 1
def threshold (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h : ℤ) :=
  walk w d true (a true) + walk w d false (a false) + h
def low (w : Pattern) (d : ℤ) (b : Bool) (x : ℤ) :=
  min (walk w d b x) (walk w d b (x-1))
lemma threshold_flip (w : Pattern) (d : ℤ) (a : Bool → ℤ) (h : ℤ) (b : Bool) :
    threshold w d a h = walk w d b (a b) + walk w d (!b) (a (!b)) + h := by
  cases b <;> simp [threshold,add_comm]
lemma Pair.par (p : Pair w d a c h) :
    threshold w d a h % 2 = if d = 1 then 0 else 1 := by
  have x := walk_parity p.1 w true (a true)
  have y := walk_parity p.1 w false (a false)
  have u := p.2.1
  unfold threshold
  unfold compatible at u
  split_ifs at * <;> omega
lemma stratum_eq (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (x y : ℤ) :
    stratum w d (view b (x,y)) =
      low w d b x + walk w d (!b) (foot (w (b,x)) y) := by
  have t : level w (view b (x,y)) =
      altitude w b x + altitude w (!b) (foot (w (b,x)) y) - max 0 (dx w b x) := by
    cases b
    · rw [level_h]; simp [view,add_comm]
    · rfl
  unfold stratum low walk
  rw [t]
  have u := alt_step w b x
  have e := dx_cases w b x
  rcases hd with rfl|rfl <;> norm_num <;> omega
lemma cross_parity (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (x y : ℤ) :
    partner (w (b,x)) y = y+1 ↔
    (low w d b x + walk w d (!b) y) % 2 = (if d = 1 then 0 else 1) := by
  have t := alt_step w b x
  have u := alt_parity w b x
  have v := alt_parity w (!b) y
  unfold low walk partner
  unfold dx sign at t
  rcases hd with rfl|rfl <;> cases e : w (b,x) <;>
    simp only [e,ite_true,ite_false,Bool.false_eq_true] at t ⊢ <;> split_ifs <;> first | assumption | contradiction | omega
lemma Pair.bar (p : Pair w d a c h) (b : Bool) (x y : ℤ) :
    low w d b x + walk w d (!b) y = threshold w d a h ↔
    partner (w (b,x)) y = y+1 ∧ stratum w d (view b (x,y)) = threshold w d a h := by
  rw [stratum_eq p.1]
  constructor
  · intro e
    have r := (cross_parity p.1 w b x y).mpr (by rw [e,p.par])
    exact ⟨r,by rw [foot,r,min_eq_left (by omega : y ≤ y+1)]; exact e⟩
  · rintro ⟨r,t⟩
    rw [foot,r,min_eq_left (by omega : y ≤ y+1)] at t; exact t
lemma walk_step (hd : d = 1 ∨ d = -1) (w : Pattern) (b : Bool) (x : ℤ) :
    walk w d b x = walk w d b (x-1) + 1 ∨ walk w d b x = walk w d b (x-1) - 1 := by
  have t := alt_step w b x
  have u := dx_cases w b x
  unfold walk
  rcases hd with rfl|rfl <;> omega
lemma Pair.low_range (p : Pair w d a c h) (b : Bool) (x : ℤ) (u : a b < x) (v : x ≤ c b) :
    low w d b x < walk w d b (a b) + h ∧
    (low w d b x = walk w d b (a b) ↔ x = a b+1 ∨ x = c b) := by
  have g := p.2.2.1
  obtain ⟨t,r,m,_⟩ := p.2.2.2 b
  have e := walk_step p.1 w b x
  unfold low
  by_cases k : x = a b+1
  · subst x; rw [add_sub_cancel_right]; have := m _ (by omega) t; omega
  by_cases l : x = c b
  · subst x; have := m (c b-1) (by omega) (by omega); omega
  have := m x u (by omega)
  have := m (x-1) (by omega) (by omega)
  omega
#print axioms Pair.bar
end Corner
