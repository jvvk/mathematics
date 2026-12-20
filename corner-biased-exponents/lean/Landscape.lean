import Conclusions
open Finset
namespace Corner
/-- A ray consists of a family of lines and a choice of sign. -/
abbrev Ray := Bool × Bool
def line (r : Ray) (n : ℕ) : Line := (r.1, if r.2 then (n:ℤ)+1 else -(n:ℤ))
lemma line_inj {r s : Ray} {i j : ℕ} (h : line r i = line s j) : r = s ∧ i = j := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  cases b <;> cases d <;> simp [line] at h ⊢ <;> first | exact h | omega
def sign (b : Bool) : ℤ := if b then 1 else -1
def increment (w : Pattern) (r : Ray) (n : ℕ) : ℤ :=
  if n%2=0 then sign (w (line r n)) else -sign (w (line r n))
def trail (w : Pattern) (r : Ray) (n : ℕ) := ∑ i ∈ range n, increment w r i
def altitude (w : Pattern) (b : Bool) (j : ℤ) :=
  if 0 ≤ j then trail w (b,true) j.natAbs else trail w (b,false) j.natAbs
def dx (w : Pattern) (b : Bool) (j : ℤ) :=
  if j%2=1 then sign (w (b,j)) else -sign (w (b,j))

lemma step_size (w : Pattern) (r : Ray) (n : ℕ) :
    -1 ≤ increment w r n ∧ increment w r n ≤ 1 := by unfold increment sign; split_ifs <;> omega
@[simp] lemma trail_zero (w : Pattern) (r : Ray) : trail w r 0 = 0 := by simp [trail]
@[simp] lemma altitude_zero (w : Pattern) (b : Bool) : altitude w b 0 = 0 := by simp [altitude]
lemma trail_step (w : Pattern) (r : Ray) (n : ℕ) :
    trail w r (n+1) = trail w r n + increment w r n := sum_range_succ _ _
lemma trail_le (w : Pattern) (r : Ray) (n : ℕ) :
    -(n:ℤ) ≤ trail w r n ∧ trail w r n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [trail_step]; have := step_size w r n; omega
lemma pair_step (w : Pattern) (r : Ray) (n : ℕ) :
    trail w r (2*(n+1)) = trail w r (2*n)+sign (w (line r (2*n)))-sign (w (line r (2*n+1))) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,trail_step,trail_step]
  simp [increment,Nat.add_mod,sub_eq_add_neg]
lemma alt_pos (w : Pattern) (b : Bool) (n : ℕ) : altitude w b n = trail w (b,true) n := by
  simp [altitude]
lemma alt_neg (w : Pattern) (b : Bool) (n : ℕ) : altitude w b (-n) = trail w (b,false) n := by
  by_cases hn : n=0
  · simp [hn]
  rw [altitude,ite_eq_right (by omega : ¬0 ≤ -(n:ℤ)),Int.natAbs_neg,Int.natAbs_natCast]
lemma alt_step (w : Pattern) (b : Bool) (j : ℤ) :
    altitude w b j - altitude w b (j-1) = dx w b j := by
  by_cases h : 0 < j
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = (n:ℤ)+1 := ⟨(j-1).toNat,by omega⟩
    rw [add_sub_cancel_right,←Nat.cast_succ,alt_pos,alt_pos,trail_step]
    simp only [increment,line,dx,Nat.cast_succ,ite_true]
    split_ifs <;> omega
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, j = -(n:ℤ) := ⟨(-j).toNat,by omega⟩
    rw [show -(n:ℤ)-1 = -((n+1:ℕ):ℤ) by omega,alt_neg,alt_neg,trail_step]
    simp only [increment,line,dx,Bool.false_eq_true,ite_false]
    split_ifs <;> omega
def foot (b : Bool) (j : ℤ) := min j (partner b j)
lemma foot_pair (b : Bool) (j : ℤ) : foot b (partner b j) = foot b j := by
  rw [foot,partner_sq,min_comm]; rfl
lemma foot_value (w : Pattern) (b : Bool) (a : Bool) (j : ℤ) :
    altitude w b (foot a j) = altitude w b j -
    (if j%2 = (if a then 0 else 1) then 0 else dx w b j) := by
  have t := alt_step w b j
  unfold foot partner
  by_cases e : j%2 = (if a then 0 else 1)
  · rw [ite_eq_left e,ite_eq_left e,min_eq_left (by omega : j ≤ j+1)]; omega
  · rw [ite_eq_right e,ite_eq_right e,min_eq_right (by omega : j-1 ≤ j)]; omega
def score (w : Pattern) (x : Site) := altitude w true x.1 + altitude w false x.2
def level (w : Pattern) (x : Site) :=
  altitude w true x.1 + altitude w false (foot (w (true,x.1)) x.2) - max 0 (dx w true x.1)
lemma level_h (w : Pattern) (x : Site) :
    level w x = altitude w true (foot (w (false,x.2)) x.1) + altitude w false x.2 -
      max 0 (dx w false x.2) := by
  rw [level,foot_value,foot_value]
  unfold dx sign
  cases h : w (true,x.1) <;> cases g : w (false,x.2) <;>
    simp only [Bool.false_eq_true,ite_true,ite_false] <;> split_ifs <;> omega
lemma level_edge (w : Pattern) (x y : Site) (h : edge w x y) :
    level w x = level w y := by
  rcases h with rfl|rfl
  · simp [level,vertical,foot_pair]
  · rw [level_h,level_h w (horizontal w x)]
    simp [horizontal,foot_pair]
lemma level_component {w : Pattern} {x y : Site} (h : y ∈ component w x) :
    level w y = level w x := by
  obtain ⟨n,h⟩ := h
  induction n generalizing y with
  | zero => change y=x at h; rw [h]
  | succ n ih =>
    rcases h with a|⟨z,hz,e⟩
    · exact ih a
    · exact (level_edge w _ _ e).symm.trans (ih hz)
lemma level_close (w : Pattern) (x : Site) :
    score w x - 2 ≤ level w x ∧ level w x ≤ score w x + 1 := by
  rw [level,foot_value]
  unfold score dx sign
  split_ifs <;> omega
#print axioms level_component
end Corner

