import Passage
open Set MeasureTheory
noncomputable section
namespace Corner
variable {p q : Bias} {s : Pins} {d i H a : ℤ} {b : Bool}
def marginal (p q : Bias) (b : Bool) := if b then p.val else q.val
def effective (p q : Bias) (b : Bool) (d a : ℤ) :=
  if (a%2=0 ↔ d=1) then marginal p q b else 1 - marginal p q b
lemma effective_ok (p q : Bias) (b : Bool) (d a : ℤ) :
    0 < effective p q b d a ∧ effective p q b d a < 1 := by
  have u : 0 < marginal p q b ∧ marginal p q b < 1 := by
    unfold marginal; split; exact p.property; exact q.property
  unfold effective; split <;> constructor <;> linarith
def gain (d a : ℤ) (v : Bool) := d * (if (a+1)%2=1 then sign v else -sign v)
lemma gain_cases (hd : d=1 ∨ d= -1) (a : ℤ) (v : Bool) :
    gain d a v = 1 ∨ gain d a v = -1 := by
  unfold gain sign; rcases hd with rfl|rfl <;> split_ifs <;> omega
lemma gain_step (w : Pattern) (b : Bool) (d a : ℤ) :
    walk w d b (a+1) = walk w d b a + gain d a (w (b,a+1)) := by
  have t := alt_step w b (a+1)
  rw [add_sub_cancel_right] at t
  unfold walk
  rw [show altitude w b (a+1) = altitude w b a + dx w b (a+1) by omega,mul_add]; rfl
lemma gain_update (hd : d=1 ∨ d= -1) (p q : Bias) (b : Bool) (a i : ℤ)
    (f : ℤ → ℝ) :
    marginal p q b * f (i+gain d a true) + (1-marginal p q b) * f (i+gain d a false) =
    upProb (effective p q b d (a-i)) i * f (i+1) +
    (1-upProb (effective p q b d (a-i)) i) * f (i-1) := by
  have e : (a+1)%2=1 ↔ a%2=0 := by omega
  rcases hd with rfl|rfl <;> by_cases u : a%2=0 <;> by_cases v : i%2=0
  all_goals
    have k : (a-i)%2=0 ↔ (a%2=0 ↔ i%2=0) := by omega
    simp only [effective,upProb,gain,sign,e,k,u,v]; norm_num [sub_eq_add_neg] <;> ring
def ahead (s : Pins) (b : Bool) (a : ℤ) := ∀ j, a < j → (b,j) ∉ s.seen
def advance (b : Bool) (d H : ℤ) : ℕ → ℤ → ℤ → Set Pattern
  | 0,_,i => { _w : Pattern | H ≤ i }
  | t+1,a,i => if H ≤ i then univ else if i ≤ 0 then ∅ else
    {w | w ∈ advance b d H t (a+1) (i+gain d a (w (b,a+1)))}
lemma advance_meas (b : Bool) (d H : ℤ) (t : ℕ) (a i : ℤ) :
    MeasurableSet (advance b d H t a i) := by
  induction t generalizing a i with
  | zero => rw [advance]; exact MeasurableSet.const _
  | succ t ih =>
    rw [advance]
    split_ifs
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    have e : {w : Pattern | w ∈ advance b d H t (a+1) (i+gain d a (w (b,a+1)))} =
        ⋃ v : Bool, {w : Pattern | w (b,a+1) = v} ∩ advance b d H t (a+1) (i+gain d a v) := by
      ext; simp
    rw [e]
    exact MeasurableSet.iUnion fun v =>
      (measurableSet_eq_fun (measurable_pi_apply _) measurable_const).inter (ih _ _)
#print axioms gain_update
end Corner
