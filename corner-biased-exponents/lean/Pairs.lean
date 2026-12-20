import Smoothing
open Set MeasureTheory
noncomputable section
namespace Corner.Bands
def rate (p q : Bias) (b : Bool) := marginal p q b * (1-marginal p q b)
lemma rate_bounds (p q : Bias) (b : Bool) : 0 < rate p q b ∧ rate p q b ≤ 1 := by
  have t : 0 < marginal p q b ∧ marginal p q b < 1 := by cases b; exact q.property; exact p.property
  unfold rate
  exact ⟨mul_pos t.1 (by linarith),by nlinarith⟩
def pairPin (s : Pins) (b : Bool) (x : ℤ) (u v : Bool) :=
  (s.add (b,x+1) u).add (b,x+2) v
lemma ahead_pair {s : Pins} {b : Bool} {x : ℤ} (h : ahead s b x) (u v : Bool) :
    ahead (pairPin s b x u v) b (x+2) := by
  simpa [pairPin,show x+1+1=x+2 by omega] using still_ahead (still_ahead h u) v
lemma pin_change {s : Pins} {b : Bool} {x : ℤ} {u v : Bool} {w : Pattern}
    (h : ahead s b x) (e : x%2=0) (t : w ∈ (pairPin s b x u v).area) :
    w ∈ s.area ∧ altitude w b (x+2) = altitude w b x+2*jump u v := by
  have k := still_ahead h u
  have r : (b,x+2) ∉ (s.add (b,x+1) u).seen := k _ (by omega)
  obtain ⟨a,c⟩ := (Pins.split r v w).mp t
  obtain ⟨l,d⟩ := (Pins.split (h (x+1) (by omega)) u w).mp a
  have f := alt_step w b (x+1)
  have g := alt_step w b (x+2)
  simp only [dx,c,d,show (x+1)%2=1 by omega,show (x+2)%2≠1 by omega,ite_true,ite_false,
    add_sub_cancel_right,show x+2-1=x+1 by omega] at f g
  refine ⟨l,?_⟩
  cases u <;> cases v <;> simp [sign,jump] at f g ⊢ <;> omega
lemma cap_pair {p q : Bias} {D : Set Pattern} {s : Pins} {b : Bool} {x : ℤ}
    (m : MeasurableSet D) (h : ahead s b x) (f : ℝ → ℝ) (z : ℝ)
    (g : ∀ u v, Cap p q D (pairPin s b x u v) (f (z + 2*jump u v))) :
    Cap p q D s (avg (rate p q b) f z) := by
  have t (u : Bool) : (b,x+2) ∉ (s.add (b,x+1) u).seen := still_ahead h u _ (by omega)
  have y (u : Bool) := cap_step m (t u) (g u true) (g u false)
  apply cap_weaken (cap_step m (h (x+1) (by omega)) (y true) (y false))
  simp [jump,biasAt,marginal,rate,avg,sub_eq_add_neg]
  split <;> ring_nf <;> exact le_rfl
#print axioms cap_pair
end Corner.Bands

