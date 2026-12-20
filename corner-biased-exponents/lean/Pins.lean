import Walls
noncomputable section
namespace Corner
open Set MeasureTheory ProbabilityTheory

structure Pins where
  seen : Finset Line
  bit : Pattern
def Pins.area (s : Pins) := {w : Pattern | ∀ i ∈ s.seen, w i = s.bit i}
def Pins.add (s : Pins) (i : Line) (b : Bool) : Pins :=
  ⟨insert i s.seen,Function.update s.bit i b⟩
def Pins.blank : Pins := ⟨∅,fun _ => false⟩
lemma Pins.meas (s : Pins) : MeasurableSet s.area := by
  change MeasurableSet (Set.pi (s.seen : Set Line) (fun i => {s.bit i}))
  exact MeasurableSet.pi (Finset.countable_toSet _) (by intros; measurability)
lemma Pins.split {s : Pins} {i : Line} (h : i ∉ s.seen) (b : Bool) (w : Pattern) :
    w ∈ (s.add i b).area ↔ w ∈ s.area ∧ w i = b := by
  constructor
  · intro a
    refine ⟨fun j hj => ?_,?_⟩
    · have ne : j ≠ i := by rintro rfl; contradiction
      simpa [add,ne] using a j (Finset.mem_insert_of_mem hj)
    · simpa [add] using a i (Finset.mem_insert_self ..)
  · rintro ⟨a,e⟩ j hj
    rcases Finset.mem_insert.mp hj with eq|t
    · subst j; simp [add,e]
    · have ne : j ≠ i := by rintro rfl; contradiction
      simp [add,ne,a j t]

variable {p q : Bias}
lemma Pins.measure (p q : Bias) (s : Pins) :
    (law p q).real s.area = ∏ i ∈ s.seen, (coin p q i).real {s.bit i} := by
  unfold area Measure.real
  rw [cylinder,ENNReal.toReal_prod]
lemma Pins.mass_add (p q : Bias) {s : Pins} {i : Line} (h : i ∉ s.seen) (b : Bool) :
    (law p q).real (s.add i b).area =
      (if b then (biasAt p q i).val else 1-(biasAt p q i).val)*(law p q).real s.area := by
  rw [measure,measure]
  simp only [add,Finset.prod_insert h,Function.update_self]
  congr 1
  · unfold coin
    rw [bernoulliMeasure_real_apply _ (MeasurableSet.singleton b)]
    cases b <;> simp [unitInterval.toNNReal,chance] <;> rfl
  · apply Finset.prod_congr rfl
    intro j hj
    have ne : j ≠ i := by rintro rfl; contradiction
    rw [Function.update_of_ne ne]

def Cap (p q : Bias) (D : Set Pattern) (s : Pins) (b : ℝ) :=
  (law p q).real (D ∩ s.area) ≤ b*(law p q).real s.area
lemma cap_step {D : Set Pattern} (hd : MeasurableSet D) {s : Pins} {i : Line} (h : i ∉ s.seen)
    {a b : ℝ} (he : Cap p q D (s.add i true) a) (ho : Cap p q D (s.add i false) b) :
    Cap p q D s ((biasAt p q i).val*a+(1-(biasAt p q i).val)*b) := by
  have e : D ∩ s.area = (D ∩ (s.add i true).area) ∪ (D ∩ (s.add i false).area) := by
    ext w
    simp only [mem_inter_iff,mem_union,Pins.split h]
    cases w i <;> simp
  have k : Disjoint (D ∩ (s.add i true).area) (D ∩ (s.add i false).area) := by
    exact Set.disjoint_left.mpr fun w h₁ h₂ => by
      have a₁ := ((Pins.split h true w).mp h₁.2).2
      have a₂ := ((Pins.split h false w).mp h₂.2).2
      simp_all
  unfold Cap at *
  rw [e,measureReal_union k (hd.inter (Pins.meas _))]
  rw [Pins.mass_add p q h] at he ho
  simp only [ite_true,Bool.false_eq_true,ite_false] at he ho
  linarith
lemma cap_weaken {D : Set Pattern} {s : Pins} {a b : ℝ} (ha : Cap p q D s a) (h : a ≤ b) :
    Cap p q D s b := ha.trans (mul_le_mul_of_nonneg_right h measureReal_nonneg)
def θ (p q : Bias) (r : Ray) : ℝ := if r.1 then p.val else q.val
lemma θ_bounds (p q : Bias) (r : Ray) : 0 < θ p q r ∧ θ p q r < 1 := by
  unfold θ; split; exact p.property; exact q.property
def fork (s : Pins) (r : Ray) (n : ℕ) (u v : Bool) :=
  (s.add (line r (2*n)) u).add (line r (2*n+1)) v
def jump (u v : Bool) : ℤ := if u then if v then 0 else 1 else if v then -1 else 0
lemma cap_fork {D : Set Pattern} (hd : MeasurableSet D) {s : Pins} {r : Ray} {n : ℕ}
    (h : ∀ i, 2*n ≤ i → line r i ∉ s.seen) {f : ℤ → ℝ}
    (g : ∀ u v, Cap p q D (fork s r n u v) (f (jump u v))) :
    Cap p q D s (f 0+θ p q r*(1-θ p q r)*(f 1+f (-1)-2*f 0)) := by
  have t (u : Bool) : line r (2*n+1) ∉ (s.add (line r (2*n)) u).seen := by
    intro a
    rcases Finset.mem_insert.mp a with b|b
    · have := (line_inj b).2; omega
    · exact h _ (by omega) b
  have b (u : Bool) := cap_step hd (t u) (g u true) (g u false)
  apply cap_weaken (cap_step hd (h _ le_rfl) (b true) (b false))
  simp [jump,biasAt,line,θ]
  split <;> ring_nf <;> exact le_rfl
end Corner

