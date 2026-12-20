import RandomCenter
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Corner.Bands
variable {p q : Bias} {s t : Set Line} {E : Set Pattern} {F G : Pattern → ℝ≥0∞} {a b : ℝ}
def flag (D : Set Pattern) := D.indicator (fun _ => (1:ℝ≥0∞))
lemma flag_cost (p q : Bias) (m : MeasurableSet E) (k : depends E s)
    (z : (law p q).real E ≤ a) : Cost p q s (flag E) a := by
  refine ⟨measureReal_nonneg.trans z,measurable_const.indicator m,?_,?_⟩
  · intro w v h
    by_cases e : w ∈ E
    · rw [flag,indicator_of_mem e,indicator_of_mem ((k w v h).mp e)]
    · rw [flag,indicator_of_notMem e,indicator_of_notMem (mt (k w v h).mpr e)]
  · rw [flag,lintegral_indicator_const m,one_mul,←ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal z
lemma Cost.scale (u : Cost p q s F a) (k : 0 ≤ b) :
    Cost p q s (fun w => ENNReal.ofReal b * F w) (b*a) := by
  simpa using (constant p q k).mul u (by simp)
lemma Cost.bound_event (k : Cost p q s F a) (u : ∀ w ∈ E, 1 ≤ F w) :
    (law p q).real E ≤ a := by
  have l : E ⊆ {w | 1 ≤ F w} := fun w e => u w e
  apply le_trans (measureReal_mono l)
  apply (ENNReal.ofReal_le_ofReal_iff k.pos).mp
  rw [ofReal_measureReal]
  apply le_trans _ k.bound
  have m : MeasurableSet {w | 1 ≤ F w} := measurableSet_le measurable_const k.meas
  rw [←one_mul (law p q _),←lintegral_indicator_const m]
  exact lintegral_mono fun w => by
    by_cases e : w ∈ {w | 1 ≤ F w}
    · rw [indicator_of_mem e]; exact e
    · rw [indicator_of_notMem e]; exact bot_le
lemma seg_sub {b : Bool} {l r x y : ℤ} (u : l ≤ x) (v : y ≤ r) :
    segment b x y ⊆ segment b l r := by
  rintro z ⟨k,l',r'⟩; exact ⟨k,by omega,by omega⟩
lemma seg_sep {b : Bool} {l r x y : ℤ} (u : r ≤ x ∨ y ≤ l) :
    Disjoint (segment b l r) (segment b x y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨_,a,c⟩ ⟨_,d,e⟩; omega
lemma seg_cross (b : Bool) (l r x y : ℤ) :
    Disjoint (segment b l r) (segment (!b) x y) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨k,_⟩ ⟨g,_⟩
  have : b=(!b) := k.symm.trans g
  cases b <;> contradiction
#print axioms Cost.bound_event
end Corner.Bands

