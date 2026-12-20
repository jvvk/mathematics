import OverflowBound
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Bands
lemma tall_cover {n T : ℕ} {H : ℝ} (t : 2*H+2 ≤ T) :
    (⋃ i ∈ Finset.Ico T (2*T), atHeight origin i) ⊆ long origin n ∪ overflow n H := by
  intro w hw
  obtain ⟨i,hi,s,e,f,y⟩ := mem_iUnion₂.mp hw
  have it := (Finset.mem_Ico.mp hi).1
  have l := loop_eq.mpr e
  by_cases k : w ∈ long origin n
  · exact Or.inl k
  right
  let D := diam f.lo f.hi
  have dn : D ≤ n := le_of_not_gt fun u => k ((l.long_iff f n).mpr u)
  have a := f.inside origin ((l.mem _).mpr (self _ _)) true
  change f.lo true < 0 ∧ (0:ℤ) ≤ f.hi true at a
  have b : f.hi true - f.lo true - 1 ≤ D := by unfold D diam; omega
  have d : 1 ≤ D := by have := Nat.odd_iff.mp (l.odd f); unfold D; omega
  have p := l.pair f
  obtain ⟨j,hj,mj,r⟩ := (p.2.2.2 true).2.2.2
  have u : |altitude w true j - altitude w true (f.lo true)| = (i:ℤ) := by
    rw [y] at r
    unfold walk at r
    rcases p.1 with dr|dr <;> rw [dr] at r
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  have v : |(altitude w true j:ℝ) - altitude w true (f.lo true)| = i := by exact_mod_cast u
  have z : ∃ x : ℤ, f.lo true ≤ x ∧ x ≤ f.hi true ∧ H ≤ |drift w true (x/2)| := by
    by_cases g : H ≤ |drift w true (j/2)|
    · exact ⟨j,hj.le,mj.le,g⟩
    refine ⟨f.lo true,le_rfl,by omega,?_⟩
    have m := round_step w true j
    have o := round_step w true (f.lo true)
    by_contra! hh
    rw [abs_le] at m o
    rw [abs_lt] at hh
    have gg := abs_lt.mp (lt_of_not_ge g)
    have ti : (T:ℝ) ≤ i := by exact_mod_cast it
    rcases le_abs.mp v.ge with h|h <;> linarith
  obtain ⟨x,jx,kx,rx⟩ := z
  exact ⟨x/2,by omega,fun k r => (l.long_iff f k).mpr (show k < D by omega),rx⟩
#print axioms tall_cover
end Corner.Bands

