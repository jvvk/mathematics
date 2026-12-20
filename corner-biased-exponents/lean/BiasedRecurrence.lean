import Allocation
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Corner.Mesh
variable {d : ℤ} {h : ℕ} {a : Bounds}
lemma partition_edges (hd : d=1 ∨ d= -1) (g : compatible d a h) (hh : 0<h) (w : Pattern) :
    preCount d a h w = outerLen d a h w + removedLen d h a w := by
  by_cases e : ∃ c, Pair w d a c h
  · obtain ⟨c,p⟩ := e
    obtain ⟨s,k⟩ := p.exists_spanning
    rw [p.before,p.outer k,allocation p,p.accounting k,Nat.cast_add,Nat.cast_sum]
  · have k (c : Bounds) : w ∉ fixedPair d h a c := by
      intro v
      exact e ⟨c,hd,g,by omega,fun b => ((fixed_iff w b d h a c).mp v).1⟩
    have z (s : Finset Site) : allocated w d h a s = 0 :=
      unpaid fun _ _ _ _ t => e (t.parent hd g hh)
    rw [outer_zero e,allocation_sum,ENNReal.tsum_eq_zero.mpr z,zero_add]
    exact ENNReal.tsum_eq_zero.mpr fun c => Set.indicator_of_notMem (k c) _
lemma gross_pos (p q : Bias) (hd : d=1 ∨ d= -1) (a : Bounds) (h : ℕ) :
    let x := effective p q true d (a true)
    let y := effective p q false d (a false)
    0 ≤ excursionMass x h * excursionMass y h * rawTotal x y h := by
  intro x y
  have l (b : Bool) := (half_sum p q b hd a h).nonneg
    (fun c => sum_nonneg fun j _ => side_pos ..)
  rw [rawTotal,mul_add]
  apply add_nonneg
  · rw [mul_comm (excursionMass x h)]
    exact l false
  · exact l true
theorem exact_deletion (p q : Bias) : ExactDeletion p q (W p q) := by
  intro h hh A x y
  let d := orient A h
  let a := start A h
  have hd := orient_sign A h
  have g := start_compat A h
  have k := start_phase A h
  have r := removed_mean p q hd g
  have b := preCount_mean p q hd a h
  have nn := gross_pos p q hd a h
  simp only [phase_x,phase_y,a,k] at nn b
  simp only [k] at r
  have l := (outer_mean p q hd a h).plus r.1 (W_nonneg p q A h) r.2
  have t := (l.replace (G:=preCount d a h) (partition_edges hd g (by omega))).2
  have eq := ENNReal.ofReal_eq_ofReal_iff nn (add_nonneg (W_nonneg p q A h) r.2) |>.mp
    (b.2.symm.trans t)
  rw [rawRemainder,mul_sub]
  exact eq_sub_of_add_eq eq.symm
theorem biased_recurrence (p q : Bias) : Rec (totalW p q) :=
  recurrence_of_deletion (split_mass p q) (exact_deletion p q)
theorem biased_height (p q : Bias) (g : ¬surfaceOrder (totalW p q)) :
    Scale (totalW p q) (-(1+alpha)) (fun _ => True) :=
  height_exponent (biased_recurrence p q) g
#print axioms exact_deletion
#print axioms biased_recurrence
#print axioms biased_height
end Corner.Mesh

