import SawBound.Verified
import SawBound.Schedule
import SawBound.Basic
open scoped ENNReal
open Finset
noncomputable section
namespace SawBound

variable (one : SingleCuts) (three : TripleCuts) (h : ComputedFacts)
include one three h

theorem score_bound : unit m ≤ score X := by
  rw [← score_arithmetic,unit_add,unit_sum,unit_sum]
  apply add_le_add
  · exact sum_le_sum fun i hi => (width_interval one h.bridges i hi).1
  · apply sum_le_sum
    intro i hi
    have e := (h.starts i hi).1
    rw [starts_exact one three h i hi,finish_exact one h i (Nat.le_of_lt_succ (mem_Ico.mp hi).2)] at e
    exact e

theorem bonus_bound {u : Gap → ℕ} (hd : DistanceCounts u) : unit z ≤ L X (trial u) := by
  rw [← gain_arithmetic,unit_sum,L_eq]
  apply sum_le_sum
  intro i hi
  have e := (hd i hi).1
  have hi' := (mem_Ico.mp hi).2
  rw [kernels_exact one three h i hi,finish_exact one h i (by omega)] at e
  exact e

open Pack in
theorem mass_gt : 1 < mass X := by
  have hd := h.distances
  obtain ⟨hpos,hv,hy⟩ := h.components
  have vp (p : Port) : unit (v p.2) ≤ source X p := by
    refine (hv p).trans ?_
    exact sum_le_sum fun i hi => le_of_eq (congrFun (starts_exact one three h i hi) p)
  have yp (p : Port) : unit (y p.2) ≤ act (kernel X) (trial u) p := by
    have e : (fun a b => ∑ i ∈ Ico 1 11, kVal X i a b) = kernel X := by
      funext a b
      exact sum_congr rfl fun i hi => by rw [kernels_exact one three h i hi]
    rw [← e]
    exact hy p
  let w := unit factor • trial u
  have pos : 0 < unit factor := unit_pos (by decide)
  have wp (p : Port) : 0 < w p :=
    ENNReal.mul_pos pos.ne' (unit_pos (hpos p.2).1).ne'
  have wf (p : Port) : w p ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hs (p : Port) : w p < source X p + act (kernel X) w p := by
    change unit factor * unit (u p.2) < source X p + act (kernel X) (unit factor • trial u) p
    rw [act_scale]
    have hh := (hpos p.2).2.2
    exact (component (u := u p.2) (v := v p.2) (y := y p.2) (by omega)).trans_le
      (add_le_add (vp p) (mul_le_mul' le_rfl (yp p)))
  have hV (p : Port) : 0 < source X p := (unit_pos (hpos p.2).2.1).trans_le (vp p)
  refine surplus.trans_le (le_trans ?_ ((eq6 X w hV wp wf hs).trans (eq5 three X)))
  apply add_le_add (score_bound one three h)
  change unit factor * unit z ≤ dot (unit factor • trial u) (reward X)
  rw [dot_scale]
  exact mul_le_mul' le_rfl (bonus_bound one three h hd)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
omit one three
-- The splice and both cut bijections are now theorems.
theorem mu_gt : (9223372036854775808 / 3503282475882821887 : ℝ) < mu := by
  rw [← target.1]
  exact strict_mass (x := point) (by norm_num [point]) (mass_gt singleCuts seamCuts h)

theorem decimal_gt : (2.63278 : ℝ) < mu :=
  target.2.trans (strict_mass (x := point) (by norm_num [point]) (mass_gt singleCuts seamCuts h))
end SawBound

#check SawBound.mu_gt
#print axioms SawBound.mu_gt
#print axioms SawBound.Growth.tendsto_mu

#print axioms SawBound.decimal_gt
#print axioms SawBound.seamCuts
#print axioms SawBound.singleCuts
#print axioms SawBound.B_one
#print axioms SawBound.C_one
#print axioms SawBound.adjoint_A
#print axioms SawBound.width_one_check
#print axioms SawBound.no_duplicate
#print axioms SawBound.cert_totals
#print axioms SawBound.ComputedFacts.starts
#print axioms SawBound.ComputedFacts.distances
#print axioms SawBound.ComputedFacts.components
#print axioms SawBound.Pack.exact_slack
#print axioms SawBound.Pack.factor_maximal
