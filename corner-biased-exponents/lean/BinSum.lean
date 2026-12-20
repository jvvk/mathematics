import Bins
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
variable {p q : Bias} {o : Mark} {k M n : ℕ} {s C : ℝ}
lemma bin_sum (d : DecayAt p q o s C M k) (a : 16*k<n) (u : 0<M) (v : 0<C) :
    mass p q o n * ((k:ℝ)^s*k) ≤ 1600*M^2*C/Real.exp (-512) := by
  let F := fun j t : ℕ => cells o n (stratum k (M*j+t))
  have sub : cells o n univ ⊆ ⋃ j ∈ Finset.range (k+1), ⋃ t ∈ Finset.range M, F j t := by
    intro w e
    obtain ⟨h,_,x⟩ := cell_mem.mp e
    let i := k/h^2
    exact mem_iUnion₂.mpr ⟨i/M,Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.div_le_self ..).trans (Nat.div_le_self ..))),mem_iUnion₂.mpr
        ⟨i%M,Finset.mem_range.mpr (Nat.mod_lt i u),cell_mem.mpr
          ⟨h,⟨(record_valid x).2,(Nat.div_add_mod i M).symm⟩,x⟩⟩⟩
  let W := Real.exp (-512) * k * (k:ℝ)^s
  have z : mass p q o n ≤ ∑ j ∈ Finset.range (k+1), ∑ t ∈ Finset.range M, (law p q).real (F j t) :=
    (measureReal_mono sub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _))
  have y := mul_le_mul_of_nonneg_right z (show 0 ≤ W by unfold W; positivity)
  rw [Finset.sum_mul] at y
  have r (j : ℕ) : (∑ t ∈ Finset.range M, (law p q).real (F j t))*W ≤
      (M:ℝ)*(400*M*C)*(((j:ℝ)+1)*(1/2:ℝ)^j) := by
    rw [Finset.sum_mul,mul_assoc (M:ℝ),←Finset.card_range M,←nsmul_eq_mul,←Finset.sum_const,Finset.card_range]
    exact Finset.sum_le_sum fun _ b => bin_est d a (Finset.mem_range.mp b)
  have g := y.trans (Finset.sum_le_sum fun j _ => r j)
  rw [←Finset.mul_sum] at g
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  unfold W at g
  linarith only [g,mul_le_mul_of_nonneg_left (geom_cost (k+1))
    (show 0 ≤ (M:ℝ)*(400*M*C) by positivity)]
#print axioms bin_sum
end Corner.Duration
