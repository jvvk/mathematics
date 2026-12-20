import HighChoice
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
theorem corner_lower (p q : Bias) : LowerMass p q (some 0) (3/2) := by
  have x := retain_pos p
  have y := retain_pos q
  refine ⟨retain p * retain q/81,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with L l
  let F (i : ℕ) := choiceAt (2*L+i)
  have dis : (↑(Finset.range L) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ ne
    exact choices_disjoint (by omega) (by omega) (by omega)
  have b : (⋃ i ∈ Finset.range L, F i) ⊆ beyond (some 0) (16*L^2) univ := by
    intro w e
    obtain ⟨i,_,t⟩ := mem_iUnion₂.mp e
    obtain ⟨n,g,z⟩ := choice_record (n:=2*L+i) (by omega) t
    exact ⟨n,lt_of_le_of_lt (by unfold spanTime; nlinarith [Nat.zero_le (L*i)]) g,cell_mem.mpr ⟨_,mem_univ _,z⟩⟩
  have a := measureReal_mono b (measure_ne_top (law p q) _)
  rw [measureReal_biUnion_finset dis (fun _ _ => (slow_meas ..).inter (slow_meas ..))] at a
  have g (i : ℕ) (e : i ∈ Finset.range L) :
      retain p * retain q ≤ (3*(L:ℝ))^4 * (law p q).real (F i) := by
    have r : (↑(2*L+i):ℝ) ≤ 3*(L:ℝ) := by
      exact_mod_cast (show 2*L+i ≤ 3*L by have := Finset.mem_range.mp e; omega)
    exact (choice_price p q (n:=2*L+i) (by omega)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) r 4) measureReal_nonneg)
  have t := Finset.sum_le_sum g
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range,←Finset.mul_sum] at t
  rw [square_cube,div_le_iff₀ (by norm_num : (0:ℝ)<81)]
  apply le_of_mul_le_mul_left _ (show 0<(L:ℝ) by positivity)
  linarith only [t.trans (mul_le_mul_of_nonneg_left a (by positivity))]
#print axioms corner_lower
end Corner.Duration
