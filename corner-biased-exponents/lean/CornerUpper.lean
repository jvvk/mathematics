import QuarticSum
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma square_cube (L : ℕ) : (↑(L^2):ℝ)^(3/2:ℝ)=(L:ℝ)^3 := by
  rw [Nat.cast_pow,←Real.rpow_natCast_mul (by positivity),show (↑(2:ℕ):ℝ)*(3/2)=↑(3:ℕ) by norm_num,
    Real.rpow_natCast]
theorem corner_upper (p q : Bias) (a : Bounds) : UpperMass p q (some a) (3/2) := by
  obtain ⟨M,v⟩ := wide_exists p q
  have m := v.1
  have c : 0 < quarticCost M := by unfold quarticCost; positivity
  refine ⟨2*M,quarticCost M,by positivity,c,?_⟩
  filter_upwards [eventually_gt_atTop 0] with L l j
  let S := narrow (L^2) (2*M) j
  let F := fun i : ℕ => beyond (some a) (16*L^2) (S ∩ {i+1})
  have e : beyond (some a) (16*L^2) S ⊆ ⋃ i, F i := by
    rintro w ⟨n,t,b⟩
    obtain ⟨h,g,z⟩ := cell_mem.mp b
    have := g.1
    exact mem_iUnion.mpr ⟨h-1,n,t,cell_mem.mpr ⟨h,⟨g,show h=h-1+1 by omega⟩,z⟩⟩
  rw [square_cube]
  apply le_trans (mul_le_mul_of_nonneg_right (measureReal_mono e (measure_ne_top _ _)) (by positivity))
  apply quartic_sum l (by positivity)
  intro i
  by_cases t : i+1 ∈ S
  · exact le_trans (mul_le_mul_of_nonneg_right (measureReal_mono
      (beyond_mono le_rfl fun _ g _ => g.2) (measure_ne_top _ _)) (by positivity))
      (fourth_bound v a t.1 t.2)
  have y : F i = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro w ⟨n,b,g⟩
    obtain ⟨h,⟨x,r⟩,_⟩ := cell_mem.mp g
    exact t ((show h=i+1 from r) ▸ x)
  rw [y,measureReal_empty,zero_mul]; positivity
#print axioms corner_upper
end Corner.Duration
