import MassBalance
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
lemma intensity_lower (p q : Bias) : Down (intensity p q) (3/2) := by
  obtain ⟨c,x,g⟩ := down_of_bulk (corner_upper p q 0) (corner_lower p q) (by norm_num)
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [g] with n h a
  have t : ((1,1):Site) ∈ offsets 1 := by simp [offsets,Prod.le_def]
  have b := Finset.single_le_sum (f:=fun y => mass p q (some (baseAt y)) n)
    (fun _ _ => measureReal_nonneg) t
  rw [mass_balance,show baseAt (1,1)=0 by funext i; cases i <;> simp [baseAt,view]] at b
  linarith only [b,h a]
lemma intensity_upper (p q : Bias) : Up (intensity p q) (3/2) := by
  have v (y : Site) := up_of_decay (corner_upper p q (baseAt y)) (by norm_num)
  unfold Up at v
  choose C u e using v
  have s : 0 < ∑ y ∈ offsets 1, C y :=
    Finset.sum_pos (fun i _ => u i) ⟨(1,1),by simp [offsets,Prod.le_def]⟩
  refine ⟨(∑ y ∈ offsets 1, C y)/4,by positivity,?_⟩
  have g := (eventually_all_finset (offsets 1)).mpr (fun i _ => e i)
  filter_upwards [g] with n h a
  have t := Finset.sum_le_sum fun i b => h i b a
  rw [mass_balance,←Finset.sum_mul] at t
  linarith only [t]
theorem intensity_law (p q : Bias) : Scale (intensity p q) (-5/2) Odd := by
  rw [show (-5:ℝ)/2 = -(3/2+1) by norm_num]
  exact merge_scale (intensity_lower p q) (intensity_upper p q)
#print axioms intensity_law
end Corner.Duration
