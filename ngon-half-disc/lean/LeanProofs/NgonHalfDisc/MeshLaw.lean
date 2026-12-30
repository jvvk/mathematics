import LeanProofs.NgonHalfDisc.Halves
import LeanProofs.NgonHalfDisc.Fraction
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Envelope
variable {k m : ℕ}

def mix (v : Mesh (k+1) m) (w : Vec (k+1)) : Vec m := fun a => ∑ i, w i*v i a
def initial (n : ℕ) : Mesh n n := fun i j => corner i j
def direction (x : Vec (k+1)) : Vec (k+1) := fun i => x i / ∑ j, x j
def share (v : Mesh (k+1) m) (s : Set (Vec m)) :=
  (law k).real ((mix v ∘ X) ⁻¹' s)
lemma X_meas : Measurable (X (k := k)) :=
  Measurable.of_eval fun i => ((continuous_full i).div_const _).measurable
lemma mix_meas (v : Mesh (k+1) m) : Measurable (mix v) := by unfold mix; fun_prop
lemma dir_meas : Measurable (direction (k := k)) := by unfold direction; fun_prop
lemma share_eq (v : Mesh (k+1) m) {s : Set (Vec m)} (hs : MeasurableSet s) :
    share v s = (draws (k+1)).real ((mix v ∘ direction) ⁻¹' s) := by
  have e : (draws (k+1)).map direction = (law k).map X := normalized_exponentials _
  rw [share,measureReal_def,measureReal_def,preimage_comp,preimage_comp,
    ← Measure.map_apply X_meas (hs.preimage (mix_meas _)),
    ← Measure.map_apply dir_meas (hs.preimage (mix_meas _)),e]

def child (v : Mesh (k+1) m) (i j : Fin (k+1)) := Function.update v i (mid (v i) (v j))

lemma child_point (v : Mesh (k+1) m) (i j : Fin (k+1)) (x : Vec (k+1)) :
    mix (child v i j) (direction x) = mix v (direction (halve i j x)) := by
  ext a
  have e (l : Fin (k+1)) : x l*child v i j l a =
      x l*v l a + if i=l then x i*((v j a-v i a)/2) else 0 := by
    by_cases h : i=l
    · subst l; simp [child,mid]; ring
    simp [child,h,Ne.symm h]
  have h (l : Fin (k+1)) : halve i j x l * v l a =
      x l*v l a - (if i=l then x i/2*v i a else 0) + (if j=l then x i/2*v j a else 0) := by
    simp [halve]; split_ifs <;> subst_vars <;> ring
  simp only [mix,direction,halve_sum,div_mul_eq_mul_div,← Finset.sum_div,e,h,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp
  ring

theorem share_split (v : Mesh (k+1) m) {i j : Fin (k+1)} (h : i ≠ j)
    {s : Set (Vec m)} (hs : MeasurableSet s) :
    share v s = (share (child v i j) s + share (child v j i) s)/2 := by
  rw [share_eq _ hs,share_eq _ hs,share_eq _ hs,
    split_law h (hs.preimage ((mix_meas v).comp dir_meas))]
  simp only [← preimage_comp,Function.comp_def,child_point]

def total (x : Vec (k+1)) := value (fun i => 2*direction x i)
lemma value_meas : Measurable (value (m := m)) := by
  have hf : Measurable f := Measurable.ite (measurableSet_le measurable_id measurable_const)
    (by fun_prop) (by fun_prop)
  unfold value; fun_prop

theorem initial_share {s : Set ℝ} (hs : MeasurableSet s) :
    share (initial (k+1)) (value ⁻¹' s) =
      (law k).real {y | value (units y) ∈ s} := by
  have ht : Measurable (total (k := k)) :=
    value_meas.comp (show Measurable (fun x : Vec (k+1) => fun i => 2*direction x i) by
      have := dir_meas (k := k); fun_prop)
  have h (σ : Equiv.Perm (Fin (k+1))) (x : Vec (k+1)) : total (permute σ x) = total x := by
    have e : ∑ i, permute σ x i = ∑ i, x i := Equiv.sum_comp σ x
    simp only [total,value,direction,e]
    exact congrArg (fun t => t-π) (Equiv.sum_comp σ (fun i => f (2*(x i/∑ j,x j))))
  have e : (mix (initial (k+1)) ∘ direction) ⁻¹' (value ⁻¹' s) =
      (stair (k+1)) ⁻¹' (total ⁻¹' s) := by
    ext x
    simp only [mem_preimage,Function.comp_apply,total]
    apply iff_of_eq
    apply congrArg (fun u => value u ∈ s)
    ext i
    simp only [mix,initial,direction,stair_sum]
    change _ = 2*((∑ j, x j*(corner j i/2))/∑ j, x j)
    rw [Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl; intros; ring
  rw [share_eq _ (hs.preimage value_meas),e,
    sorted_law (hs.preimage ht) (by intro σ x; simp only [mem_preimage,h])]
  let v : Mesh (k+1) (k+1) := fun i j => if i=j then 2 else 0
  have hv (x : Vec (k+1)) : mix v x = fun i => 2*x i := by
    ext i; simp [mix,v,mul_ite,mul_comm]
  have hu (y : Vec k) : mix v (X y) = units y := by
    rw [hv]; ext i; unfold units X turn; field_simp
  have he := share_eq v (hs.preimage value_meas)
  unfold share at he
  simp only [Function.comp_def,hu] at he
  simp only [hv] at he
  exact he.symm

def portion (v : Mesh (k+1) m) (r : ℝ) := share v (value ⁻¹' Ioi r)
theorem portion_initial (k : ℕ) : portion (initial (k+1)) 0 = p (k+1) := by
  rw [portion,initial_share measurableSet_Ioi]
  have h : {y : Vec k | value (units y) ∈ Ioi 0} =ᵐ[law k] {y | π < score y} := by
    filter_upwards [ae_simplex] with y hy
    exact event_preserved hy
  rw [measureReal_congr h,measureReal_def,law_apply,ENNReal.toReal_mul,density_real,
    simplex_probability]
  rfl

lemma portion_split (v : Mesh (k+1) m) {i j : Fin (k+1)} (h : i ≠ j) (r : ℝ) :
    portion v r = (portion (child v i j) r + portion (child v j i) r)/2 :=
  share_split v h (measurableSet_Ioi.preimage value_meas)

theorem portion_limit (k : ℕ) :
    Filter.Tendsto (fun r : ℝ => portion (initial (k+2)) (-r) - portion (initial (k+2)) r)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have hv : Measurable (fun y : Vec (k+1) => value (units y)) :=
    value_meas.comp (Measurable.of_eval fun i => ((continuous_full i).div_const π).measurable)
  apply squeeze_zero' _ _ (band_limit k)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have h : 0 < r := hr
    rw [portion,portion,initial_share measurableSet_Ioi,initial_share measurableSet_Ioi]
    exact sub_nonneg.mpr (measureReal_mono (fun y hy => (show -r ≤ r by linarith).trans_lt hy))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h : 0 < r := hr
  rw [portion,portion,initial_share measurableSet_Ioi,initial_share measurableSet_Ioi,
    ← measureReal_sdiff (show {y : Vec (k+1) | value (units y) ∈ Ioi r} ⊆
      {y | value (units y) ∈ Ioi (-r)} from fun y hy => (show -r ≤ r by linarith).trans_lt hy)
      (measurableSet_Ioi.preimage hv)]
  refine measureReal_mono ?_
  intro y hy
  change -r < value (units y) ∧ ¬ r < value (units y) at hy
  exact abs_le.mpr ⟨hy.1.le,le_of_not_gt hy.2⟩
end Ngon.Envelope
