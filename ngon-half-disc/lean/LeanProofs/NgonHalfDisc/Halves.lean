import LeanProofs.NgonHalfDisc.Cones
noncomputable section
open MeasureTheory Real Set
namespace Ngon.Envelope
variable {n k : ℕ}

def halve (i j : Fin n) : Vec n →ₗ[ℝ] Vec n where
  toFun x a := x a - (if i=a then x i/2 else 0) + (if j=a then x i/2 else 0)
  map_add' x y := by ext a; simp; split_ifs <;> ring
  map_smul' c x := by ext a; simp; split_ifs <;> ring

lemma halve_sum (i j : Fin n) (x : Vec n) : ∑ a, halve i j x a = ∑ a, x a := by
  simp [halve,Finset.sum_add_distrib,Finset.sum_sub_distrib]

lemma halve_det {i j : Fin n} (h : i ≠ j) : LinearMap.det (halve i j) = 1/2 := by
  let M := LinearMap.toMatrix' (halve i j)
  have e (a b : Fin n) : M a b = (if a=b then 1 else 0) -
      (if i=a then (if i=b then 1 else 0)/2 else 0) +
      (if j=a then (if i=b then 1 else 0)/2 else 0) := by
    simp [M,LinearMap.toMatrix'_apply,halve,Pi.single_apply]
  have h₁ : M.det = ∏ a, M a a := by
    rcases lt_or_gt_of_ne h with ht|ht
    · apply Matrix.det_of_isLowerTriangular
      intro a b hab
      change a < b at hab
      rw [e]; split_ifs <;> first | omega | norm_num
    apply Matrix.det_of_isUpperTriangular
    intro a b hab
    change b < a at hab
    rw [e]; split_ifs <;> first | omega | norm_num
  rw [← LinearMap.det_toMatrix',h₁,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [e]; norm_num [h.symm]
  intro a _ ha
  rw [e]; simp [Ne.symm ha]

theorem split_law {i j : Fin n} (h : i ≠ j) {s : Set (Vec n)} (hs : MeasurableSet s) :
    (draws n).real s =
      ((draws n).real ((halve i j) ⁻¹' s) + (draws n).real ((halve j i) ⁻¹' s))/2 := by
  let A := fun i j : Fin n => {x : Vec n | x i ≤ x j}
  have hm (i j) : MeasurableSet (A i j) := measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
  have H (i j : Fin n) (h : i ≠ j) (t : Set (Vec n)) (ht : MeasurableSet t) :
      (draws n).real ((halve i j) ⁻¹' t)/2 ≤ (draws n).real (t ∩ A i j) := by
    have e := cone_change (halve i j) (by rw [halve_det h]; norm_num)
      (fun x hx => ⟨by
        intro a
        simp [halve]
        have h₀ := hx i
        have h₁ := hx a
        split_ifs <;> subst_vars <;> linarith,
        halve_sum i j x⟩) ht (hm i j) (by
          intro x hx
          simp [A,halve,h,h.symm]
          linarith [hx j])
    rw [halve_det h,abs_of_pos (by norm_num)] at e
    linarith
  have hu (t : Set (Vec n)) (ht : MeasurableSet t) :
      ((draws n).real ((halve i j) ⁻¹' t)+(draws n).real ((halve j i) ⁻¹' t))/2 ≤
      (draws n).real t := by
    have e : (t ∩ A i j) ∪ (t ∩ A j i) = t := by
      ext x; simp [A,← and_or_left,le_total]
    have hd : AEDisjoint (draws n) (t ∩ A i j) (t ∩ A j i) := by
      apply measure_mono_null _ (draws_ac _ (no_ties _ _ h))
      exact fun x hx => le_antisymm hx.1.2 hx.2.2
    have he := measureReal_union₀ (ht.inter (hm j i)).nullMeasurableSet hd
    rw [e] at he
    linarith [H i j h t ht,H j i h.symm t ht]
  refine le_antisymm ?_ (hu _ hs)
  have ht := hu _ hs.compl
  rw [preimage_compl,preimage_compl,
    measureReal_compl (hs.preimage (halve i j).continuous_of_finiteDimensional.measurable),
    measureReal_compl (hs.preimage (halve j i).continuous_of_finiteDimensional.measurable),
    measureReal_compl hs] at ht
  linarith
end Ngon.Envelope
