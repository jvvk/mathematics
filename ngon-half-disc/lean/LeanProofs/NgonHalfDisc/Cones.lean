import LeanProofs.NgonHalfDisc.Bisection
import LeanProofs.NgonHalfDisc.Shrink
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ngon.Envelope
variable {n : ℕ}

lemma draws_ac (n : ℕ) : draws n ≪ volume := by
  rw [draws_eq]; exact withDensity_absolutelyContinuous _ _

lemma joint_pos {x : Vec n} (ht : ∀ i, 0 ≤ x i) :
    joint x = ENNReal.ofReal (exp (-(∑ i, x i))) := by
  rw [← Finset.sum_neg_distrib,exp_sum,ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le)]
  exact Finset.prod_congr rfl fun i _ => indicator_of_mem (ht i : x i ∈ Ici 0) _

lemma cone_change (L : Vec n →ₗ[ℝ] Vec n) (hd : LinearMap.det L ≠ 0)
    (hp : ∀ x, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ L x i) ∧ ∑ i, L x i = ∑ i, x i)
    {s : Set (Vec n)} (hs : MeasurableSet s) {u : Set (Vec n)} (hu : MeasurableSet u)
    (h : ∀ x, (∀ i, 0 ≤ x i) → L x ∈ u) :
    |LinearMap.det L| * (draws n).real (L ⁻¹' s) ≤ (draws n).real (s ∩ u) := by
  have hm := L.continuous_of_finiteDimensional.measurable
  have ht : draws n (L ⁻¹' s) ≤ ENNReal.ofReal |(LinearMap.det L)⁻¹| * draws n (s ∩ u) := by
    rw [draws_eq,withDensity_apply _ (hs.preimage hm),withDensity_apply _ (hs.inter hu),
      ← lintegral_indicator (hs.preimage hm),← lintegral_indicator (hs.inter hu),
      ← smul_eq_mul,← lintegral_smul_measure,← volume.map_linearMap_addHaar_eq_smul_addHaar hd,
      lintegral_map (joint_meas.indicator (hs.inter hu)) hm]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : ∀ i, 0 ≤ x i
    · obtain ⟨a,b⟩ := hp x hx
      by_cases e : L x ∈ s
      · rw [indicator_of_mem (show x ∈ L ⁻¹' s from e),
          indicator_of_mem (show L x ∈ s ∩ u from ⟨e,h x hx⟩),joint_pos hx,joint_pos a,b]
      rw [indicator_of_notMem (show x ∉ L ⁻¹' s from e)]
      exact bot_le
    obtain ⟨i,hi⟩ := not_forall.mp hx
    have he : joint x = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
      (indicator_of_notMem (show x i ∉ Ici 0 from hi) _)
    simp [indicator,he]
  have e := ENNReal.toReal_mono (by finiteness) ht
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),abs_inv] at e
  exact (le_inv_mul_iff₀ (abs_pos.mpr hd)).mp e

lemma draws_perm (σ : Equiv.Perm (Fin n)) : MeasurePreserving (permute σ) (draws n) (draws n) := by
  have hp := perm_law σ
  refine ⟨hp.measurable,?_⟩
  ext s hs
  rw [draws_eq,Measure.map_apply hp.measurable hs,withDensity_apply _ (hs.preimage hp.measurable),
    withDensity_apply _ hs,← lintegral_indicator hs,← lintegral_indicator (hs.preimage hp.measurable),
    ← hp.lintegral_comp (joint_meas.indicator hs)]
  apply lintegral_congr
  intro x
  have he : joint (permute σ x) = joint x := Equiv.prod_comp σ (fun i => pdf (x i))
  simp only [indicator,he]
  rfl

def orderedCone (n : ℕ) := {x : Vec n | Antitone x}
lemma cone_meas (n : ℕ) : MeasurableSet (orderedCone n) := by
  unfold orderedCone
  simp only [Antitone,ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)

lemma cone_mass {s : Set (Vec n)} (hs : MeasurableSet s)
    (hv : ∀ σ : Equiv.Perm (Fin n), ∀ x, permute σ x ∈ s ↔ x ∈ s) :
    (draws n).real s = n.factorial * (draws n).real (s ∩ orderedCone n) := by
  have e : s = ⋃ σ : Equiv.Perm (Fin n), permute σ ⁻¹' (s ∩ orderedCone n) := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      exact ⟨Tuple.sort (-x), (hv _ _).mpr hx,fun i j h =>
        neg_le_neg_iff.mp (Tuple.monotone_sort (-x) h)⟩
    rintro ⟨σ,h,_⟩
    exact (hv σ x).mp h
  have hm := hs.inter (cone_meas _)
  have he : draws n s = n.factorial * draws n (s ∩ orderedCone n) := by
    conv => lhs; rw [e]
    rw [measure_iUnion₀ _ (fun σ =>
      (hm.preimage (draws_perm σ).measurable).nullMeasurableSet)]
    · simp_rw [fun σ => (draws_perm σ).measure_preimage hm.nullMeasurableSet]
      simp [tsum_fintype,Fintype.card_perm]
    intro σ ρ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (σ : Fin n → Fin n) ≠ ρ from
      fun e => hne (Equiv.ext (congrFun e)))
    apply measure_mono_null _ (draws_ac _ (no_ties _ _ hi))
    rintro x ⟨⟨_,h₁⟩,⟨_,h₂⟩⟩
    have h (τ : Equiv.Perm (Fin n)) (ht : permute τ x ∈ orderedCone n) :
        (-x) ∘ τ = (-x) ∘ Tuple.sort (-x) :=
      Tuple.comp_sort_eq_comp_iff_monotone.mpr (fun _ _ ha => neg_le_neg (ht ha))
    exact neg_injective (congrFun ((h σ h₁).trans (h ρ h₂).symm) i)
  rw [measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_natCast]; rfl

def stair (n : ℕ) : Vec n →ₗ[ℝ] Vec n where
  toFun x i := ∑ j, x j * (corner j i/2)
  map_add' x y := by ext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x := by ext i; simp [mul_assoc,Finset.mul_sum]

lemma stair_det (n : ℕ) : LinearMap.det (stair n) = (n.factorial : ℝ)⁻¹ := by
  have e (i j : Fin n) : LinearMap.toMatrix' (stair n) i j = corner j i/2 := by
    rw [LinearMap.toMatrix'_apply]
    simp [stair,Pi.single_apply]
  rw [← LinearMap.det_toMatrix',Matrix.det_of_isUpperTriangular]
  · have h : ∏ i : Fin n, ((i.val:ℝ)+1) = n.factorial := by
      exact_mod_cast (Fin.prod_univ_eq_prod_range (fun i => i+1) n).trans
        (Finset.prod_range_add_one_eq_factorial n)
    rw [← h,← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [e,corner,ite_eq_left le_rfl]
    field_simp
  intro i j hij
  change j.val < i.val at hij
  rw [e,corner,ite_eq_right (not_le.mpr hij)]
  norm_num
lemma stair_sum (x : Vec n) : ∑ i, stair n x i = ∑ i, x i := by
  change ∑ i : Fin n, ∑ j, x j * (corner j i/2) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [← Finset.mul_sum,← Finset.sum_div,Fin.sum_univ_eq_sum_range (corner j.val),
    corner_sum j.isLt]
  ring

lemma stair_cone (x : Vec n) (hx : ∀ i, 0 ≤ x i) :
    (∀ i, 0 ≤ stair n x i) ∧ stair n x ∈ orderedCone n := by
  constructor
  · intro i
    change 0 ≤ ∑ l, x l * (corner l i/2)
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg (hx _)
    unfold corner; split <;> positivity
  intro i j hij
  change ∑ l, x l * (corner l j/2) ≤ ∑ l, x l * (corner l i/2)
  apply Finset.sum_le_sum
  intro l _
  apply mul_le_mul_of_nonneg_left _ (hx _)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  unfold corner
  split_ifs <;> first | exact le_rfl | positivity | omega

theorem sorted_law {s : Set (Vec n)} (hs : MeasurableSet s)
    (hv : ∀ σ : Equiv.Perm (Fin n), ∀ x, permute σ x ∈ s ↔ x ∈ s) :
    (draws n).real ((stair n) ⁻¹' s) = (draws n).real s := by
  have h (t : Set (Vec n)) (ht : MeasurableSet t)
      (he : ∀ σ : Equiv.Perm (Fin n), ∀ x, permute σ x ∈ t ↔ x ∈ t) :
      (draws n).real ((stair n) ⁻¹' t) ≤ (draws n).real t := by
    have h₁ := cone_change (stair n) (by rw [stair_det]; positivity)
      (fun x hx => ⟨(stair_cone x hx).1,stair_sum x⟩) ht (cone_meas _)
      (fun x hx => (stair_cone x hx).2)
    rw [stair_det,abs_inv,abs_of_nonneg (by positivity)] at h₁
    rw [cone_mass ht he]
    exact (inv_mul_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp h₁
  apply le_antisymm (h s hs hv)
  have hh := h sᶜ hs.compl (fun σ x => not_congr (hv σ x))
  rw [preimage_compl,measureReal_compl (hs.preimage (stair n).continuous_of_finiteDimensional.measurable),
    measureReal_compl hs] at hh
  linarith
end Ngon.Envelope
