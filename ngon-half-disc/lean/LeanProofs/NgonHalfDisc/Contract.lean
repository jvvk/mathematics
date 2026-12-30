import LeanProofs.NgonHalfDisc.Tail

/-! Explicit model, pushforward law and the probability of a semicircle gap. -/
noncomputable section
open MeasureTheory Real Set
namespace Ngon
variable {m : ℕ}

theorem measurable_ordered : Measurable (ordered (m := m)) := by
  intro s hs
  let t := {x : Vec m | Monotone x}
  have ht : MeasurableSet t := by
    simp only [t,Monotone,ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
  have he : ordered ⁻¹' s = ⋃ σ : Equiv.Perm (Fin m), permute σ ⁻¹' (s ∩ t) := by
    ext x; rw [mem_iUnion]
    constructor
    · exact fun h => ⟨Tuple.sort x,h,Tuple.monotone_sort x⟩
    · rintro ⟨σ,h,hm⟩
      change ordered x ∈ s
      rw [show ordered x = permute σ x from (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm).symm]
      exact h
  rw [he]
  exact MeasurableSet.iUnion fun σ => (hs.inter ht).preimage (perm_law σ).measurable

theorem measurable_gaps : Measurable (gaps (m := m)) :=
  (diffLin m).continuous_of_finiteDimensional.measurable.comp
    (measurable_ordered.comp (rest_law m).measurable)

theorem gap_pushforward (m : ℕ) : MeasurePreserving gaps (iid (m + 1)) (law m) := by
  refine ⟨measurable_gaps, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_gaps hs, gap_law hs,law_apply]

theorem measurable_area : Measurable (area (m := m)) := by
  simp_rw [show area (m := m) = fun θ => |score (gaps θ)| / 2 by ext; exact area_abs _]
  have := measurable_gaps (m := m)
  have := continuous_score (m := m)
  fun_prop

theorem model (m : ℕ) :
    IsProbabilityMeasure (iid (m + 1)) ∧
    MeasurableSet {θ : Vec (m + 1) | π / 2 < area θ} ∧
    p (m + 1) = (Measure.pi (fun _ : Fin (m + 1) =>
      (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ico 0 (2 * π)))).real
      {θ | π / 2 < area θ} :=
  ⟨inferInstance,measurableSet_lt measurable_const measurable_area,rfl⟩

theorem circular_order {θ : Vec (m + 1)} (h : θ ∈ cube (m + 1)) :
    Monotone (path (ordered (rest θ))) ∧
    (∀ i, path (ordered (rest θ)) i ∈ Ico 0 turn) ∧
    (∀ i, (polygon θ i).1 ^ 2 + (polygon θ i).2 ^ 2 = 1) := by
  have hc := ordered_mem h
  have hg := (chamber_iff _).mp hc
  refine ⟨Fin.monotone_iff_le_succ.mpr ?_,?_,?_⟩
  · intro i
    simpa [path,diff] using sub_nonneg.mp (hg.1 i)
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨le_rfl,turn_pos⟩
    | succ i => exact hc.1 i trivial
  · intro i; exact Real.cos_sq_add_sin_sq _

theorem full_sum (x : Vec m) : ∑ j, full x j = turn := by
  rw [Fin.sum_univ_succ]; simp [full,join,slack]

theorem area_circular {θ : Vec (m + 1)} (h : θ ∈ cube (m + 1)) :
    area θ = 1/2 * ∑ j, sin (full (gaps θ) j) := by
  rw [← score_full,area_gaps h]; rfl

def semicircle (m : ℕ) := {x : Vec m | ∃ i, π ≤ full x i}

lemma full_nonneg {x : Vec m} (hx : x ∈ simplex m) (i : Fin (m + 1)) :
    0 ≤ full x i := by
  cases i using Fin.cases with
  | zero => exact sub_nonneg.mpr hx.2.le
  | succ i => exact hx.1 i

theorem semicircle_failure {x : Vec m} (hx : x ∈ simplex m) (h : x ∈ semicircle m) :
    score x ≤ π := by
  obtain ⟨i,hi⟩ := h
  have hu : full x i ≤ turn := (Finset.single_le_sum (fun j _ => full_nonneg hx j)
    (Finset.mem_univ i)).trans_eq (full_sum x)
  have hs : sin (full x i) ≤ 0 := by
    have h := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hi)
      (show full x i - π ≤ π by unfold turn at hu; linarith)
    rw [sin_sub_pi] at h; linarith
  have he := full_sum x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
  have hl := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j _ => sin_le (full_nonneg hx j))
  rw [score_full,← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  unfold turn at he
  linarith

lemma full_no_atom (hm : 1 ≤ m) (i : Fin (m + 1)) (a : ℝ) :
    ∀ᵐ x ∂law m, full x i ≠ a := by
  have h (j : Fin m) : ∀ᵐ x ∂law m, x j ≠ a := by
    have eq : {x : Vec m | x j = a} = (fun x => x + Pi.single j (-a)) ⁻¹'
        {x | x j = 0} := by
      ext x; simp [← sub_eq_add_neg,sub_eq_zero]
    apply ae_iff.mpr
    simp only [ne_eq,not_not, law_apply]
    rw [eq, measure_mono_null inter_subset_left
      ((measure_preimage_add_right volume _ _).trans (coord_null j)),mul_zero]
  cases i using Fin.cases with
  | succ j => exact h j
  | zero =>
    let j : Fin m := ⟨0,hm⟩
    filter_upwards [(exchange_law j).quasiMeasurePreserving.ae (h j)] with x hx
    simpa [full,join,exchange] using hx

lemma measurable_semicircle : MeasurableSet (semicircle m) := by
  unfold semicircle
  simp only [ofPred_exists]
  exact MeasurableSet.iUnion fun i => measurableSet_le measurable_const
    (continuous_full i).measurable

theorem semicircle_probability (hm : 1 ≤ m) :
    (iid (m + 1)).real (gaps ⁻¹' semicircle m) = ((m:ℝ)+1)/2^m := by
  rw [(gap_pushforward m).measureReal_preimage measurable_semicircle.nullMeasurableSet]
  let f := fun i : Fin (m + 1) => {x : Vec m | π < full x i}
  have hf (i) : MeasurableSet (f i) :=
    measurableSet_lt measurable_const (continuous_full i).measurable
  have he : semicircle m =ᵐ[law m] ⋃ i, f i := by
    filter_upwards [ae_all_iff.mpr (fun i => full_no_atom hm i π)] with x hx
    simp only [semicircle,mem_ofPred_eq,mem_iUnion,f]
    exact exists_congr fun i => ⟨fun h => h.lt_of_ne (hx i).symm, LT.lt.le⟩
  have hd : Pairwise (Function.onFun (AEDisjoint (law m)) f) := by
    intro i j h
    change law m (f i ∩ f j) = 0
    rw [← compl_compl (f i ∩ f j),← mem_ae_iff]
    filter_upwards [ae_simplex] with x hx
    rintro ⟨(hi : π < full x i),(hj : π < full x j)⟩
    have hl := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i,j} : Finset (Fin (m+1)))) (fun l _ _ => full_nonneg hx l)
    rw [Finset.sum_pair h,full_sum,turn] at hl
    linarith
  have hp (i) : (law m).real (f i) = (1 / 2 : ℝ)^m := by
    have eq : f i = {x : Vec m | 1/2 < X x i} := by
      ext x
      change π < full x i ↔ 1/2 < full x i / turn
      rw [lt_div_iff₀ turn_pos,turn]; constructor <;> intro <;> linarith
    rw [eq,marginal (by norm_num) (by norm_num),show (1:ℝ)-1/2 = 1/2 by norm_num]
  rw [measureReal_congr he,measureReal_def,measure_iUnion₀ hd (fun i => (hf i).nullMeasurableSet)]
  rw [tsum_fintype,ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  simp only [measureReal_def] at hp
  simp [hp, div_eq_mul_inv]
end Ngon
