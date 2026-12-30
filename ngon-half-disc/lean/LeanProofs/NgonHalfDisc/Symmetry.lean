import LeanProofs.NgonHalfDisc.Integral

/-! Exchangeability including the residual coordinate, and partition by largest gap. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ngon
variable {m : ℕ}

def law (m : ℕ) : Measure (Vec m) := density m • volume.restrict (simplex m)
theorem law_apply (s : Set (Vec m)) : law m s = density m * volume (s ∩ simplex m) := by
  rw [law, smul_apply, Measure.restrict_apply' measurable_simplex]; rfl
instance (m : ℕ) : IsProbabilityMeasure (law m) := by
  constructor
  rw [law_apply, ← gap_law MeasurableSet.univ]; simp

theorem ae_simplex : ∀ᵐ x ∂law m, x ∈ simplex m :=
  (ae_restrict_mem measurable_simplex).filter_mono (Measure.ae_smul_measure_le _)

theorem failure (m : ℕ) : 1 - p (m + 1) = (law m).real {x | score x ≤ π} := by
  have h : MeasurableSet {x : Vec m | π < score x} :=
    measurableSet_lt measurable_const continuous_score.measurable
  rw [show {x : Vec m | score x ≤ π} = {x : Vec m | π < score x}ᶜ by ext; simp,
    measureReal_compl h, probReal_univ, measureReal_def, law_apply,
    ENNReal.toReal_mul, density_real, simplex_probability]
  rfl

def exchange (i : Fin m) (x : Vec m) := Function.update x i (slack x)
def full (x : Vec m) : Vec (m + 1) := join (slack x) x

lemma sum_update (i : Fin m) (x : Vec m) (v : ℝ) :
    ∑ j, Function.update x i v j = v + (∑ j, x j) - x i := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]; ring

lemma slack_exchange (i : Fin m) (x : Vec m) : slack (exchange i x) = x i := by
  unfold exchange slack; rw [sum_update]; ring

def flipLin (i : Fin m) : Vec m →ₗ[ℝ] Vec m where
  toFun x := Function.update x i (-(∑ j, x j))
  map_add' x y := by
    ext j; by_cases h : j = i <;> simp [h, Finset.sum_add_distrib, add_comm]
  map_smul' c x := by
    ext j; by_cases h : j = i <;> simp [h, Finset.mul_sum]

theorem exchange_volume (i : Fin m) : MeasurePreserving (exchange i) volume volume := by
  let L := flipLin i
  have hh : L.comp L = LinearMap.id := by
    apply LinearMap.ext; intro x; ext j
    change Function.update (L x) i (-(∑ k, (L x) k)) j = x j
    by_cases h : j = i
    · rw [h, Function.update_self]
      change -(∑ k, Function.update x i (-(∑ l, x l)) k) = x i
      rw [sum_update]; ring
    · simp [h,L,flipLin]
  have hd := congrArg LinearMap.det hh
  rw [LinearMap.det_comp, LinearMap.det_id] at hd
  have hab : |LinearMap.det L| = 1 := by
    rcases eq_or_eq_neg_of_sq_eq_sq (a := LinearMap.det L) (b := 1)
      (by rw [sq,hd,one_pow]) with h|h <;> simp [h]
  have hL : MeasurePreserving L volume volume := by
    have h := L.continuous_of_finiteDimensional.measurable
    refine ⟨h, ?_⟩
    ext s hs
    rw [Measure.map_apply h hs, volume.addHaar_preimage_linearMap
      (show LinearMap.det L ≠ 0 by intro e; simp [e] at hd), abs_inv, hab]
    simp
  have he : exchange i = (fun x : Vec m => x + Pi.single i turn) ∘ L := by
    ext x j; by_cases h : j = i <;> simp [exchange, L, flipLin, h, slack]; ring
  rw [he]
  exact (measurePreserving_add_right volume _).comp hL

lemma full_exchange (i : Fin m) (x : Vec m) :
    full (exchange i x) = full x ∘ Equiv.swap 0 i.succ := by
  ext j
  cases j using Fin.cases with
  | zero => simp [full, join, slack_exchange]
  | succ j =>
    by_cases h : j = i
    · simp [h,full, join, exchange]
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun he => h (Fin.succ_injective _ he))]
      simp [full, join, exchange,h]

theorem score_full (x : Vec m) : score x = ∑ j, sin (full x j) := by
  rw [Fin.sum_univ_succ]; simp [full,join,score,add_comm]

lemma coord_null (i : Fin m) : volume {x : Vec m | x i = 0} = 0 := by
  let f : Vec m →ₗ[ℝ] ℝ := LinearMap.proj i
  have h : LinearMap.ker f ≠ ⊤ := by
    intro he
    have hk : Pi.single i 1 ∈ LinearMap.ker f := he.symm ▸ Submodule.mem_top
    simp [LinearMap.mem_ker, f] at hk
  exact volume.addHaar_submodule _ h

theorem exchange_law (i : Fin m) : MeasurePreserving (exchange i) (law m) (law m) := by
  have hp := exchange_volume i
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, law_apply, law_apply,
    ← hp.measure_preimage (hs.inter measurable_simplex).nullMeasurableSet]
  congr 1
  apply measure_congr
  have h : ∀ᵐ x : Vec m ∂volume, x i ≠ 0 := ae_iff.mpr (by simpa using coord_null i)
  have h' : ∀ᵐ x : Vec m ∂volume, slack x ≠ 0 := by
    filter_upwards [hp.quasiMeasurePreserving.ae h] with x hx
    simpa [exchange] using hx
  filter_upwards [h,h'] with x hx hx'
  simp only [mem_inter_iff, mem_preimage]
  apply and_congr_right; intro _
  have eq (y : Vec m) (hy : slack y ≠ 0) :
      y ∈ simplex m ↔ ∀ j, 0 ≤ full y j := by
    have : ∑ j, y j < turn ↔ 0 ≤ slack y := by
      rw [← sub_pos, lt_iff_le_and_ne]; exact and_iff_left (Ne.symm hy)
    simp [simplex, full, join, Fin.forall_fin_succ, this, and_comm]
  rw [eq x hx', eq _ (by rw [slack_exchange]; exact hx), full_exchange]
  exact (Equiv.swap 0 i.succ).surjective.forall (p := fun j => 0 ≤ full x j)

theorem ae_injective (hm : 2 ≤ m) : ∀ᵐ x ∂law m, Function.Injective (full x) := by
  have distinct (i j : Fin m) (hne : i ≠ j) : ∀ᵐ x ∂law m, x i ≠ x j := by
    apply ae_iff.mpr
    simp only [ne_eq,not_not,law_apply]
    rw [measure_mono_null inter_subset_left (no_ties i j hne),mul_zero]
  have other (i : Fin m) : ∀ᵐ x ∂law m, slack x ≠ x i := by
    let j : Fin m := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
    have h : j ≠ i := by
      unfold j; split <;> intro he <;> have := congrArg Fin.val he <;> simp at this <;> omega
    filter_upwards [(exchange_law j).quasiMeasurePreserving.ae (distinct j i h)] with x hx
    simpa [exchange,h.symm] using hx
  filter_upwards [ae_all_iff.mpr other, ae_all_iff.mpr (fun i => ae_all_iff.mpr
    (fun j => ae_all_iff.mpr (distinct i j)))] with x ho hd
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [full,join]
  · exact fun h => (ho _ h).elim
  · exact fun h => (ho _ h.symm).elim
  · exact fun h => by_contra fun ne => hd _ _ ne h

def sector (j : Fin (m + 1)) : Set (Vec m) :=
  {x | score x ≤ π ∧ ∀ i, full x i ≤ full x j}

lemma continuous_full (j : Fin (m + 1)) : Continuous (fun x : Vec m => full x j) := by
  cases j using Fin.cases <;> simp [full,join,slack] <;> fun_prop

lemma measurable_sector (i : Fin (m + 1)) : MeasurableSet (sector i) := by
  change MeasurableSet ({x : Vec m | score x ≤ π} ∩ {x | ∀ j, full x j ≤ full x i})
  simp only [ofPred_forall]
  exact (measurableSet_le continuous_score.measurable measurable_const).inter
    (MeasurableSet.iInter fun j => measurableSet_le (continuous_full j).measurable
      (continuous_full i).measurable)

theorem sector_eq (i : Fin (m + 1)) : law m (sector i) = law m (sector 0) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    rw [← (exchange_law i).measure_preimage (measurable_sector 0).nullMeasurableSet]
    apply congrArg (fun s => law m s)
    ext x
    simp only [sector,mem_preimage,mem_ofPred_eq,score_full,full_exchange,Function.comp_apply,
      Equiv.swap_apply_left]
    rw [Equiv.sum_comp (Equiv.swap 0 i.succ) (fun j => sin (full x j)),
      (Equiv.swap 0 i.succ).surjective.forall (p := fun j => full x j ≤ full x i.succ)]

theorem largest_sector (hm : 2 ≤ m) (j : Fin (m + 1)) :
    1 - p (m + 1) = (m + 1 : ℝ) * (law m).real (sector j) := by
  have he : {x : Vec m | score x ≤ π} = ⋃ i : Fin (m + 1), sector i := by
    ext x; rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (full x) Finset.univ_nonempty
      exact ⟨i,hx,fun j => hi j (Finset.mem_univ _)⟩
    · rintro ⟨i,h⟩; exact h.1
  have hd : Pairwise (Function.onFun (AEDisjoint (law m)) sector) := by
    intro i k h
    change law m (sector i ∩ sector k) = 0
    rw [← compl_compl (sector i ∩ sector k), ← mem_ae_iff]
    filter_upwards [ae_injective hm] with x hx
    change ¬ x ∈ sector i ∩ sector k
    exact fun ⟨a,b⟩ => h (hx (le_antisymm (b.2 i) (a.2 k)))
  rw [failure,he,measureReal_def,measure_iUnion₀ hd
    (fun i => (measurable_sector i).nullMeasurableSet)]
  simp [sector_eq,tsum_fintype,measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_add]
end Ngon
