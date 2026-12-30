import LeanProofs.NgonHalfDisc.Model
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc

/-! Rotating about a label, sorting, and changing to spacings. -/
noncomputable section
open MeasureTheory Real Set
open scoped ENNReal
namespace Ngon
variable {m : ℕ}

theorem measurable_cube : MeasurableSet (cube m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem iid_eq (m : ℕ) :
    iid m = ((ENNReal.ofReal turn)⁻¹ ^ m) • volume.restrict (cube m) := by
  unfold iid cube
  rw [show (volume : Measure (Vec m)) = Measure.pi (fun _ => volume) from rfl,
    Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  simp [uniform, Measure.pi_pi, Finset.prod_mul_distrib]

theorem ae_cube : ∀ᵐ θ ∂iid m, θ ∈ cube m := by
  rw [iid_eq]
  exact (ae_restrict_mem measurable_cube).filter_mono (Measure.ae_smul_measure_le _)

theorem rotate {a : ℝ} (ha : a ∈ Ico 0 turn) :
    MeasurePreserving (rel a) uniform uniform := by
  have hm : Measurable (rel a) := by
    unfold rel
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) (by fun_prop)
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  simp only [uniform, smul_apply, Measure.restrict_apply' measurableSet_Ico]
  congr 1
  let A := s ∩ Ico 0 (turn - a)
  let B := s ∩ Ico (turn - a) turn
  have ma : MeasurableSet A := hs.inter measurableSet_Ico
  have mb : MeasurableSet B := hs.inter measurableSet_Ico
  have e : s ∩ Ico 0 turn = A ∪ B := by
    ext x; simp only [A,B,mem_union,mem_inter_iff,mem_Ico]
    obtain ⟨_,_⟩ := ha
    constructor
    · rintro ⟨h,l,u⟩
      rcases lt_or_ge x (turn-a) with h'|h'
      · exact Or.inl ⟨h,l,h'⟩
      · exact Or.inr ⟨h,h',u⟩
    · rintro (⟨h,l,u⟩ | ⟨h,l,u⟩) <;> exact ⟨h,by linarith,by linarith⟩
  have d : Disjoint A B := disjoint_left.mpr fun _ h k => (not_le.mpr h.2.2) k.2.1
  let f := fun x : ℝ => x + -a
  let g := fun x : ℝ => x + (-a + turn)
  have e' : rel a ⁻¹' s ∩ Ico 0 turn = f ⁻¹' A ∪ g ⁻¹' B := by
    ext x
    simp only [rel, mem_preimage, mem_inter_iff, mem_Ico, mem_union, f, g, A, B,
      ← add_assoc, ← sub_eq_add_neg]
    obtain ⟨_,_⟩ := ha
    split
    · constructor
      · rintro ⟨h,l,u⟩; exact Or.inr ⟨h,by linarith,by linarith⟩
      · rintro (⟨h,l,u⟩ | ⟨h,l,u⟩)
        · linarith
        · exact ⟨h,by linarith,by linarith⟩
    · constructor
      · rintro ⟨h,l,u⟩; exact Or.inl ⟨h,by linarith,by linarith⟩
      · rintro (⟨h,l,u⟩ | ⟨h,l,u⟩)
        · exact ⟨h,by linarith,by linarith⟩
        · linarith
  have d' : Disjoint (f ⁻¹' A) (g ⁻¹' B) := by
    apply disjoint_left.mpr
    intro x h k
    have l : 0 ≤ x + -a := h.2.1
    have u : x + (-a + turn) < turn := k.2.2
    linarith
  rw [e, e', measure_union d mb, measure_union d' (mb.preimage (by unfold g; fun_prop))]
  exact congrArg₂ (· + ·) (measure_preimage_add_right volume _ A)
    (measure_preimage_add_right volume _ B)

theorem rest_law (m : ℕ) : MeasurePreserving rest (iid (m + 1)) (iid m) := by
  let f : ℝ × Vec m → Vec m := fun z i => rel z.1 (z.2 i)
  have hf : Measurable f := by
    apply Measurable.of_eval
    intro i
    unfold f rel
    exact Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
      (by fun_prop) (by fun_prop)
  have hp : MeasurePreserving f (uniform.prod (iid m)) (iid m) := by
    refine ⟨hf, ?_⟩
    ext s hs
    rw [Measure.map_apply hf hs, Measure.prod_apply (hs.preimage hf)]
    have ha : ∀ᵐ a ∂uniform, a ∈ Ico 0 turn :=
      (ae_restrict_mem measurableSet_Ico).filter_mono (Measure.ae_smul_measure_le _)
    calc
      _ = ∫⁻ _ : ℝ, iid m s ∂uniform := by
        apply lintegral_congr_ae
        filter_upwards [ha] with a ha
        exact (measurePreserving_pi (fun _ : Fin m => uniform) (fun _ => uniform)
          (f := fun _ => rel a) (fun _ => rotate ha)).measure_preimage hs.nullMeasurableSet
      _ = _ := by simp
  have h := hp.comp (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => uniform) 0)
  simpa only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.removeNth,
    Fin.succAbove_zero,
    Equiv.coe_fn_symm_mk, Function.comp_def, f, rest, iid] using! h

def permute (σ : Equiv.Perm (Fin m)) (x : Vec m) := x ∘ σ

theorem perm_law (σ : Equiv.Perm (Fin m)) : MeasurePreserving (permute σ) volume volume := by
  simpa only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft',
    Equiv.symm_symm, eq_rec_constant, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    permute, Function.comp_def] using!
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm

theorem no_ties (i j : Fin m) (hij : i ≠ j) :
    volume {x : Vec m | x i = x j} = 0 := by
  let f : Vec m →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i -
    LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j
  have h : LinearMap.ker f ≠ ⊤ := by
    intro he
    have hk : Pi.single i 1 ∈ LinearMap.ker f := he.symm ▸ Submodule.mem_top
    simp [LinearMap.mem_ker, f, hij.symm] at hk
  have e : {x : Vec m | x i = x j} = (LinearMap.ker f : Set (Vec m)) := by
    ext x; simp [LinearMap.mem_ker, f, sub_eq_zero]
  rw [e, volume.addHaar_submodule _ h]

theorem measurable_chamber : MeasurableSet (chamber m) := by
  change MeasurableSet (cube m ∩ {x : Vec m | Monotone x})
  apply measurable_cube.inter
  simp only [Monotone, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)

theorem sorting (s : Set (Vec m)) :
    ordered ⁻¹' s ∩ cube m = ⋃ σ : Equiv.Perm (Fin m), permute σ ⁻¹' (s ∩ chamber m) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨h,hc⟩
    exact ⟨Tuple.sort x, h, fun _ _ => hc _ trivial, Tuple.monotone_sort x⟩
  · rintro ⟨σ, hs, hc, hm⟩
    constructor
    · change ordered x ∈ s
      rw [show ordered x = permute σ x from (Tuple.comp_sort_eq_comp_iff_monotone.mpr hm).symm]
      exact hs
    · intro i _
      simpa [permute] using hc (σ.symm i) trivial

theorem sorted_volume {s : Set (Vec m)} (hs : MeasurableSet s) :
    volume (ordered ⁻¹' s ∩ cube m) = (m.factorial : ℝ≥0∞) * volume (s ∩ chamber m) := by
  have h := hs.inter measurable_chamber
  rw [sorting, measure_iUnion₀ _ (fun σ => (h.preimage (perm_law σ).measurable).nullMeasurableSet)]
  · simp_rw [fun σ => (perm_law σ).measure_preimage h.nullMeasurableSet]
    simp [tsum_fintype, Fintype.card_perm]
  · intro σ ρ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show (σ : Fin m → Fin m) ≠ ρ from
      fun e => hne (Equiv.ext (congrFun e)))
    apply measure_mono_null _ (no_ties _ _ hi)
    rintro x ⟨⟨_,_,h₁⟩,⟨_,_,h₂⟩⟩
    exact congrFun ((Tuple.comp_sort_eq_comp_iff_monotone.mpr h₁).trans
      (Tuple.comp_sort_eq_comp_iff_monotone.mpr h₂).symm) i

def diffLin (m : ℕ) : Vec m →ₗ[ℝ] Vec m where
  toFun := diff
  map_add' x y := by
    ext i
    simp only [diff, Pi.add_apply]
    generalize i.castSucc = k
    cases k using Fin.cases <;> simp [path]; ring
  map_smul' c x := by
    ext i
    simp only [diff, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    generalize i.castSucc = k
    cases k using Fin.cases <;> simp [path, mul_sub]

theorem det_diff (m : ℕ) : LinearMap.det (diffLin m) = 1 := by
  have aux (i j : Fin m) (h : i ≤ j) : path (Pi.single j 1) i.castSucc = 0 := by
    generalize he : i.castSucc = k
    cases k using Fin.cases with
    | zero => simp [path]
    | succ k =>
      have hk : k ≠ j := by
        have ht := congrArg Fin.val he
        simp only [Fin.val_castSucc, Fin.val_succ] at ht
        omega
      simp [path, hk]
  rw [← LinearMap.det_toMatrix', Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro i _
    rw [LinearMap.toMatrix'_apply]
    change diff (Pi.single i 1) i = _
    simp [diff, aux i i le_rfl]
  · intro i j hij
    change i < j at hij
    rw [LinearMap.toMatrix'_apply]
    change diff (Pi.single j 1) i = _
    simp [diff, aux i j hij.le, hij.ne]

def density (m : ℕ) : ℝ≥0∞ := (m.factorial : ℝ≥0∞) / ENNReal.ofReal turn ^ m

theorem measurable_simplex : MeasurableSet (simplex m) := by
  change MeasurableSet ({x : Vec m | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i < turn})
  simp only [ofPred_forall]
  exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const
    (measurable_pi_apply i)).inter (measurableSet_lt (by fun_prop) measurable_const)

theorem gap_law {s : Set (Vec m)} (hs : MeasurableSet s) :
    iid (m + 1) (gaps ⁻¹' s) = density m * volume (s ∩ simplex m) := by
  let t := diff (m := m) ⁻¹' s
  have ht : MeasurableSet t := hs.preimage (diffLin m).continuous_of_finiteDimensional.measurable
  have ho : MeasurableSet (ordered ⁻¹' t ∩ cube m) := by
    rw [sorting]
    exact MeasurableSet.iUnion fun σ =>
      (ht.inter measurable_chamber).preimage (perm_law σ).measurable
  have he : gaps ⁻¹' s =ᵐ[iid (m + 1)] rest ⁻¹' (ordered ⁻¹' t ∩ cube m) := by
    filter_upwards [ae_cube] with θ hθ
    have hr : rest θ ∈ cube m := fun _ _ => rel_mem (hθ _ trivial) (hθ _ trivial)
    exact (and_iff_left hr).symm
  have hd : t ∩ chamber m = diffLin m ⁻¹' (s ∩ simplex m) := by
    ext x
    exact and_congr Iff.rfl (chamber_iff x)
  rw [measure_congr he, (rest_law m).measure_preimage ho.nullMeasurableSet,
    iid_eq, smul_apply, Measure.restrict_apply' measurable_cube, inter_assoc, inter_self,
    sorted_volume ht, hd, volume.addHaar_preimage_linearMap
      (show LinearMap.det (diffLin m) ≠ 0 by rw [det_diff]; norm_num), det_diff]
  simp [density, div_eq_mul_inv, mul_assoc, ENNReal.inv_pow, mul_comm]

end Ngon
