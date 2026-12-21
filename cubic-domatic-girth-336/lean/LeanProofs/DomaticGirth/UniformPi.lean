/-
Copyright (c) 2026 Vamshi Jandhyala. All rights reserved.
Released under Apache 2.0 license.
-/
module

public import LeanProofs.Vendor.TauCetiLLL.VariableModel
public import Mathlib.Probability.UniformOn

/-!
# Uniform product spaces and events determined by blocks of coordinates

Generic tools for the probability layer of `CycleModel.exists_colouring`. The sample space is
`ι → X` with `ι` and `X` finite, under the product `μ` of uniform measures.

* `Determined T A`: membership in `A` depends only on the coordinates in `T`;
  `measurableSet_of_determined` turns this into measurability for the block σ-algebra.
* `measure_inter_of_disjoint`: events determined by disjoint blocks are independent;
  `measure_inter_biInter`: the same for a family of pairwise disjoint blocks.
* `measure_coord`: an event on one coordinate has measure (count) / `card X`.
* `measure_le_of_fibres`: a bound on every fibre of a map bounds the whole measure.
* `exists_avoid`: the symmetric Lovász local lemma for block-determined events (vendored
  `TauCeti` local lemma), concluding with a point outside every bad event.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset

namespace DomaticGirth

namespace UniformPi

variable {ι X : Type*}

/-- Membership in `A` depends only on the coordinates in `T`. -/
def Determined (T : Set ι) (A : Set (ι → X)) : Prop :=
  ∀ ω ω' : ι → X, (∀ i ∈ T, ω i = ω' i) → (ω ∈ A ↔ ω' ∈ A)

theorem Determined.mono {T T' : Set ι} {A : Set (ι → X)} (h : Determined T A) (hT : T ⊆ T') :
    Determined T' A :=
  fun ω ω' he => h ω ω' fun i hi => he i (hT hi)

theorem Determined.compl {T : Set ι} {A : Set (ι → X)} (h : Determined T A) :
    Determined T Aᶜ :=
  fun ω ω' he => not_congr (h ω ω' he)

theorem Determined.inter {S T : Set ι} {A B : Set (ι → X)} (hA : Determined S A)
    (hB : Determined T B) : Determined (S ∪ T) (A ∩ B) :=
  fun ω ω' he => and_congr (hA ω ω' fun i hi => he i (Or.inl hi))
    (hB ω ω' fun i hi => he i (Or.inr hi))

theorem determined_univ (T : Set ι) : Determined T (Set.univ : Set (ι → X)) :=
  fun _ _ _ => Iff.rfl

/-- An event on one coordinate is determined by that coordinate. -/
theorem determined_coord (z : ι) (p : X → Prop) : Determined {z} {ω : ι → X | p (ω z)} :=
  fun ω ω' he => by simp only [Set.mem_ofPred_eq, he z rfl]

section Measurable

variable [Finite ι] [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Every subset of the finite sample space is measurable. -/
theorem measurableSet_all (A : Set (ι → X)) : MeasurableSet A :=
  (Set.toFinite A).measurableSet

theorem measurableSet_of_determined {T : Set ι} {A : Set (ι → X)} (h : Determined T A) :
    MeasurableSet[blockSigma (fun i (ω : ι → X) => ω i) T] A := by
  rw [blockSigma_eq_comap_restrict]
  refine ⟨(fun (ω : ι → X) (i : T) => ω i) '' A, (Set.toFinite _).measurableSet, ?_⟩
  ext ω
  constructor
  · rintro ⟨a, ha, he⟩
    exact (h a ω fun i hi => congrFun he ⟨i, hi⟩).1 ha
  · exact fun hω => ⟨ω, hω, rfl⟩

end Measurable

variable [Fintype ι] [Finite X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

variable (ι X) in
/-- The uniform product measure on `ι → X`. -/
noncomputable def μ : Measure (ι → X) := Measure.pi fun _ : ι => uniformOn (Set.univ : Set X)

instance : IsProbabilityMeasure (μ ι X) := by unfold μ; infer_instance

omit [MeasurableSingletonClass X] in
theorem iIndepFun_coord : iIndepFun (fun i (ω : ι → X) => ω i) (μ ι X) :=
  iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

/-- Events determined by disjoint blocks are independent. -/
theorem measure_inter_of_disjoint {S T : Set ι} {A B : Set (ι → X)} (hA : Determined S A)
    (hB : Determined T B) (hST : Disjoint S T) : μ ι X (A ∩ B) = μ ι X A * μ ι X B :=
  (Indep_iff _ _ _).1 (indep_blockSigma_of_disjoint iIndepFun_coord
    (fun _ => measurable_pi_apply _) hST) A B
    (measurableSet_of_determined hA) (measurableSet_of_determined hB)

/-- Events determined by pairwise disjoint blocks, all disjoint from the block of `C`, are
independent of each other and of `C`. -/
theorem measure_inter_biInter {F : Set ι} {G : ℕ → Set ι} {C : Set (ι → X)}
    {Y : ℕ → Set (ι → X)} (hC : Determined F C) (hY : ∀ k, Determined (G k) (Y k)) (m : ℕ)
    (hFG : ∀ k < m, Disjoint F (G k)) (hGG : ∀ k < m, ∀ l < m, k ≠ l → Disjoint (G k) (G l)) :
    μ ι X (C ∩ ⋂ k ∈ Finset.range m, Y k) = μ ι X C * ∏ k ∈ Finset.range m, μ ι X (Y k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hdet : Determined (F ∪ ⋃ k ∈ Finset.range m, G k) (C ∩ ⋂ k ∈ Finset.range m, Y k) := by
      intro ω ω' he
      refine and_congr (hC ω ω' fun i hi => he i (Or.inl hi)) ?_
      simp only [Set.mem_iInter]
      refine forall_congr' fun k => forall_congr' fun hk => hY k ω ω' fun i hi => he i ?_
      exact Or.inr (Set.mem_biUnion hk hi)
    have hdisj : Disjoint (F ∪ ⋃ k ∈ Finset.range m, G k) (G m) := by
      refine Disjoint.union_left (hFG m (by omega)) ?_
      refine Set.disjoint_iUnion₂_left.2 fun k hk => hGG k ?_ m (by omega) ?_
      · have := Finset.mem_range.1 hk; omega
      · have := Finset.mem_range.1 hk; omega
    rw [Finset.range_add_one, Finset.set_biInter_insert, Set.inter_comm (Y m), ← Set.inter_assoc,
      measure_inter_of_disjoint hdet (hY m) hdisj,
      ih (fun k hk => hFG k (by omega)) (fun k hk l hl => hGG k (by omega) l (by omega)),
      Finset.prod_insert Finset.notMem_range_self, mul_assoc, mul_comm (μ ι X (Y m))]

/-- An event on one coordinate has measure (count) / `card X`. -/
theorem measure_coord [Fintype X] (z : ι) (p : X → Prop) [DecidablePred p] :
    μ ι X {ω | p (ω z)} = #(Finset.univ.filter p) / Fintype.card X := by
  have hpres := measurePreserving_eval (fun _ : ι => uniformOn (Set.univ : Set X)) z
  have hs : {ω : ι → X | p (ω z)} = Function.eval z ⁻¹' ↑(Finset.univ.filter p) := by
    ext ω; simp
  rw [μ, hs, hpres.measure_preimage (Set.toFinite _).measurableSet.nullMeasurableSet,
    uniformOn_univ, Measure.count_apply_finset]

theorem measureReal_coord [Fintype X] (z : ι) (p : X → Prop) [DecidablePred p] :
    (μ ι X).real {ω | p (ω z)} = #(Finset.univ.filter p) / Fintype.card X := by
  rw [measureReal_def, measure_coord, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

theorem measureReal_inter_of_disjoint {S T : Set ι} {A B : Set (ι → X)} (hA : Determined S A)
    (hB : Determined T B) (hST : Disjoint S T) :
    (μ ι X).real (A ∩ B) = (μ ι X).real A * (μ ι X).real B := by
  simp only [measureReal_def, measure_inter_of_disjoint hA hB hST, ENNReal.toReal_mul]

/-- A bound on every fibre of a map bounds the whole measure. -/
theorem measure_le_of_fibres {Y : Type*} [Finite Y] (f : (ι → X) → Y) (B : Set (ι → X))
    (p : ENNReal) (h : ∀ y, μ ι X (f ⁻¹' {y} ∩ B) ≤ p * μ ι X (f ⁻¹' {y})) : μ ι X B ≤ p := by
  have := Fintype.ofFinite Y
  have hsum : ∀ ν : Measure (ι → X), ∑ y, ν (f ⁻¹' {y}) = ν Set.univ := fun ν => by
    rw [sum_measure_preimage_singleton _ fun y _ => measurableSet_all _, Finset.coe_univ,
      Set.preimage_univ]
  calc μ ι X B = (μ ι X).restrict B Set.univ := by rw [Measure.restrict_apply_univ]
    _ = ∑ y, (μ ι X).restrict B (f ⁻¹' {y}) := (hsum _).symm
    _ = ∑ y, μ ι X (f ⁻¹' {y} ∩ B) := by
        simp only [Measure.restrict_apply (measurableSet_all _)]
    _ ≤ ∑ y, p * μ ι X (f ⁻¹' {y}) := Finset.sum_le_sum fun y _ => h y
    _ = p := by rw [← Finset.mul_sum, hsum, measure_univ, mul_one]

/-- **Lovász local lemma for block-determined events.** If every bad event `A k` is determined by
the coordinates in `vbl k`, has probability at most `p`, shares coordinates with at most `d` other
events, and `e p (d + 1) ≤ 1`, some point avoids every bad event. -/
theorem exists_avoid [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ] (A : κ → Set (ι → X))
    (vbl : κ → Finset ι) (hA : ∀ k, Determined (vbl k : Set ι) (A k)) {p : ℝ} {d : ℕ}
    (hd : ∀ k, #(dependencyNbhd vbl k) ≤ d) (hp : ∀ k, (μ ι X).real (A k) ≤ p)
    (h : Real.exp 1 * p * (d + 1) ≤ 1) : ∃ ω, ∀ k, ω ∉ A k := by
  have hpos := measure_iInter_compl_pos_of_isDependencyDigraph (μ := μ ι X)
    (fun k => measurableSet_all _)
    (isDependencyDigraph_dependencyNbhd_pi fun k => measurableSet_of_determined (hA k)) hd hp h
  obtain ⟨ω, hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact ⟨ω, fun k => Set.mem_iInter.1 hω k⟩

end UniformPi

end DomaticGirth
