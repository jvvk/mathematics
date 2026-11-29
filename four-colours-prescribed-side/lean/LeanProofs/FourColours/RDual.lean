import Mathlib

/-!
# Lemma R, unit R1: the dual group `ℚ̂` and its Haar measure

`ℚ̂` is built concretely as the additive maps `ℚ → ℝ/ℤ`, a closed subgroup of the countable product
`ℚ → AddCircle 1`, hence a compact second-countable abelian group. Its Haar probability `haarQ` satisfies the
orthogonality relation `∫ e(χ(q)) dχ = 0` for `q ≠ 0`, with `e = AddCircle.toCircle`.
-/

open MeasureTheory Set Filter Topology

namespace Erdos189Par.RDual

/-- The circle `ℝ/ℤ`. -/
abbrev T := AddCircle (1 : ℝ)

/-- The characters of `ℚ`, as a subgroup of `ℚ → ℝ/ℤ`. -/
def dualSub : AddSubgroup (ℚ → T) where
  carrier := {χ | ∀ x y, χ (x + y) = χ x + χ y}
  add_mem' := by
    intro a b ha hb x y
    simp only [Pi.add_apply, ha x y, hb x y]; abel
  zero_mem' := by intro x y; simp
  neg_mem' := by
    intro a ha x y
    simp only [Pi.neg_apply, ha x y]; abel

lemma isClosed_dualSub : IsClosed (dualSub : Set (ℚ → T)) := by
  have : (dualSub : Set (ℚ → T)) = ⋂ x : ℚ, ⋂ y : ℚ, {χ : ℚ → T | χ (x + y) = χ x + χ y} := by
    ext χ; simp [dualSub]
  rw [this]
  exact isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))

/-- `ℚ̂`. -/
abbrev QD := ↥dualSub

instance : CompactSpace QD := isCompact_iff_compactSpace.mp isClosed_dualSub.isCompact

instance : SecondCountableTopology QD :=
  TopologicalSpace.Subtype.secondCountableTopology (dualSub : Set (ℚ → T))

instance : MeasurableSpace QD := borel QD

instance : BorelSpace QD := ⟨rfl⟩

/-- The Haar probability on `ℚ̂`. -/
noncomputable def haarQ : Measure QD := Measure.addHaarMeasure ⊤

instance : (haarQ).IsAddHaarMeasure := by unfold haarQ; infer_instance

instance : IsProbabilityMeasure haarQ := by
  constructor
  unfold haarQ
  have h := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts QD))
  simpa using h

/-- `e(t) = exp(2πit)` as a complex number. -/
noncomputable def ec (t : T) : ℂ := (AddCircle.toCircle t : ℂ)

lemma ec_add (s t : T) : ec (s + t) = ec s * ec t := by
  unfold ec; rw [AddCircle.toCircle_add]; rfl

lemma ec_half : ec ((1 / 2 : ℝ) : T) = -1 := by
  unfold ec
  rw [AddCircle.toCircle_apply_mk]
  simp only [Circle.coe_exp]
  rw [show (2 * Real.pi / 1 * (1 / 2 : ℝ) : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]

/-- The character of `ℚ` given by `x ↦ x / (2q)`. -/
noncomputable def halfChar (q : ℚ) : QD :=
  ⟨fun x => ((((x : ℝ) / (2 * q) : ℝ)) : T), by
    intro x y
    simp only [Rat.cast_add, add_div]
    rfl⟩

lemma halfChar_apply_self {q : ℚ} (hq : q ≠ 0) : (halfChar q).1 q = ((1 / 2 : ℝ) : T) := by
  simp only [halfChar]
  congr 1
  have : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  field_simp

/-- **Orthogonality.** -/
theorem integral_ec {q : ℚ} (hq : q ≠ 0) : ∫ χ : QD, ec (χ.1 q) ∂haarQ = 0 := by
  set I := ∫ χ : QD, ec (χ.1 q) ∂haarQ
  have h := integral_add_right_eq_self (μ := haarQ) (fun χ : QD => ec (χ.1 q)) (halfChar q)
  have e : (fun χ : QD => ec ((χ + halfChar q).1 q)) = fun χ => -ec (χ.1 q) := by
    funext χ
    show ec (χ.1 q + (halfChar q).1 q) = _
    rw [ec_add, halfChar_apply_self hq, ec_half, mul_neg_one]
  rw [e, integral_neg] at h
  -- `-I = I`
  have : (2 : ℂ) * I = 0 := by linear_combination -h
  simpa using this

lemma continuous_eval (q : ℚ) : Continuous fun χ : QD => χ.1 q :=
  (continuous_apply q).comp continuous_subtype_val

lemma continuous_ec : Continuous ec := by unfold ec; fun_prop

lemma eval_zero (χ : QD) : χ.1 0 = 0 := by
  have h := χ.2 0 0
  simp only [add_zero] at h
  exact (add_eq_left.mp h.symm)

lemma integral_ec_zero : ∫ χ : QD, ec (χ.1 0) ∂haarQ = 1 := by
  simp [eval_zero, ec]

end Erdos189Par.RDual
