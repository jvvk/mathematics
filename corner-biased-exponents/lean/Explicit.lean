import Full
open Set MeasureTheory Filter
noncomputable section
namespace Corner
/-- Two-sided bounds with the radicals written out, using the actual infinite product law. -/
theorem exponents (p q : Bias) :
    law p q {w | ∀ x, (component w x).Finite} = 1 ∧
    Scale (fun n => (law p q).real (long origin n)) (-((5-Real.sqrt 17)/4)) (fun _ => True) ∧
    Scale (fun n => (law p q).real (exactDiam origin n) /
      (∫ w in exactDiam origin n, ((↑(component w origin).ncard : ℝ)⁻¹) ∂law p q))
        ((1+Real.sqrt 17)/4) Odd := by
  rw [←gamma_value,←delta_value]
  exact Corner.full p q
#print axioms exponents
end Corner
