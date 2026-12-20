import RawCounts
open Finset
noncomputable section
namespace Corner.Mesh
def rawRemoval (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h m : ℕ) :=
  ∑ b : Phase, rawKernel p q h m (indexChild a b h m) (reverseChild a b h m)*W b m
def rawRemainder (p q : ℝ) (a : Phase) (W : Phase → ℕ → ℝ) (h : ℕ) :=
  rawTotal p q h - ∑ m ∈ range h, rawRemoval p q a W h m
def ExactDeletion (p q : Bias) (W : Phase → ℕ → ℝ) :=
  ∀ h : ℕ, 4 ≤ h → ∀ a : Phase,
    let x := phase p a.1
    let y := phase q a.2
    W a h = excursionMass x h * excursionMass y h * rawRemainder x y a W h
variable {W : Phase → ℕ → ℝ} {w : ℕ → ℝ} {p q : Bias}
lemma raw_remainder {x y : ℝ} (hp : 0 < x ∧ x < 1) (hq : 0 < y ∧ y < 1) {h : ℕ}
    (hh : 0 < h) (a : Phase) (W : Phase → ℕ → ℝ) :
    rawRemainder x y a W h = pairScale x y h * residualCount x y a W h := by
  rw [rawRemainder,total_eq hp hq hh,residualCount,mul_sub,mul_sum]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [rawRemoval,removed,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [raw_eq hp hq hh,mul_assoc]; rfl
theorem ExactDeletion.balance (d : ExactDeletion p q W) : Balance p q W := by
  intro h hh a
  have h0 : 0 < h := by omega
  have x := phase_ok p a.1
  have y := phase_ok q a.2
  rw [d h hh a,raw_remainder x y h0,normalized,phaseMass]
  linear_combination residualCount (phase p a.1) (phase q a.2) a W h * scale_cancels x y h0
theorem recurrence_of_deletion (s : SplitMass W w) (d : ExactDeletion p q W) :
    Rec w := scalar_recurrence s d.balance
theorem exponent_of_deletion (s : SplitMass W (pop p q)) (d : ExactDeletion p q W)
    (g : ¬surfaceOrder (pop p q)) :
    Scale (pop p q) (-(1+alpha)) (fun _ => True) :=
  scalar_height s d.balance g
#print axioms recurrence_of_deletion
#print axioms exponent_of_deletion
end Corner.Mesh
