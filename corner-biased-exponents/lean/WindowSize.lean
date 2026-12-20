import OccupiedLaw
import PassageBounds
open Set MeasureTheory Filter
noncomputable section
namespace Corner.Duration
open Bands
def WideEnough (p q : Bias) (M : ℕ) := 0<M ∧ ∀ b d a, 9 ≤ M*flux (effective p q b d a)
lemma wide_exists (p q : Bias) : ∃ M, WideEnough p q M := by
  obtain ⟨M,t⟩ := exists_nat_gt (max (9/flux p.val) (9/flux q.val))
  have x := flux_pos p.property
  have y := flux_pos q.property
  obtain ⟨i,j⟩ := max_lt_iff.mp t
  have z := (div_lt_iff₀ x).mp i
  have w := (div_lt_iff₀ y).mp j
  refine ⟨M,?_,?_⟩
  · exact_mod_cast (show (0:ℝ)<M from lt_trans (by positivity) i)
  intro b d a
  have h (r : ℝ) : flux (1-r) = flux r := by unfold flux; ring
  unfold effective marginal
  split_ifs <;> first | exact z.le | exact w.le | rw [h]; exact z.le | rw [h]; exact w.le
variable {p q : Bias} {M k j h : ℕ} {H : ℤ}
lemma WideEnough.estimate (v : WideEnough p q M) (b : Bool) (d a : ℤ)
    (u : 0<h) (r : M*h^2*j ≤ k) (x : 0<H) (y : H ≤ h+1) :
    miss (effective p q b d a) H k 1 ≤ (1/2:ℝ)^j * resistance (effective p q b d a) 1 := by
  have hp := effective_ok p q b d a
  apply miss_decay hp x _ r (by omega) (by omega)
  have t : (H:ℝ) ≤ (h:ℝ)+1 := by exact_mod_cast y
  have l : (1:ℝ) ≤ h := by exact_mod_cast u
  have z : resistance (effective p q b d a) H ≤ 3*(h:ℝ) := by
    unfold resistance; split <;> linarith
  push_cast
  have f := pow_le_pow_left₀ (resistance_pos hp x).le z 2
  linarith only [f,mul_le_mul_of_nonneg_right (v.2 b d a) (sq_nonneg (h:ℝ))]
end Corner.Duration
