import TallyCount84
import DetectEq84
import HookAv84
import Series84

/-! # Stanley's Problem 84

This proof uses the paper's original definition of Fset. Signed counts of
invariant subsets give an independent derivation of the long-cycle formula.
-/
open Long Finset
namespace Commutator84

/-- Theorem 1, with the denominator cleared. The sole hypothesis is oddness. -/
theorem unconditional (n : ℕ) (hn : Odd n) :
    (n + 1) * (Fset n).card = 2 * n * n.factorial := by
  have key : (Fset n).card = (∑ k ∈ range n, (-1:ℚ)^k * (fact n / dim n k)) := by
    apply mul_left_cancel₀ (fact_pos n).ne'
    rw [← tally_count, ← detector_sum]
    exact sum_congr rfl fun g _ => sum_congr rfl fun h _ =>
      (detector_eq hn.pos (cm g h)).symm
  have h := hook_series n hn
  rw [← key] at h
  unfold fact at h
  exact_mod_cast h

/-- The quotient is exact by the preceding identity. -/
theorem stanley84 (n : ℕ) (hn : Odd n) :
    (Fset n).card = (2 * n * n.factorial) / (n + 1) :=
  Nat.eq_div_of_mul_eq_right (Nat.succ_ne_zero n) (unconditional n hn)

#print axioms unconditional
#print axioms stanley84
end Commutator84
