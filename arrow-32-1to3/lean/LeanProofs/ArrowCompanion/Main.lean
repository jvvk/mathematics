import LeanProofs.ArrowCompanion.CountA

/-!
# Theorem 2: `(12; 3→3)` and `(23; 1→1)` are arrow-Wilf-equivalent, fixed point by fixed point

On the literal definitions (`Patterns`): Zhou-Yu's Theorems 3.1 and 5.5 (`card_av12`, `card_av23`, both
formalised here, not cited) and the identity `A j N = B j N` (`Identity`). Refined form: the avoiders of
`(12; 3→3)` whose largest fixed point of `θ⁻¹` is `M` are as many as the avoiders of `(23; 1→1)` whose
smallest fixed point is `n - 1 - M` (values `0, …, n-1`).
-/

open Finset Arrow32

namespace ArrowCompanion

/-- `π` avoids `(12; 3→3)` and the largest fixed point of `θ⁻¹(π)` is `M`. -/
def Top12 (n M : ℕ) (π : List ℕ) : Prop :=
  ¬ C12 (gd π) n ∧ Fx (gd π) n (π.idxOf M) ∧ ∀ i < n, Fx (gd π) n i → gd π i ≤ M

/-- `π` avoids `(23; 1→1)` and the smallest fixed point of `θ⁻¹(π)` is `M`. -/
def Bot23 (n M : ℕ) (π : List ℕ) : Prop :=
  ¬ C23 (gd π) n ∧ Fx (gd π) n (π.idxOf M) ∧ ∀ i < n, Fx (gd π) n i → M ≤ gd π i

instance (n M : ℕ) (π : List ℕ) : Decidable (Top12 n M π) := by unfold Top12; infer_instance
instance (n M : ℕ) (π : List ℕ) : Decidable (Bot23 n M π) := by unfold Bot23; infer_instance

/-- **Theorem 2 (refined).** -/
theorem refined {n M : ℕ} (hM : M < n) :
    ((PS 0 n).filter (Top12 n M)).card = ((PS 0 n).filter (Bot23 n (n - 1 - M))).card := by
  have hA : (((PS 0 n).filter (Top12 n M)).card : ℤ) = A (n - 1 - M) M := by
    rw [card_filter, ← sum_top12 hM]
    congr 1
    exact sum_congr rfl fun π hπ => if_congr (AQ_iff hπ hM).symm rfl rfl
  have hB : (((PS 0 n).filter (Bot23 n (n - 1 - M))).card : ℤ) = B (n - 1 - M) M := by
    have key := sum_bot23 (n := n) (M := n - 1 - M) (by omega)
    rw [show n - 1 - (n - 1 - M) = M by omega] at key
    rw [card_filter, ← key]
    congr 1
    exact sum_congr rfl fun π hπ => if_congr (BQ_iff hπ (by omega)).symm rfl rfl
  exact_mod_cast hA.trans ((A_eq_B _ _).trans hB.symm)

/-- **Theorem 2.** `|S_n(12; 3→3)| = |S_n(23; 1→1)|`. -/
theorem arrow_wilf (n : ℕ) : (av12 n).length = (av23 n).length := by
  exact_mod_cast (card_av12 n).trans ((T31_eq_T55 n).trans (card_av23 n).symm)

end ArrowCompanion
