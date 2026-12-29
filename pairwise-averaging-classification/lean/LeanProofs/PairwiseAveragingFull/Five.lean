import LeanProofs.PairwiseAveragingFull.OddOps

/-!
# Pairwise averaging: five entries

After pairing, five entries are `(a, a, b, b, c)` with `c = -2a - 2b` and `a ≢ b (mod 5)`: this is `St ![a, b]`.
The report's two operations, each three moves or two moves followed by a relabelling:

* `A (a, b) = (a + b, -a - 2b)`, up to the factor `1/2`;
* `C (a, b) = (a, 2b - a)`, up to the factor `-1/4`.

Both double `b - a` modulo 5. With `a ≥ |b| > 0` (after exchanging and negating), `C` applies when `b > 0` and `A`
when `b < 0`; either lowers the height `|a| + |b| + |a + b|` (the report uses the maximum of the three, which is
half of it), or `A` produces a zero. A zero pair finishes in three moves.
-/

namespace PairwiseAveragingFull

open Finset

theorem St_comp {k : ℕ} (x : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) :
    Solvable (St (x ∘ σ)) ↔ Solvable (St x) := by
  rw [St_eq, St_eq]
  have : S (x ∘ σ) = S x := by simp only [S, Function.comp, Equiv.sum_comp σ x]
  rw [this]
  exact solvable_Λ_comp (fun i => (x i : ℚ)) _ σ

theorem St_neg {k : ℕ} (x : Fin k → ℤ) : Solvable (St (-x)) ↔ Solvable (St x) := by
  have : St (-x) = fun a => (-1 : ℚ) * St x a := by
    funext a; rcases a with ⟨i, b⟩ | u <;> simp [St, Λ]
  rw [this, solvable_smul_iff (by norm_num)]

/-- A zero pair: three moves. -/
theorem five_zero (b : ℤ) : Solvable (St ![0, b]) := by
  set X0 := St ![0, b]
  set X1 := move X0 (.inl (0, false)) (.inr ())
  set X2 := move X1 (.inl (0, false)) (.inl (1, false))
  set X3 := move X2 (.inr ()) (.inl (1, true))
  have r : Reachable X0 X3 :=
    ((step_move (by simp)).trans' (step_move (by simp))).trans' (step_move (by simp))
  refine solvable_of_reachable r (solvable_of_const (x := X3) ?_)
  have hz : ∀ q, X3 q = 0 := by
    rintro (⟨i, c⟩ | u)
    · fin_cases i <;> cases c <;> simp [X3, X2, X1, X0, St, Λ, move, Fin.sum_univ_two] <;> ring
    · simp [X3, X2, X1, X0, St, Λ, move, Fin.sum_univ_two]; ring
  intro p q; rw [hz p, hz q]

/-- Operation `A`. -/
theorem five_A (a b : ℤ) : Solvable (St ![a + b, -a - 2 * b]) → Solvable (St ![a, b]) := by
  intro h
  set X0 := St ![a, b]
  set X1 := move X0 (.inl (0, false)) (.inl (1, false))
  set X2 := move X1 (.inl (0, true)) (.inr ())
  have r : Reachable X0 X2 := (step_move (by simp)).trans' (step_move (by simp))
  refine solvable_of_reachable r ?_
  rw [← solvable_comp_iff (Equiv.swap (.inl (0, true)) (.inl (1, false)) *
    Equiv.swap (.inl (1, true)) (.inr ()))]
  rw [← solvable_smul_iff (show (1 / 2 : ℚ) ≠ 0 by norm_num)] at h
  convert h using 1
  funext q
  rcases q with ⟨i, c⟩ | u
  · fin_cases i <;> cases c <;>
      simp [X2, X1, X0, St, Λ, move, Fin.sum_univ_two, Equiv.swap_apply_def] <;> ring
  · simp [X2, X1, X0, St, Λ, move, Fin.sum_univ_two, Equiv.swap_apply_def]; ring

/-- Operation `C`. -/
theorem five_C (a b : ℤ) : Solvable (St ![a, 2 * b - a]) → Solvable (St ![a, b]) := by
  intro h
  set X0 := St ![a, b]
  set X1 := move X0 (.inl (0, false)) (.inr ())
  set X2 := move X1 (.inl (0, false)) (.inl (1, false))
  set X3 := move X2 (.inr ()) (.inl (0, true))
  have r : Reachable X0 X3 :=
    ((step_move (by simp)).trans' (step_move (by simp))).trans' (step_move (by simp))
  refine solvable_of_reachable r ?_
  rw [← solvable_comp_iff (Equiv.swap (.inl (0, true)) (.inl (1, false)) *
    Equiv.swap (.inl (1, false)) (.inr ()) * Equiv.swap (.inr ()) (.inl (1, true)))]
  rw [← solvable_smul_iff (show (-1 / 4 : ℚ) ≠ 0 by norm_num)] at h
  convert h using 1
  funext q
  rcases q with ⟨i, c⟩ | u
  · fin_cases i <;> cases c <;>
      simp [X3, X2, X1, X0, St, Λ, move, Fin.sum_univ_two, Equiv.swap_apply_def] <;> ring
  · simp [X3, X2, X1, X0, St, Λ, move, Fin.sum_univ_two, Equiv.swap_apply_def]; ring

theorem zmod5_A {a b : ℤ} (h : (a : ZMod 5) ≠ b) : ((a + b : ℤ) : ZMod 5) ≠ ((-a - 2 * b : ℤ) : ZMod 5) := by
  intro h'
  apply h
  have h5 : (5 : ZMod 5) = 0 := rfl
  push_cast at h'
  linear_combination 3 * h' - ((a : ZMod 5) + 2 * b) * h5

theorem zmod5_C {a b : ℤ} (h : (a : ZMod 5) ≠ b) : ((a : ℤ) : ZMod 5) ≠ ((2 * b - a : ℤ) : ZMod 5) := by
  intro h'
  apply h
  have h5 : (5 : ZMod 5) = 0 := rfl
  push_cast at h'
  linear_combination 3 * h' - ((a : ZMod 5) - b) * h5

/-- **Five entries.** -/
theorem five (a b : ℤ) (h : (a : ZMod 5) ≠ b) : Solvable (St ![a, b]) := by
  suffices H : ∀ N (a b : ℤ), a.natAbs + b.natAbs + (a + b).natAbs = N → (a : ZMod 5) ≠ b →
      Solvable (St ![a, b]) from H _ a b rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a b hN h
  have hswap : ∀ a b : ℤ, Solvable (St ![b, a]) → Solvable (St ![a, b]) := by
    intro a b hs
    rw [← St_comp _ (Equiv.swap 0 1)]
    convert hs using 2
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  have hnegs : ∀ a b : ℤ, Solvable (St ![-a, -b]) → Solvable (St ![a, b]) := by
    intro a b hs
    rw [← St_neg]
    convert hs using 2
    funext i; fin_cases i <;> simp
  by_cases ha0 : a = 0
  · rw [ha0]; exact five_zero b
  by_cases hb0 : b = 0
  · rw [hb0]; exact hswap _ _ (five_zero a)
  wlog h1 : b.natAbs ≤ a.natAbs generalizing a b
  · exact hswap a b (this b a (by rw [← hN]; omega) (Ne.symm h) hb0 ha0 (by omega))
  wlog h2 : 0 < a generalizing a b
  · refine hnegs a b (this (-a) (-b) (by rw [← hN]; omega) ?_ (by omega) (by omega) (by omega) (by omega))
    intro h'; apply h; push_cast at h'; exact neg_inj.mp h'
  rcases lt_or_gt_of_ne hb0 with hbn | hbp
  · -- `b < 0`: operation `A`
    apply five_A
    by_cases hz : a + b = 0
    · rw [hz]; exact five_zero _
    exact ih _ (by rw [← hN]; omega) _ _ rfl (zmod5_A h)
  · -- `b > 0`: operation `C`; here `a > b`
    have hab : a ≠ b := fun e => h (by rw [e])
    apply five_C
    exact ih _ (by rw [← hN]; omega) _ _ rfl (zmod5_C h)

end PairwiseAveragingFull
