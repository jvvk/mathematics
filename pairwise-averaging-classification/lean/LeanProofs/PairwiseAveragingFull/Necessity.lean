import LeanProofs.PairwiseAveragingFull.Basic

/-!
# Pairwise averaging: necessity, and three entries

*Necessity.* Every entry reached from `x` differs from `x i₀` by a dyadic multiple of an element of the
`ℤ`-span of the differences `x i - x i₀`. A final constant list equals the mean, since moves keep the sum.

*Three entries.* If no entry equals the mean, a move keeps it so: the average of two entries is the mean only
when the third entry is. A constant list has every entry equal to the mean. Conversely, when one entry is the
mean, averaging the other two finishes. (This replaces the report's "trapped pattern" argument by the same
observation phrased as an invariant.)
-/

namespace PairwiseAveragingFull

open Finset

variable {α : Type*} [DecidableEq α]

/-- The `ℤ`-span of the differences from a base position. -/
abbrev diffSpan (x : α → ℚ) (i₀ : α) : Submodule ℤ ℚ := Submodule.span ℤ (Set.range fun i => x i - x i₀)

theorem pow_two_mul_mem {W : Submodule ℤ ℚ} {q : ℚ} {r s : ℕ} (h : r ≤ s) (hq : (2 : ℚ) ^ r * q ∈ W) :
    (2 : ℚ) ^ s * q ∈ W := by
  have : (2 : ℚ) ^ s * q = ((2 : ℤ) ^ (s - r)) • ((2 : ℚ) ^ r * q) := by
    rw [zsmul_eq_mul]; push_cast
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [this]
  exact W.smul_mem _ hq

/-- Every reached entry is a dyadic element of `x i₀ + span`. -/
theorem reachable_dyadic {x y : α → ℚ} (i₀ : α) (h : Reachable x y) (a : α) :
    ∃ r : ℕ, (2 : ℚ) ^ r * (y a - x i₀) ∈ diffSpan x i₀ := by
  induction h generalizing a with
  | refl =>
    refine ⟨0, ?_⟩
    simpa using Submodule.subset_span (R := ℤ) (Set.mem_range_self (f := fun i => x i - x i₀) a)
  | @tail u _ _ hs ih =>
    obtain ⟨i, j, -, rfl⟩ := hs
    by_cases ha : a = i ∨ a = j
    · obtain ⟨r₁, h₁⟩ := ih i
      obtain ⟨r₂, h₂⟩ := ih j
      refine ⟨max r₁ r₂ + 1, ?_⟩
      have e : (2 : ℚ) ^ (max r₁ r₂ + 1) * (move u i j a - x i₀)
          = 2 ^ (max r₁ r₂) * (u i - x i₀) + 2 ^ (max r₁ r₂) * (u j - x i₀) := by
        simp only [move, ha, ite_true, pow_succ]; ring
      rw [e]
      exact (diffSpan x i₀).add_mem (pow_two_mul_mem (le_max_left _ _) h₁)
        (pow_two_mul_mem (le_max_right _ _) h₂)
    · obtain ⟨r, hr⟩ := ih a
      exact ⟨r, by simpa [move, ha] using hr⟩

/-- **Necessity.** A solvable list has some power of two times (mean minus `x i₀`) in the span. -/
theorem necessity [Fintype α] [Nonempty α] {x : α → ℚ} (i₀ : α) (h : Solvable x) :
    ∃ k : ℕ, (2 : ℚ) ^ k * ((∑ i, x i) / Fintype.card α - x i₀) ∈ diffSpan x i₀ := by
  obtain ⟨y, hy, hc⟩ := h
  have hsum := sum_reachable hy
  have hy0 : ∑ i, y i = Fintype.card α * y i₀ := by
    rw [Finset.sum_congr rfl (fun i _ => hc i i₀)]; simp
  have hn : (Fintype.card α : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmean : (∑ i, x i) / Fintype.card α = y i₀ := by
    rw [← hsum, hy0]; field_simp
  rw [hmean]
  exact reachable_dyadic i₀ hy i₀

/-! ### Three entries -/

theorem three_move_keeps {y : Fin 3 → ℚ} (hy : ∀ a, 3 * y a ≠ ∑ b, y b) {i j : Fin 3} (hij : i ≠ j) :
    ∀ a, 3 * move y i j a ≠ ∑ b, move y i j b := by
  rw [sum_move y hij]
  intro a
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
  simp only [Fin.sum_univ_three] at h0 h1 h2 ⊢
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases a <;>
    simp [move] <;> intro h <;> first
      | exact h0 (by linarith) | exact h1 (by linarith) | exact h2 (by linarith)

theorem three_reachable_keeps {x y : Fin 3 → ℚ} (h : Reachable x y) (hx : ∀ a, 3 * x a ≠ ∑ b, x b) :
    ∀ a, 3 * y a ≠ ∑ b, y b := by
  induction h with
  | refl => exact hx
  | tail _ hs ih =>
    obtain ⟨i, j, hij, rfl⟩ := hs
    exact three_move_keeps ih hij

theorem three_solvable_iff_mean (x : Fin 3 → ℚ) : Solvable x ↔ ∃ a, 3 * x a = ∑ b, x b := by
  constructor
  · rintro ⟨y, hy, hc⟩
    by_contra hne
    push Not at hne
    have := three_reachable_keeps hy hne 0
    apply this
    simp only [Fin.sum_univ_three, hc 1 0, hc 2 0]; ring
  · rintro ⟨a, ha⟩
    simp only [Fin.sum_univ_three] at ha
    fin_cases a
    · refine solvable_of_reachable (step_move (show (1 : Fin 3) ≠ 2 by decide)) (solvable_of_const ?_)
      intro i j; fin_cases i <;> fin_cases j <;> simp [move] at ha ⊢ <;> linarith
    · refine solvable_of_reachable (step_move (show (0 : Fin 3) ≠ 2 by decide)) (solvable_of_const ?_)
      intro i j; fin_cases i <;> fin_cases j <;> simp [move] at ha ⊢ <;> linarith
    · refine solvable_of_reachable (step_move (show (0 : Fin 3) ≠ 1 by decide)) (solvable_of_const ?_)
      intro i j; fin_cases i <;> fin_cases j <;> simp [move] at ha ⊢ <;> linarith

theorem three_ap_iff_mean (x : Fin 3 → ℚ) :
    (∃ σ : Equiv.Perm (Fin 3), x (σ 1) - x (σ 0) = x (σ 2) - x (σ 1)) ↔ ∃ a, 3 * x a = ∑ b, x b := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ 1, ?_⟩
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    linarith
  · rintro ⟨a, ha⟩
    refine ⟨Equiv.swap 1 a, ?_⟩
    have := Equiv.sum_comp (Equiv.swap 1 a) x
    rw [Fin.sum_univ_three] at this
    simp only [Equiv.swap_apply_left] at this ⊢
    linarith

end PairwiseAveragingFull
