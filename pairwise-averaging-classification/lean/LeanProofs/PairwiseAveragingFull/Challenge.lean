import Mathlib

/-!
# Pairwise averaging (MathOverflow 421671): definitions and headline statements

This file is the contract. It imports only Mathlib and can be read without the proof.

A *move* on a list `x` of rationals indexed by a finite type picks two different positions `i ≠ j` and
replaces both entries by `(x i + x j) / 2`. A list is *solvable* if finitely many moves make all entries
equal. The three statements below are proved in `LeanProofs.PairwiseAveragingFull`
(`PairwiseAveragingFull.spanStatement_holds`, `normalisedStatement_holds`, `threeStatement_holds`).
-/

namespace PairwiseAveragingFull

/-- Replace the entries at `i` and `j` by their average. -/
def move {α : Type*} [DecidableEq α] (x : α → ℚ) (i j : α) : α → ℚ :=
  fun a => if a = i ∨ a = j then (x i + x j) / 2 else x a

/-- One move at two different positions. -/
def Step {α : Type*} [DecidableEq α] (x y : α → ℚ) : Prop :=
  ∃ i j, i ≠ j ∧ y = move x i j

/-- Finitely many moves (possibly none). -/
def Reachable {α : Type*} [DecidableEq α] : (α → ℚ) → (α → ℚ) → Prop :=
  Relation.ReflTransGen Step

/-- Finitely many moves make all entries equal. -/
def Solvable {α : Type*} [DecidableEq α] (x : α → ℚ) : Prop :=
  ∃ y, Reachable x y ∧ ∀ i j, y i = y j

/-- **Decision theorem, every length except three.** A list of `n ≠ 3` rationals is solvable if and only if
some power of two times (mean minus first entry) lies in the `ℤ`-span of the differences `x i - x 0`. -/
def SpanStatement : Prop :=
  ∀ (n : ℕ) [NeZero n], n ≠ 3 → ∀ x : Fin n → ℚ,
    (Solvable x ↔ ∃ k : ℕ, (2 : ℚ) ^ k * ((∑ i, x i) / n - x 0) ∈
      Submodule.span ℤ (Set.range fun i => x i - x 0))

/-- **Normalised form.** For `n ≠ 3` and integers with first entry `0` and gcd `1`, solvable if and only if the odd
part `n / 2 ^ (n.factorization 2)` of `n` divides the sum. -/
def NormalisedStatement : Prop :=
  ∀ (n : ℕ) [NeZero n], n ≠ 3 → ∀ z : Fin n → ℤ, z 0 = 0 → Finset.univ.gcd z = 1 →
    (Solvable (fun i => (z i : ℚ)) ↔ ((n / 2 ^ n.factorization 2 : ℕ) : ℤ) ∣ ∑ i, z i)

/-- **Three entries.** Solvable if and only if the entries form an arithmetic progression in some order. -/
def ThreeStatement : Prop :=
  ∀ x : Fin 3 → ℚ,
    (Solvable x ↔ ∃ σ : Equiv.Perm (Fin 3), x (σ 1) - x (σ 0) = x (σ 2) - x (σ 1))

end PairwiseAveragingFull
