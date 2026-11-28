/-
Staircase unimodality, the assembly of Theorem `thm:main` (Section 10).

The theorems of the paper give, for large `n`, four pieces: `b_n` is strictly increasing on `[0, A]`
(Proposition `prop:v15`, Theorems `thm:linear` and `thm:moderate`), log-concave on `[A, B₂]` (Theorem `thm:bulk`,
with `B₂ = 2β n^{3/2}`), strictly decreasing on `[B, D]` (Theorem `thm:large`, `B = β n^{3/2}`, `D = ⌊N/2⌋`) and
non-increasing on `[D, N]` (Theorem `thm:tail`), and all terms are positive (`Positive.b_pos`). This file proves
the order-theoretic step: such a sequence is unimodal, provided `A ≤ B ≤ B₂` (the log-concave window reaches the
start of the decreasing range) and `B + 1 ≤ D`.
-/
import Mathlib

namespace Staircase.Assembly

/-- Unimodality on `[0, N]`: nondecreasing up to `m`, nonincreasing from `m`. -/
def Unimodal (f : ℕ → ℝ) (N : ℕ) : Prop :=
  ∃ m ≤ N, (∀ i j, i ≤ j → j ≤ m → f i ≤ f j) ∧ (∀ i j, m ≤ i → i ≤ j → j ≤ N → f j ≤ f i)

lemma chain_up (f : ℕ → ℝ) (m : ℕ) (h : ∀ j, j + 1 ≤ m → f j ≤ f (j + 1)) :
    ∀ i j, i ≤ j → j ≤ m → f i ≤ f j := by
  intro i j hij hjm
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (h k hjm)

lemma chain_down (f : ℕ → ℝ) (m N : ℕ) (h : ∀ j, m ≤ j → j + 1 ≤ N → f (j + 1) ≤ f j) :
    ∀ i j, m ≤ i → i ≤ j → j ≤ N → f j ≤ f i := by
  intro i j hmi hij hjN
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (h k (by omega) hjN).trans (ih (by omega))

/-- **Assembly.** A positive sequence on `[0, N]` that increases strictly on `[0, A]`, is log-concave on
`[A, B₂]`, decreases strictly on `[B, D]` and does not increase on `[D, N]` is unimodal, when
`A ≤ B ≤ B₂ ≤ N` and `B + 1 ≤ D`. -/
theorem unimodal_of_pieces (f : ℕ → ℝ) (N A B B₂ D : ℕ)
    (hpos : ∀ j ≤ N, 0 < f j)
    (hinc : ∀ j, j + 1 ≤ A → f j < f (j + 1))
    (hlc : ∀ j, A ≤ j → j + 2 ≤ B₂ → f j * f (j + 2) ≤ f (j + 1) ^ 2)
    (hdec : ∀ j, B ≤ j → j + 1 ≤ D → f (j + 1) < f j)
    (htail : ∀ j, D ≤ j → j + 1 ≤ N → f (j + 1) ≤ f j)
    (hAB : A ≤ B) (hBB : B ≤ B₂) (hB₂N : B₂ ≤ N) (hBD : B + 1 ≤ D) :
    Unimodal f N := by
  classical
  -- the first descent at or after A
  have hex : ∃ j, A ≤ j ∧ f (j + 1) ≤ f j := ⟨B, hAB, (hdec B le_rfl hBD).le⟩
  set m := Nat.find hex with hm
  have hmA : A ≤ m := (Nat.find_spec hex).1
  have hmdesc : f (m + 1) ≤ f m := (Nat.find_spec hex).2
  have hmB : m ≤ B := Nat.find_min' hex ⟨hAB, (hdec B le_rfl hBD).le⟩
  -- before m the sequence increases
  have hup : ∀ j, j + 1 ≤ m → f j ≤ f (j + 1) := by
    intro j hj
    by_cases hjA : j + 1 ≤ A
    · exact (hinc j hjA).le
    · have := Nat.find_min hex (show j < m by omega)
      exact (lt_of_not_ge fun h => this ⟨by omega, h⟩).le
  -- from m the sequence does not increase: in the window by log-concavity, then the two tails
  have hwin : ∀ j, m ≤ j → j + 1 ≤ B₂ → f (j + 1) ≤ f j := by
    intro j hmj hj
    induction j, hmj using Nat.le_induction with
    | base => exact hmdesc
    | succ k hmk ih =>
      have hk := ih (by omega)
      have hlck := hlc k (by omega) (by omega)
      have hf0 : 0 < f k := hpos k (by omega)
      have hf1 : 0 < f (k + 1) := hpos (k + 1) (by omega)
      -- f k f(k+2) ≤ f(k+1)² ≤ f(k+1) f k
      have : f k * f (k + 2) ≤ f k * f (k + 1) := by nlinarith
      exact le_of_mul_le_mul_left this hf0
  have hdown : ∀ j, m ≤ j → j + 1 ≤ N → f (j + 1) ≤ f j := by
    intro j hmj hjN
    by_cases h1 : j + 1 ≤ B₂
    · exact hwin j hmj h1
    by_cases h2 : j + 1 ≤ D
    · exact (hdec j (by omega) h2).le
    · exact htail j (by omega) hjN
  exact ⟨m, by omega, chain_up f m hup, chain_down f m N hdown⟩

end Staircase.Assembly
