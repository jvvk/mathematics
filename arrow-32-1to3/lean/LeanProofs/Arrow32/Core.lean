import Mathlib

/-!
# Arrow (32; 1→3): the definitions on position functions, and inserting a new minimum

A permutation of length `n` is read through `p : ℕ → ℕ` (`p i` = entry at position `i < n`). Blocks start at
left-to-right maxima; `θ⁻¹` sends position `i` to `i + 1` if that entry exists and is not a left-to-right
maximum, and otherwise to the head of `i`'s block. `Cont p n` says `p` contains `(32; 1→3)`.

`ins g z p` inserts the value `z` at position `g`; `up g i` is where old position `i` goes.
-/

namespace Arrow32

/-- Position `i` holds a left-to-right maximum. -/
def LR (p : ℕ → ℕ) (i : ℕ) : Prop := ∀ j < i, p j < p i

instance (p : ℕ → ℕ) (i : ℕ) : Decidable (LR p i) := by unfold LR; infer_instance

/-- Head of the block containing position `i`. -/
def bh (p : ℕ → ℕ) (i : ℕ) : ℕ := Nat.findGreatest (LR p) i

/-- Position of `θ⁻¹` applied to the entry at position `i`. -/
def hat (p : ℕ → ℕ) (n i : ℕ) : ℕ := if i + 1 < n ∧ ¬ LR p (i + 1) then i + 1 else bh p i

/-- `p` contains `(32; 1→3)`: `x₁ = p i`, `x₃ = p (hat i)`, `x₂ = p j` with `hat i < j`. -/
def Cont (p : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ i < n, ∃ j < n, hat p n i < j ∧ p i < p j ∧ p j < p (hat p n i)

/-- Position `i` holds a right-to-left minimum. -/
def RL (p : ℕ → ℕ) (n i : ℕ) : Prop := ∀ j, i < j → j < n → p i < p j

/-- Insert value `z` at position `g`. -/
def ins (g z : ℕ) (p : ℕ → ℕ) (i : ℕ) : ℕ := if i < g then p i else if i = g then z else p (i - 1)

/-- Where old position `i` goes after an insertion at `g`. -/
def up (g i : ℕ) : ℕ := if i < g then i else i + 1

lemma LR_zero (p : ℕ → ℕ) : LR p 0 := fun j hj => absurd hj (Nat.not_lt_zero j)

lemma bh_le (p : ℕ → ℕ) (i : ℕ) : bh p i ≤ i := Nat.findGreatest_le i

lemma LR_bh (p : ℕ → ℕ) (i : ℕ) : LR p (bh p i) :=
  Nat.findGreatest_spec (P := LR p) (Nat.zero_le i) (LR_zero p)

/-- No left-to-right maximum strictly between the block head and `i`. -/
lemma not_LR_of_bh_lt (p : ℕ → ℕ) {i h : ℕ} (h1 : bh p i < h) (h2 : h ≤ i) : ¬ LR p h :=
  Nat.findGreatest_is_greatest h1 h2

/-- Characterisation of the block head. -/
lemma bh_eq_iff (p : ℕ → ℕ) {i h : ℕ} (hh : h ≤ i) (hL : LR p h)
    (hn : ∀ h', h < h' → h' ≤ i → ¬ LR p h') : bh p i = h := by
  apply le_antisymm
  · by_contra hc
    exact hn _ (lt_of_not_ge hc) (bh_le p i) (LR_bh p i)
  · exact Nat.le_findGreatest hh hL

lemma hat_lt (p : ℕ → ℕ) {n i : ℕ} (hi : i < n) : hat p n i < n := by
  unfold hat; split_ifs with h
  · exact h.1
  · exact lt_of_le_of_lt (bh_le p i) hi

/-- The block head is the running maximum: `p j ≤ p (bh p i)` for every `j ≤ i`. -/
lemma le_bh (p : ℕ → ℕ) : ∀ i, ∀ j ≤ i, p j ≤ p (bh p i)
  | 0, j, hj => by rw [Nat.le_zero.1 hj]; exact le_rfl
  | i + 1, j, hj => by
    by_cases hL : LR p (i + 1)
    · have hb : bh p (i + 1) = i + 1 := by rw [bh, Nat.findGreatest_succ, if_pos hL]
      rw [hb]
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · exact (hL j h).le
      · rw [show j = i + 1 by omega]
    · have hb : bh p (i + 1) = bh p i := by rw [bh, bh, Nat.findGreatest_succ, if_neg hL]
      rw [hb]
      rcases Nat.lt_or_ge j (i + 1) with h | h
      · exact le_bh p i j (by omega)
      · rw [show j = i + 1 by omega]
        unfold LR at hL; push_neg at hL
        obtain ⟨j', hj', hle⟩ := hL
        exact hle.trans (le_bh p i j' (by omega))

/-- Block head of a left-to-right maximum is itself. -/
lemma bh_of_LR (p : ℕ → ℕ) {i : ℕ} (h : LR p i) : bh p i = i :=
  bh_eq_iff p le_rfl h (fun _ h1 h2 => absurd h2 (not_le.2 h1))

end Arrow32
