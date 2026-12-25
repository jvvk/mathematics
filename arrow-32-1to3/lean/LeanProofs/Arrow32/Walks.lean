import Mathlib

/-!
# Walks on N/C stacks (Lemma 5 of the arrow (32; 1→3) enumeration)

A label is a word over `{N, C}`, read as a stack with its top on the left. A move from `w` is a choice
among `w.length + 1` options: push `C`, or pick a depth `j` (`0 ≤ j < w.length`), pop the `j` letters
above it and rewrite the letter at that depth, `C ↦ N` or `N ↦ N N`. Moves are counted as choices, not
as resulting words. `walks k w` counts walks of length `k` from `w`.

The touch lemma splits a walk from `u ++ [b]` at the moves that reach the bottom letter `b`; it gives the
four convolution identities behind `Z_C = F + X F Z_N`, `Z_N = F / (1 - X Z_N)`.
-/

namespace Arrow32

inductive L | N | C
  deriving DecidableEq, Repr

open L

/-- The word after the move at depth `j` (`j < w.length`): drop `j` letters, rewrite the next. -/
def rewriteAt : List L → ℕ → List L
  | [], _ => []
  | C :: w, 0 => N :: w
  | N :: w, 0 => N :: N :: w
  | _ :: w, j + 1 => rewriteAt w j

/-- Number of walks of length `k` from `w`. -/
def walks : ℕ → List L → ℕ
  | 0, _ => 1
  | k + 1, w => walks k (C :: w) + ∑ j ∈ Finset.range w.length, walks k (rewriteAt w j)

/-- The word left after the bottom letter `b` is touched (everything above it is cleared). -/
def reset : L → List L
  | C => [N]
  | N => [N, N]

lemma rewriteAt_append_lt (u v : List L) (j : ℕ) (hj : j < u.length) :
    rewriteAt (u ++ v) j = rewriteAt u j ++ v := by
  induction u generalizing j with
  | nil => simp at hj
  | cons a u ih =>
    cases j with
    | zero => cases a <;> rfl
    | succ j => simpa [rewriteAt] using ih j (by simpa using hj)

lemma rewriteAt_append_length (u : List L) (b : L) :
    rewriteAt (u ++ [b]) u.length = reset b := by
  induction u with
  | nil => cases b <;> rfl
  | cons a u ih => simpa [rewriteAt] using ih

/-- The moves from `u ++ [b]`: those of `u` (with `b` kept below), then the touch of `b`. -/
lemma sum_moves_append (k : ℕ) (u : List L) (b : L) :
    ∑ j ∈ Finset.range (u ++ [b]).length, walks k (rewriteAt (u ++ [b]) j) =
      ∑ j ∈ Finset.range u.length, walks k (rewriteAt u j ++ [b]) + walks k (reset b) := by
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ, rewriteAt_append_length]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by
    rw [rewriteAt_append_lt u [b] j (Finset.mem_range.1 hj)]

/-- The tail term: walks that touch the bottom letter `b` at least once, by length `k + 1`. -/
def touched (b : L) (u : List L) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), walks i u * walks (k - i) (reset b)

lemma touched_succ (b : L) (u : List L) (k : ℕ) :
    touched b u (k + 1) = walks (k + 1) (reset b) + touched b (C :: u) k +
      ∑ j ∈ Finset.range u.length, touched b (rewriteAt u j) k := by
  simp only [touched]
  rw [Finset.sum_range_succ']
  simp only [walks, one_mul, Nat.sub_zero, add_mul, Finset.sum_mul, Finset.sum_add_distrib,
    Nat.add_sub_add_right]
  rw [Finset.sum_comm]
  ring

/-- **Touch lemma.** A walk of length `k + 1` from `u ++ [b]` either never reaches `b` (a walk from `u`),
or runs `i` moves above `b`, touches `b` (one move), then runs `l` moves from `reset b`, `i + l = k`. -/
theorem walks_append (b : L) (k : ℕ) (u : List L) :
    walks (k + 1) (u ++ [b]) = walks (k + 1) u + touched b u k := by
  have step : ∀ (k : ℕ) (w : List L),
      walks (k + 1) w = walks k (C :: w) + ∑ j ∈ Finset.range w.length, walks k (rewriteAt w j) :=
    fun _ _ => rfl
  induction k generalizing u with
  | zero =>
    rw [step, sum_moves_append, step]
    simp [walks, touched]; ring
  | succ k ih =>
    rw [step, ← List.cons_append, ih, sum_moves_append]
    simp only [ih, Finset.sum_add_distrib]
    rw [step (k + 1) u, touched_succ]
    ring

/-- Sanity: the walk counts from `[C]` are the avoider counts 1, 2, 5, 15, 51, 190, 757, 3171. -/
example : (List.range 8).map (fun k => walks k [C]) = [1, 2, 5, 15, 51, 190, 757, 3171] := by decide

end Arrow32
