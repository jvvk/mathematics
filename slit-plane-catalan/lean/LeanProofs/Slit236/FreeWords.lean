import LeanProofs.Slit236.Basic

/-!
# Lemma 5, the free-word count: `∑_{k=1}^{r} 2^(k+1) C(2r-k-1, r-1) = 4^r`

The note reads a word of length `2r` in two letters until one letter has occurred `r` times; with the stopping time
`2r - k`, the last `k` letters are free. This file proves the resulting identity, written with `r = s + 1` and
`j = r - k` (`free_stop`), as `balanced_stop` does for balanced words. Route difference: the identity is proved by the
Banach-matchbox recursion `S(s+1) = 2 S(s)` for `S(s) = ∑_{j ≤ s} C(s+j, j) / 2^j` (Pascal's rule and
`C(2s+2, s+1) = 2 C(2s+1, s+1)`), not by the stopping-time bijection.
-/

namespace Slit236

open Finset

/-- `S(s) = ∑_{j=0}^{s} C(s+j, j) / 2^j`. -/
noncomputable def S (s : ℕ) : ℚ := ∑ j ∈ range (s + 1), ((s + j).choose j : ℚ) / 2 ^ j

lemma S_succ (s : ℕ) : S (s + 1) = 2 * S s := by
  -- split C(s+1+j, j) = C(s+j, j) + C(s+j, j-1) (Pascal), j ≥ 1
  have hsplit : S (s + 1) = (∑ j ∈ range (s + 2), ((s + j).choose j : ℚ) / 2 ^ j) +
      ∑ j ∈ range (s + 1), ((s + 1 + j).choose j : ℚ) / 2 ^ (j + 1) := by
    unfold S
    rw [Finset.sum_range_succ' _ (s + 1), Finset.sum_range_succ' (fun j => ((s + j).choose j : ℚ) / 2 ^ j) (s + 1)]
    simp only [add_zero, Nat.choose_zero_right, pow_zero]
    have : ∀ j ∈ range (s + 1), ((s + 1 + (j + 1)).choose (j + 1) : ℚ) / 2 ^ (j + 1) =
        ((s + (j + 1)).choose (j + 1) : ℚ) / 2 ^ (j + 1) + ((s + 1 + j).choose j : ℚ) / 2 ^ (j + 1) := by
      intro j _
      rw [show s + 1 + (j + 1) = (s + 1 + j) + 1 by ring, Nat.choose_succ_succ, show s + 1 + j = s + (j + 1) by ring]
      push_cast; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    ring
  have hfirst : (∑ j ∈ range (s + 2), ((s + j).choose j : ℚ) / 2 ^ j) =
      S s + ((2 * s + 1).choose (s + 1) : ℚ) / 2 ^ (s + 1) := by
    unfold S; rw [Finset.sum_range_succ, show s + (s + 1) = 2 * s + 1 by ring]
  have hsecond : (∑ j ∈ range (s + 1), ((s + 1 + j).choose j : ℚ) / 2 ^ (j + 1)) =
      (S (s + 1) - ((2 * s + 2).choose (s + 1) : ℚ) / 2 ^ (s + 1)) / 2 := by
    unfold S
    rw [Finset.sum_range_succ (fun j => ((s + 1 + j).choose j : ℚ) / 2 ^ j) (s + 1),
      show s + 1 + (s + 1) = 2 * s + 2 by ring, add_sub_cancel_right, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]; field_simp
  have hcat : ((2 * s + 2).choose (s + 1) : ℚ) = 2 * ((2 * s + 1).choose (s + 1) : ℚ) := by
    have h1 : (2 * s + 2).choose (s + 1) = (2 * s + 1).choose s + (2 * s + 1).choose (s + 1) := by
      rw [show 2 * s + 2 = (2 * s + 1) + 1 by ring, Nat.choose_succ_succ]
    have h2 : (2 * s + 1).choose s = (2 * s + 1).choose (s + 1) := Nat.choose_symm_of_eq_add (by ring)
    rw [h1, h2]; push_cast; ring
  rw [hfirst, hsecond, hcat] at hsplit
  have h2 : (2 : ℚ) ^ (s + 1) ≠ 0 := by positivity
  field_simp at hsplit
  have h3 : (2 : ℚ) ^ (s + 1) * (S (s + 1) - 2 * S s) = 0 := by linear_combination hsplit
  rcases mul_eq_zero.1 h3 with h | h
  · exact absurd h h2
  · linarith

lemma S_eq (s : ℕ) : S s = 2 ^ s := by
  induction s with
  | zero => simp [S]
  | succ s ih => rw [S_succ, ih, pow_succ]; ring

/-- **Lemma 5, free words.** With `r = s + 1` and `k = r - j`: `∑_{k=1}^{r} 2^(k+1) C(2r-k-1, r-1) = 4^r`. -/
theorem free_stop (s : ℕ) :
    ∑ j ∈ range (s + 1), 2 ^ (s + 2 - j) * (s + j).choose s = 4 ^ (s + 1) := by
  have h := S_eq s
  unfold S at h
  have key : ((∑ j ∈ range (s + 1), 2 ^ (s + 2 - j) * (s + j).choose s : ℕ) : ℚ) =
      2 ^ (s + 2) * ∑ j ∈ range (s + 1), ((s + j).choose j : ℚ) / 2 ^ j := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ s + 2 := by simp at hj; omega
    rw [Nat.choose_symm_add, pow_sub₀ _ (by norm_num) hj']
    field_simp
  rw [h] at key
  have : ((4 : ℕ) ^ (s + 1) : ℚ) = 2 ^ (s + 2) * 2 ^ s := by
    push_cast
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  exact_mod_cast key.trans this.symm

end Slit236
