import LeanProofs.Commutator84.Lemma3
import LeanProofs.Commutator84.Lemma4

/-!
# The main theorem: Stanley's Problem 84

For odd `n ≥ 1`, the long cycle `c = (1 2 … n)` is a commutator `u v u⁻¹ v⁻¹` in exactly `2n · n!/(n+1)` ways.

The proof is the note's three identities (equation (three)):
`O_n = 2^{n+1} (n-1)! |F_n|` (`lemma3`, with Goupil–Schaeffer cited as `GSHyp n`), `O_n = 4 n! W_{n-1}` (`lemma4`),
`(n+1) W_{n-1} = 2^n n!` (`telescope`), and the elimination of `O_n` and `W_{n-1}` (`eliminate`).
The only hypothesis is `GSHyp n`, the cited proposition.
-/

namespace Commutator84

open Finset

/-- **Theorem (Stanley, Problem 84).** For odd `n`, `(n+1) |F_n| = 2n · n!`, given Goupil–Schaeffer. -/
theorem main (n : ℕ) (hn : Odd n) (hGS : GSHyp n) : (n + 1) * (Fset n).card = 2 * n * n.factorial := by
  have h1 : 1 ≤ n := hn.pos
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply eliminate (m + 1) _ h1
  have h3 := lemma3 (m + 1) h1 hGS
  have h4 := lemma4 (m + 1) (Nat.succ_pos m)
  have hT := telescope m hn
  rw [Nat.add_sub_cancel] at h4
  have h4q : (O (m + 1) : ℚ) = 4 * (m + 1).factorial * (W m : ℚ) := by exact_mod_cast h4
  have hTq : ((m + 1 : ℕ) + 1 : ℚ) * (W m : ℚ) = 2 ^ (m + 1) * (m + 1).factorial := by exact_mod_cast hT
  have key : ((m + 1 + 1) * 2 ^ (m + 1 + 1) * (m + 1 - 1).factorial * (Fset (m + 1)).card : ℚ) =
      4 * (m + 1).factorial * (2 ^ (m + 1) * (m + 1).factorial) := by
    rw [← hTq, Nat.add_sub_cancel]
    rw [Nat.add_sub_cancel] at h3
    calc _ = ((m + 1 : ℕ) + 1 : ℚ) * (2 ^ (m + 1 + 1) * (m.factorial : ℚ) * (Fset (m + 1)).card) := by
          push_cast; ring
      _ = _ := by rw [← h3, h4q]; ring
  exact_mod_cast key

end Commutator84
