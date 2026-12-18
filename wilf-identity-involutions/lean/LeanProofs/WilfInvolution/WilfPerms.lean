import LeanProofs.WilfInvolution.Wilf
import LeanProofs.WilfInvolution.Perms

/-!
# Wilf's identity for even `k = 2m`, with permutations on the left

`wilf_even_perms`: for `m ≥ 1` and every `n`,

  `C(2n, n) · u(n) = ∑_{r=0}^{2n} (-1)^r C(2n, r) y(r) y(2n - r)`,

where `u(n)` is the number of permutations of `{0, …, n-1}` (as words) with no increasing subsequence of length
`2m + 1`, and `y(r)` (from `Wilf.lean`) the number of involutions of `{0, …, r-1}` with no decreasing subsequence of
length `2m + 1`. The Robinson-Schensted step `u(n) = cnt₀(UⁿDⁿ)` is `Perms.card_perms_eq_cnt`, proved here, not
quoted. The one remaining classical fact is that involutions with no increasing subsequence of length `2m + 1` are
as many as those with no decreasing one (transposition in the Robinson-Schensted correspondence), which turns this
statement into Wilf's (W) with `y_k` defined by increasing subsequences.
-/

namespace WilfInvolution

open Classical

/-- Permutations of `{0, …, n-1}`, as words, with no increasing subsequence of length `2m + 1`. -/
noncomputable def u (m n : ℕ) : ℕ :=
  ((Perms.arr (Finset.range n)).filter fun w => ¬ RS.IS w n (2 * m + 1)).card

/-- **Wilf's identity for even `k = 2m`**, permutations on the left. -/
theorem wilf_even_perms (m n : ℕ) (hm : 0 < m) :
    (((2 * n).choose n * u m n : ℕ) : ℤ) =
      ∑ r ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ r * ((2 * n).choose r : ℤ) * (y m r : ℤ) * (y m (2 * n - r) : ℤ) := by
  rw [u, Perms.card_perms_eq_cnt (k := 2 * m) (by omega) n]
  exact wilf_even m n hm

end WilfInvolution
