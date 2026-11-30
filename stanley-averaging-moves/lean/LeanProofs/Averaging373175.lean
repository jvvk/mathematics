import LeanProofs.Averaging373175.Upper
import LeanProofs.Averaging373175.Lower
import LeanProofs.Averaging373175.MinConstr
import LeanProofs.Averaging373175.MaxConstr

/-!
# MO 373175 (Stanley): least and most numbers of averaging moves from {1, ..., n}

Formalises `mo-373175-averaging/PROOF.md`. A state is a `Multiset ℤ`; a move replaces one copy
each of `a ≠ b` (same parity) by two copies of `(a+b)/2`; `Reach k M M'` is a legal sequence of
`k` moves; `Terminal` means no move exists. `M0 n = {1, ..., n}`.

* `upper_bound` (§1): every legal sequence from `{1..n}` has at most `U(n)` moves.
* `max_attained` (§2): a complete sequence of exactly `U(n)` moves exists (reverse chip-firing,
  explicit odometer, least action, convexity).
* `lower_bound` (§3): every complete sequence has at least `L(n)` moves.
* `min_attained` (§4): a complete sequence of exactly `L(n)` moves exists.
* `U_isGreatest`, `L_isLeast`: the theorem of PROOF.md.
-/

namespace Averaging373175

/-- **Theorem (PROOF.md), U part.** `U(n) = (n³-n)/24` (n odd), `(n³-4n)/24` (n even) is the most
number of moves of a complete sequence from `{1..n}`; no legal sequence at all is longer. -/
theorem U_isGreatest (n : ℕ) : IsGreatest {k | ∃ M, Reach k (M0 n) M ∧ Terminal M} (U n) :=
  ⟨max_attained n, fun _ ⟨_, h, _⟩ => upper_bound h⟩

/-- **Theorem (PROOF.md), L part.** `L(n) = (n-1)/2` (n odd), `2⌊n/4⌋` (n even) is the least
number of moves of a complete sequence from `{1..n}`. -/
theorem L_isLeast (n : ℕ) : IsLeast {k | ∃ M, Reach k (M0 n) M ∧ Terminal M} (L n) :=
  ⟨min_attained n, fun _ ⟨_, h, ht⟩ => lower_bound h ht⟩

/-- Spot check of the closed forms against PROOF.md's table (n = 1..13). -/
example :
    (List.range 13).map (fun i => U (i + 1)) = [0, 0, 1, 2, 5, 8, 14, 20, 30, 40, 55, 70, 91] ∧
    (List.range 13).map (fun i => L (i + 1)) = [0, 0, 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6] := by
  decide

end Averaging373175

#print axioms Averaging373175.upper_bound
#print axioms Averaging373175.lower_bound
#print axioms Averaging373175.min_attained
#print axioms Averaging373175.max_attained
#print axioms Averaging373175.least_action
#print axioms Averaging373175.convex_zero
#print axioms Averaging373175.reach_M0_of_odometer
#print axioms Averaging373175.identity_odd
#print axioms Averaging373175.identity_even
#print axioms Averaging373175.sum_vf
#print axioms Averaging373175.U_isGreatest
#print axioms Averaging373175.L_isLeast
