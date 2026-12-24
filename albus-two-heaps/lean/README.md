# Lean formalisation: the P-positions of two-heap ALBUS

Module `LeanProofs/Albus/Main.lean` (Lean v4.36.0, Mathlib `v4.36.0`). Nothing is assumed: there are no cited
hypotheses.

- `v p n` is the exponent of `p` in `n`; `S` and `T` are the sets of the paper; `inP c y` says `{c, y}` is in the
  set P* of Theorem 1 (seven ordered shapes; symmetric by `inP_symm`).
- `Move a b a' b'` is the rule: one heap shrinks and stays at least 1, and the number removed is not the other heap.
- `IsPPositions Q`: on positions with both heaps at least 1, `Q a b` holds iff every move leads to a position where
  `Q` fails. This recursive condition defines the P-positions of a game that always ends.

    theorem isPPositions_inP : IsPPositions inP
    theorem pPositions_unique {Q : ℕ → ℕ → Prop} (hQ : IsPPositions Q) :
        ∀ a b, 1 ≤ a → 1 ≤ b → (Q a b ↔ inP a b)

| Paper (`paper/albus-two-heaps.tex`) | Lean |
|---|---|
| the rule; the set P* | `Move`; `S`, `T`, `inP`, `inP_symm` |
| Lemma 2 (partners), in the form the proofs use; the five explicit partner sets are not stated in Lean | `inP_facts` (the valuation conditions each of the seven shapes forces), `exists_low_partner` (a partner u ≤ n), `no_move_inside` (with the two before it and the positivity of partners, the structure {u} or {u, u + n}) |
| Corollary 3 | `unique_low_partner` |
| Lemma 4 (no move inside P*) | `no_move_inside` |
| Lemma 5 (a move into P*) | `move_into_le`, `move_into` |
| Theorem 1 | `isPPositions_inP`, `pPositions_unique` |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints the statement and the axioms
of seven of the theorems named in the table; each uses only `propext`, `Classical.choice` and `Quot.sound` (last run in
`axiom-validation.txt`). The axiom list is printed for reading; the build does not enforce it.

Mutation tests: `cd scripts && python3 mutate.py mutants.toml`. In `scripts/mutation-run.txt` each diagnostic was cut to
160 characters by the runner, and the build directory prefix was then removed from its path. Ten planted errors in the definitions and statements
(wrong parity in `S`, wrong 2-exponent in `T`, shapes {k, 3k}, {3k, 4k} and no {2k, 3k}, the rule without the
cross-heap restriction, and false strengthenings of Lemma 4, of the low partner, of Corollary 3 and of Lemma 5), each must be rejected,
and the unmutated file must compile. A rejection is a Lean error: for some mutants it is a failed proof step rather
than a disproof. Last run: `scripts/mutation-run.txt`.
