# Lean formalisation: primitive solutions of m d(m) = n d(n)

Module `LeanProofs/GuyB12/Main.lean` (Lean v4.36.0, Mathlib `v4.36.0`), with `d n = n.divisors.card`.
Maynard's theorem (Compos. Math. 152 (2016), Theorem 3.4 with m = 2, y = x) is **not formalised**: it is the
hypothesis `MaynardTwo`, and the two main theorems take it as an argument.

    theorem infinite_primP1 (hM : MaynardTwo) : {mn : ℕ × ℕ | PrimP1 mn.1 mn.2}.Infinite
    theorem infinite_primP2 (hM : MaynardTwo) : {mn : ℕ × ℕ | PrimP2 mn.1 mn.2}.Infinite

Axioms: `propext`, `Classical.choice`, `Quot.sound` only (`axiom-validation.txt`).

| Paper (`paper/n-times-divisor-count.tex`) | Lean |
|---|---|
| Definition 1 (Guy's and Schott's primitivity) | `IsSol`, `PrimP1`, `PrimP2`, `PrimP1.toP2` |
| multiplicativity of d used in Proposition 4 | `d_formula` |
| Lemma 3 (classification of prime ratios) | `classify`, `classify_converse` |
| Proposition 4 (the explicit pair; every solution of ratio p/q is a multiple) | `explicit_sol`, `dvd_of_sol`, `explicit_primitive` |
| Lemma 5 (coefficient sets) | `coeffSet`, `coeffSet_prop` |
| Theorem 6 (Maynard), cited | `Admissible`, `MaynardTwo` (hypothesis) |
| Theorem 2 (main theorem) | `infinite_primP1`, `infinite_primP2` |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (eleven false or unprovable variants, each
must be rejected; the unmutated file must compile; last run in `scripts/mutation-run.txt`).
