# Lean proof

Lean 4 v4.36.0 with Mathlib v4.36.0. The files are `LeanProofs/PairwiseAveragingFull.lean` (headline theorems) and
`LeanProofs/PairwiseAveragingFull/`: `Challenge`, `Basic`, `Necessity`, `Pairing`, `Circle`, `OddOps`, `OddCore`,
`Five`, `Six`, `Sufficiency` and `Report` (the axiom report, not imported by the library).

`Challenge.lean` imports only Mathlib and can be read without the proof. It defines a move (two different positions
replaced by their average), `Reachable` (finitely many moves, as `Relation.ReflTransGen`) and `Solvable` (some
reachable list is constant), and states the three headline results as `SpanStatement`, `NormalisedStatement` and
`ThreeStatement`.

| Paper | Lean |
|---|---|
| Theorem 1(b), mean form: for n ≠ 3, solvable iff 2^k (mean − x₁) lies in the ℤ-span of the differences for some k | `PairwiseAveragingFull.solvable_iff_span`, `spanStatement_holds` |
| Theorem 1(b), divisibility form: for n ≠ 3, z₁ = 0 and gcd 1, solvable iff odd(n) divides the sum | `solvable_iff_oddPart_dvd`, `normalisedStatement_holds` |
| Theorem 1(a): three entries, solvable iff an arithmetic progression in some order | `three_solvable_iff`, `threeStatement_holds` |
| Section 2, necessity (dyadic invariant) | `necessity` |
| Section 3, the statement (∗)ₙ | `sufficiency` |
| Lemma 3 (pairing) and ω < k | `pairing`, `pairing_step`, `three_pow_card_le` |
| Section 5, five entries: operations A and C, the zero case | `five`, `five_A`, `five_C`, `five_zero` |
| Section 6, six entries | `six`, `six_four`, `six_zero` |
| Section 7: L_d and the chain that inverts L₁; the reflection R_ij; subtraction and midpoint | `solvable_of_L`, `solvable_of_Ch`, `solvable_of_reflect`, `solvable_of_R`, `solvable_of_mid` |
| Section 7, the binary Euclidean algorithm and the end game | `odd_core`, `solvable_single` |

Not formalised: Corollary 2 (density) and the remark on the number of moves.

The proof follows the paper, with three local changes, each recorded in its module's docstring. For n = 3, necessity
uses the invariant that no move creates an entry equal to the mean (`three_reachable_keeps`). The pairing lemma's case
split is replaced by one hypothesis, that the number of odd primes is less than the number of pairs. The reflection
is built directly on ℤ/n: apply L₁, exchange the output pairs at ±1 and ±3, then apply L₂, …, L_{2^{r−1}}, so the
pair-coordinate map T is not needed separately. The Euclidean step keeps two invariants explicit: the pair values
are not all congruent modulo any odd prime dividing n, and not all divisible by such a prime.

## Packaging

The lakefile, manifest, `NOTICE`, `LICENSES/` and `PaperLib/` are those of the shared Lean project the files were
developed in. These files import only Mathlib; the `NOTICE` paragraphs about other folders do not apply here.

## Check

```
lake exe cache get
lake build
lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the axioms of the eleven named theorems. Each depends only on `propext`, `Classical.choice`
and `Quot.sound`; the recorded output is `axiom-validation.txt`, and the isolated build log is `build-validation.log`.
No `sorry` and no `native_decide`.

Mutation tests plant false variants and require each to fail. `scripts/mutants.toml` holds 14: n = 3 not excluded,
powers of three for powers of two, n for its odd part, the gcd condition dropped, a wrong progression, "every order"
for "some order", an off-by-one in the pairing count and in ω < k, the five- and six-entry residue conditions taken
modulo the wrong prime, the wrong odd length in the core, offsets in steps of d instead of 2d, n = 3 not excluded in
sufficiency, and powers of three in necessity. `scripts/mutants-contract.toml` holds 3 more against `Challenge.lean`.
Each mutant names a counterexample in a comment. Run `cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or
later). All 17 were rejected and every control passed; the runs are recorded in `scripts/mutation-run.txt` and
`scripts/mutation-run-contract.txt`.
