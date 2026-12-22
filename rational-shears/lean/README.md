# Lean sources: Theorems A and D, Section 3, and the criteria of Section 2

Lean 4.36.0; `lake-manifest.json` pins Mathlib to v4.36.0. `SOURCE-SNAPSHOT.json` records the development commit and the SHA-256 of every source file. The vendored `PaperLib` modules come with the shared project layout and are not used here.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 -I mutate.py mutants.toml      # optional: 18 mutants, tens of minutes

`CheckClaims.lean` prints the statements and their axioms (`axiom-validation.txt` holds the output). Only `propext`, `Classical.choice` and `Quot.sound` are used.

**Setting.** A word is a `List Bool` (`true` is A, `false` is B); `eval t w` is the product of the matrices `shA t = !![1, t; 0, 1]` and `shB t = !![1, 0; t, 1]` over ℚ. `NotCode t` says that two distinct nonempty words have the same product, that is, the semigroup at λ = t is not free on A and B. `nruns w` counts the maximal blocks of equal letters.

| Paper | Lean (namespace `Guyot`) | File |
|---|---|---|
| Section 2: reversal-type and transpose-type relations | `notCode_of_diag`, `notCode_of_offdiag` | `Basic.lean` |
| Lemma 1 (scaling) | `notCode_scale` | `Basic.lean` |
| Three-run criterion and equation (1) (four runs) | `notCode_three`, `notCode_four` | `Divisor.lean` |
| Lemma 3 (divisor test) | `divisor_test` | `Divisor.lean` |
| Proposition 4 | `prop_sq` | `Divisor.lean` |
| Corollary 5 | `cor_many` | `Divisor.lean` |
| Section 4: the recurrence and the closing rules | `step_state`, `close_one`, `close_neg` and the row lemmas | `Recurrence.lean`, `Three.lean` |
| Theorem A | `theorem_A` | `Three.lean` |
| Theorem D | `theorem_D` | `Diagonal.lean` |

**Differences from the paper.** Two, both in the proof of Theorem D: the congruences modulo a = 2q − 1 are replaced by explicit quotients, for example 4(az − Q) + 1 = a(4z − 2q − 1), which holds because 4Q − 1 = a(2q + 1); and the comparison of first runs is a single inequality for products of matrices with nonnegative entries and diagonal entries at least 1, used at both ends of the words. The determinant invariant of Section 4 is proved row by row (`inv_step`), not in general. The continuant form of Lemma 2, Theorems B and C, and the families of Section 5 are not formalised.

**Mutants.** `scripts/mutants.toml` holds 18 variants of the statements, each a false claim: for example Theorem D for q ≥ 5 (false at 4/5, where AB³A⁵⁰B = BA⁵⁰B³A), Lemma 3 at q = 1, Corollary 5 with one prime factor fewer, and Theorem A from q > 0. Lean rejects all 18. They were run on the development files at commit 117463a.
