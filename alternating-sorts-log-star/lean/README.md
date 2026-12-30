# Lean 4 formalisation: alternating lexicographic sorts

Lean 4 v4.36.0 with Mathlib (revision pinned in `lake-manifest.json`). Standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`); no `sorry`, no `native_decide`.

The definitions in `LeanProofs/SortTime/Definitions.lean` follow the question: a matrix is `Fin m → Fin N → Bool`,
`rowSort` and `colSort` sort rows and columns lexicographically (`false < true`), `seq` alternates them starting with
rows, `T` is the first `t ≥ 1` at which both sorts fix the matrix, `logStar` is the iterated base-2 logarithm, and
`mu n` averages `T` over all `2^(n²)` square matrices.

| Paper | Lean (namespace `SortTime`) |
|---|---|
| Theorem 1, E\|T − 2 log* n\| = O(1) | `mean_abs_dev_bounded` (`Statements.lean`) |
| Theorem 1, μ<sub>n</sub> = 2 log* n + O(1) | `mu_eq_two_logStar_add_O_one` |
| Lemma 2, T ≤ 2 min(m, N) + 2 | `T_bound` (`Times.lean`) |
| Lemma 3, witnesses | `row_witness`, `col_witness` (`Permanence.lean`) |
| Inequality (2), V ≤ T ≤ U + 1 | `V_le_T_le_U` |
| Lemma 4, detection | `detection_rate` (`Limit.lean`), via `detection_bound`, `detection_exp` |
| Lemma 5, two-step coupling | `rectangle_U`, `rectangle_V` (`Compare.lean`) |
| Proposition 6, induction | `uniform_D` (`Recursion.lean`) |
| Section 7, square to rectangle | `square_data` (`Square.lean`), `mean_abs_dev_of_rect_step` |

Two steps differ from the paper, both proved: two independent samples of ⌊N/2⌋ columns replace the Poisson sample in
Lemma 4, and a resampling identity for binomial counts replaces Stirling's formula for the atoms in Section 4.

## Build and check

```
lake exe cache get        # prebuilt Mathlib
lake build
lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml     # 10 stronger, false variants, each rejected
```

`axiom-validation.txt` and `build-validation.log` are the outputs of the release build; `SOURCE-SNAPSHOT.json`
records the source revision.
