# Lean proofs for the q-Fano α-point note

Lean 4 (v4.36.0) with Mathlib. Lemma 6 of the paper is proved in full and Lemma 8 in part (below); the searches (Lemmas 4 and 5, the
certificate run of Theorem 1 and the searches of Theorem 2) are not in Lean and are checked by the programs in
`../verify`.

| Paper | Lean | File |
|---|---|---|
| Lemma 6: if `L · Σ_{ℓ⊂T} y_ℓ > 7 · Σ_ℓ y_ℓ` for every available plane `T`, there is no completion (stated for blocks of any size `r`) | `QFano.no_exactCover_of_certificate` | `LeanProofs/QFano/Certificate.lean` |
| Lemma 8, first part: a linear involution of `𝔽₂⁷` permuting the blocks of a design fixes a 4-space `W` pointwise, and exactly one block lies in `W` | `QFano.involution_fixSpace` | `LeanProofs/QFano/Involution.lean` |

The file docstrings number these Lemma 2 and Lemma 3, after the report they were formalised from; the paper numbers
them 6 and 8. The rest of Lemma 8 (29 fixed blocks, five or seven through a point of `W`) is proved in the paper only.
`LeanProofs/QMiddleLevels/Count.lean` is a counting helper (the number of `k`-dimensional subspaces) that
`Involution.lean` imports.

## Check

```
lake exe cache get        # Mathlib build cache
lake build                # build-validation.log is the log of the release build
lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the statements and `#print axioms` for both theorems; each depends only on `propext`,
`Classical.choice` and `Quot.sound` (`axiom-validation.txt`). No `sorry`.

## Mutation tests

`scripts/mutants.toml` plants 7 proof mutations (a non-strict certificate inequality, a dropped nonempty hypothesis, a
fixed space of dimension 5 or at least 5, the identity allowed as involution, a fixed block meeting `W` in a point,
a wrong line count); each makes the build fail and both controls compile. Two of them (the dropped hypotheses) fail
because the proof refers to the deleted name, so they test the proof's dependence on that hypothesis rather than a
false statement; `scripts/qfano-mutation-run.txt` gives each first error and `scripts/qfano-mutation-logs/` the full diagnostics. Run: `cd scripts && python3 mutate.py mutants.toml`.

`PaperLib/` is vendored from DeepMind's PaperLib (Apache-2.0, see `NOTICE` and `LICENSES/`); these proofs do not use it.
