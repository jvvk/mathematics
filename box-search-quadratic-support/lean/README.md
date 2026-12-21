# Lean proof sources

Lean 4.36.0; lake-manifest.json pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0).
SOURCE-SNAPSHOT.json records the development commit and the hash of each source file it lists (not every file of this folder). Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 mutate.py mutants.toml

The first command fetches the pinned Mathlib cache, the second compiles the proofs (a few minutes), the
third prints the statements and axioms of the headline results, and the last runs the mutation tests: each
of the 20 mutants plants one wrong definition, constant or statement in a copy of a proof file and checks
that Lean reports an error in that copy. A timeout or a crash counts as a failure of the run, not as a
rejection. The run ends `20/20 mutants rejected, all controls pass` (about 3 minutes once the proofs are built). The output of the v2 run (21 December 2026) is in `mutation-validation.log`, with each mutant's full Lean output in `scripts/mutation-logs/lidbetter/`. In v2 the mutant "footrule allows r = -1" no longer deletes the hypothesis (which left an undefined name); it weakens it to the tautology `r ≠ -1 ∨ r = -1` and adapts the one caller, so its only error is at the step of the proof that needs `r ≠ -1`.

Both theorems of the paper are formalised from first principles: the game itself, Lidbetter's optimality
criterion, and both strategies with their exact weights. Nothing is taken as a hypothesis beyond the
statements' own (`F` a finite field; `2m+1` prime and `m ≥ 2`; `a, b > 0`). `PaperLib/` (vendored by the
development project, Apache License 2.0, see `NOTICE`) is not used by these proofs.

| Paper | Lean (`LeanProofs/Lidbetter/`) |
|---|---|
| The game: cost of a pair, `e₂`, `e₃`, the value `T − e₃/e₂` | `AGL.lean`: `cost`, `pairSum`, `tripleSum`, `value` |
| Lemma 3 (criterion): `∑_H π(H) S_H(o) = e₃` for every order; no strategy beats the value | `AGL.lean`: `hider_identity`, `mixture_identity`, `no_better` |
| Sharp 2-transitivity of `x ↦ u x + c` | `AGL.lean`: `pair_transfer`, `single_transfer` |
| The words `A, B, C, D` and the orders of a column | `AGL.lean`: `Word`, `fP`, `fQ`, `Col`, `perm`, `pos`, `pos_injective` |
| Cost of a pair from its two ranks (the table of Section 2, Lemma 6's `S`) | `AGL.lean`: `cost_pos`, `pp_point`, `qq_point`, `pq_point` |
| Lemma 5 (weights `λ, μ`) | `AGL.lean`: `lam`, `mu`, `lam_pos`, `lam_lt_one`, `mu_pos`, `mu_lt_one`, `pp_identity`, `qq_identity` |
| Lemma 6 (mixed pairs) and `θ` | `AGL.lean`: `mFull`, `mId`, `mRev`, `theta`, `theta_balance`, `id_gap_C`, `rev_gap_C` (and `D`) |
| Theorem 1 | `AGL.lean`: `expected_eq_value`, `optimal` |
| `‖u‖` on `ZMod (2m+1)`, the distance identity | `Fold.lean`: `fold`, `fold_neg`, `dist_identity` |
| Lemma 8 (footrule): `N(γ r) + 2 N(r) = 2m(m+1)`, `γ(γ(r)) = −1/r`, `3 N(r) = 2m(m+1)` | `Fold.lean`: `Nf_func`, `gam_gam`, `three_Nf`, `sum_min_pair` |
| `σ_v` is a ranking, `σ_v(z) = σ_z(v)`, gap balance | `Fold.lean`: `rank_inj`, `rank_comm`, `sum_rank_left`, `gap_balance` |
| Theorem 2 | `Fold.lean`: `expected_eq_value`, `optimal` |

Deviations from the paper, all in the direction of a shorter formal proof. `θ` is defined from the rank-cost
sums of Lemma 6 rather than by its closed form (the two agree). The two parities of Lemma 6 are handled by a
recursion from `m` to `m + 2`. `no_better` takes nonnegative weights as a hypothesis (`_hw`), but its proof does not use it. In `Fold.lean` the
footrule identity is proved over all of `ZMod (2m+1)` and halved only for gap balance, gap balance is stated
through the larger of the two ranks, and `v` runs over `1, …, m`, which gives the support `n²` directly.

`LeanProofs/Lidbetter/Report.lean` lists the claims checked by `CheckClaims.lean`. Every one uses only
propext, Classical.choice and Quot.sound (axiom-validation.txt). The folder was compiled in an isolated
build without the development cache (build-validation.log). `lake build` prints Mathlib style-linter
notices (long lines, unused section hypotheses in `AGL.lean`); none is an error.
