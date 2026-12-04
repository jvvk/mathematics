# Lean formalisation: Pang's map on reduced symmetric bumpless pipe dreams

Lean 4 (v4.34.0) with Mathlib. `LeanProofs/SymplecticBPD/Main.lean` states the headline results and prints their
axioms; `CheckClaims.lean` restates them. Every theorem depends only on `propext`, `Classical.choice` and
`Quot.sound` (`axiom-validation.txt`). No `sorry`, no `native_decide`.

Coverage: **Theorems 3.5, 5.1, 6.2 and 7.1 and Corollary 7.2 of the paper in full, with every lemma they use.** Not
formalised, and cited in the paper: Hamaker–Marberg–Pawlowski Thm. 3.12 (a set in the strict lower triangle lies in
FD(z) if and only if a reading word of it is an fpf-involution word for z), and Proposition 8.1 (the two sets have the
same size, from the two expansions of the fpf-involution Schubert polynomial). The Lean statement of Theorem 6.2
therefore ends at "the column reading word of ψ(B) is an fpf-involution word for z".

The model. A grid is a function `ℕ → ℕ → Tile`, indexed from 1, blank outside `[n] × [n]` (`Normal`). `IsBPD`
checks that tiles match along edges. Pipe labels are computed by propagating entry labels through the tiles; the exit
labels of a grid are, by definition, the entry labels of its transpose, so `w` (exit row to pipe) and `π` (pipe to
exit row) are inverse bijections of `[n]` (`w_bijOn`), and a symmetric grid has an involution (`Symm.w_w`).
`FBPD n g` bundles: a bumpless pipe dream, symmetric, fixed-point-free, reduced (no two pipes cross twice). A step is
the transition system `Micro` (slide, hop, non-final shift) followed by `Final` (final shift); `Nabla n g g' a x0`
is one step from first row `x0` with pop column `a`; `Pops n g L` iterates steps until no off-diagonal blank is
left, recording `(a, r)` with `r = 1 + (x0 - 1)/2`; `Psi n g D` says `D` is the set of cells `(a - r + 1, r)`.
The definitions of reading order, reading word and fpf-involution word (`IsReadingOrder`, `ReadingWord`, `FPFWord`)
are written out from Hamaker–Marberg–Pawlowski.

| Paper | Lean |
|---|---|
| Lemma 2.1, crossing count | `crossParity` (`Crossing.lean`), `totalCross_ge`, `reduced_iff` (`Reduced.lean`) |
| Lemma 2.2, one column move | `colMove`, `MoveSetup.isBPD` (`ColMove.lean`), `exists_moveSetup` (`ColMoveSetup.lean`), `MoveSetup.lemmaA_i`, `MoveSetup.lemmaA_ii` (`LemmaA.lean`) |
| Lemma 3.1, diagonal tiles | `lemmaB` (`Perm.lean`) |
| Lemmas 3.3, 3.4 | `lemmaC` (`Step.lean`), `lemmaD` (`SymShift.lean`) |
| Theorem 3.5, the step is well defined | `ShiftCtx.bpd`, `ShiftCtx.symm`, `ShiftCtx.nonfinal`, `ShiftCtx.final` (`Sync.lean`), `exists_final`, `final_spec`, `nabla_unique` (`Step.lean`) |
| Lemma 4.1 (first blank row, blocks of Θ) | `Start.odd`, `all_block`, `w_block` (`Block.lean`) |
| Lemma 4.2, Lemma 4.3 | `nabla_spec`, `pops_exists`, `pops_spec` (`Traj.lean`) |
| Lemma 5.2, runs | `Tr`, `TrSpec`, `tr_spec` (`Runs.lean`), `tr_row_keep` (`O2.lean`) |
| Proposition 5.3, the invariant | `Inv2`, `Inv2.micro`, `Inv2.star` (`O2.lean`) |
| **Theorem 5.1** (O2) | `o2 : O2Statement n` (`O2.lean`) |
| Theorem 6.2 | `p2` (`P2.lean`) |
| Theorem 7.1, a step is undone by its pop | `nabla_inj` (`P3.lean`) |
| Corollary 7.2 | `pops_inj` (`P3.lean`), `pops_of_psi`, `psi_inj` (`P2.lean`) |
| **Headline** | `psi_total`, `psi_functional`, `psi_word`, `psi_injective` (`Main.lean`) |

## Build

The mutation runner needs Python 3.11 or later (`tomllib`). On the author's machine the isolated build took about
nine minutes (`build-validation.log`).

```
lake exe cache get                     # Mathlib build cache
lake build                             # compiles every module
lake env lean CheckClaims.lean         # statements and axioms of the headline results
cd scripts && python3 mutate.py mutants.toml
```

`scripts/mutants.toml` plants ten false statements (crossing parity flipped, Lemma 3.4 with `x1 ≥ y + 3`, a final
shift lowering the inversion count by 4, an even first blank row, pops with `a ≥ 2r + 1`, a hop gap of 3, the
invariant's conditions (A) and (C) strengthened by one, ψ avoiding the subdiagonal, and injectivity for two different
images); each is compiled as a mutated copy of its own file, and all ten are rejected.
