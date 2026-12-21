# Lean proof sources

Lean 4.36.0; lake-manifest.json pins Mathlib to fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (v4.36.0) and
TauCeti to its v4.36.0 tag. SOURCE-SNAPSHOT.json records the development commit and the SHA-256 of every Lean
source, the lakefile, the manifest and the mutation scripts. Build caches are excluded.

    lake exe cache get
    lake build LeanProofs
    lake env lean CheckClaims.lean
    cd scripts && python3 -I mutate.py mutants.toml

The first command fetches the pinned Mathlib cache, the second compiles the proofs (the kernel computation in
`Window.lean` takes a few minutes), the third prints the statements and axioms of the results below
(`axiom-validation.txt` holds its output), and the last runs the mutation tests (15 mutants; the last one
re-runs the kernel computation). Each mutant states one stronger, false variant: girth 336 for general cubic
graphs, girth 335 for bipartite ones, 3-colourable in place of bipartite, slot bound 253, `Far (W + B)` in place
of `Far (W + B + 1)`, cycles of length 3W − 1, the constant M₈₄ minus one (both in the probability and in the
kernel value), a dependency bound of 31000 (which makes e·p·(d+1) about 1.001), a uniform offer law, slot-event
probability 1/9, phase blocks of size B − 1, other-candidate sets of size W − 1, slots of length 2W + 1, and the
separation lemmas from `Far (W + B)`. The run checks that Lean then reports an error in the mutated file; five
untouched files compile first (`runs/mutation-summary.txt`).

## The statements

`Main.lean`, namespace `DomaticGirth336`:

* `domatic_three_of_girth_337`: a finite cubic graph (`G.IsRegularOfDegree 3`) with a perfect matching and
  `337 ≤ G.egirth` has `φ : V → ZMod 3` with `IsDomatic G φ`, i.e. every closed neighbourhood contains every colour.
* `domatic_three_of_bipartite_girth_336`: the same with `G.Colorable 2`, a perfect matching and `336 ≤ G.egirth`.

`IsDomatic G φ` is `∀ v c, φ v = c ∨ ∃ u, G.Adj v u ∧ φ u = c` (`LeanProofs/DomaticGirth/Statement.lean`). König's
theorem is not formalised; the bipartite statement takes the perfect matching as a hypothesis.

## Paper to Lean

| Paper | Lean |
|---|---|
| Lemma 2 (girth gives separation) | `DomaticGirth.far_of_egirth` (`DomaticGirth/OfGraph.lean`), with the orientation of the 2-factor in `Orientation.lean` |
| Slots, (1), halves, blocks | `DomaticGirth336/Slots.lean`: `CycleModel.slots`, `slotLen_bounds`, `bc_range`, `exists_zpow_of_slot`, `exists_zpow_of_phaseIdx` |
| Lemma 3 (completions give a domatic colouring) | `Colouring.lean`: `colour`, `Comp`, `isDomatic_colour` |
| Offers, (5); no bad event gives a colouring | `Events.lean`: `offer`, `Bad`, `not_inSel_of_offered`, `isDomatic_of_good` |
| Lemma 4 (reachable pairs) | `Window.lean`: `reachB`, `exists_seq_of_testBit_reachB`, `sum_words` |
| Lemma 5 (separation) | `Slots.lean`: `slot_mate_win_ne`, `phaseIdx_mate_win_ne`, `mate_win_sep` |
| Lemma 6 (offer law) | `Measure.lean`: `measureReal_offer`, `measureReal_fibre` |
| (6), (7): the exact probability | `Measure.lean`: `measureReal_bad` (an identity), `measureReal_bad_eq`; `Window.lean`: `missTotal_eq` (kernel) |
| Lemma 7 (dependency count) | `Count.lean`: `determined_bad`, `nbhd_sub`, `card_nbhd`, `card_nbhd_le` |
| Lemma 8 (local lemma) and e·p·(d+1) ≤ 1 | `DomaticGirth.UniformPi.exists_avoid` (from the vendored TauCeti variable-model local lemma), `lll_numeric` |
| Theorem 1 | `Main.lean`: `exists_colouring`, `per_even_of_colorable`, `domatic_three_of_girth_337`, `domatic_three_of_bipartite_girth_336` |

`LeanProofs/DomaticGirth/` holds the seven modules of the earlier girth-8850 development that the proof imports
(statement, cycle model, orientation, girth separation, slot arithmetic, the uniform product measure and the
local lemma wrapper); they are unchanged. Every result in `CheckClaims.lean` uses at most `propext`,
`Classical.choice` and `Quot.sound` (`axiom-validation.txt`; the kernel computation uses only `propext`). The
folder was compiled in an isolated build without the development cache (`build-validation.log`).

## Vendored code

`LeanProofs/Vendor/TauCetiLLL/` holds three files of TauCetiProject/TauCeti (Apache License 2.0,
`LICENSES/Apache-2.0.txt`), unmodified except for their module paths (`NOTICE`). The TauCeti package itself is
also a dependency (the vendored `VariableModel.lean` imports its independence lemmas).
