# Formal proof of Theorems 1.1, 1.2 and 1.3

Lean 4 v4.36.0 with Mathlib v4.36.0, namespace `CubeTiling`. No `sorry`; every theorem in `CheckClaims.lean` depends only on
`propext`, `Classical.choice` and `Quot.sound` (`axiom-validation.txt`).

| Paper | Lean |
|---|---|
| Theorem 1.1 | `almost_every_unfolding_tiles` |
| Theorem 1.3 | `almost_every_unfolding_has_labelling` |
| Theorem 1.2, tiling | `almost_every_shape_tiles`; with labellings `almost_every_shape_has_labelling` |
| Theorem 1.2, number of shapes | `number_of_shapes` |
| The cube can be rolled along every tree, so the theorems are not vacuous | `facet_rolling` |
| Lemma 2.3 | `tiles_of_slotOnce` |
| The cube has 2^d d! symmetries | `card_syms` |
| Lemma 12.2 | `few_shapes` |

The definitions to read are `IsPairing`, `Legal`, `IsFrame`, `turn` and `Rolling` in `Geometry.lean`; `unitCube`, `body`,
`tile`, `Tiles` and `SlotOnce` in `Tiling.lean`; `Facet`, `facetOpp`, `facetTrees` and `HasLabelling` in `Main.lean`; `syms`,
`act`, `sameShape` and `numShapes` in `Shapes.lean`; `netFormula` in `Nets.lean`.

Not formalised: that shapes up to symmetries of the cube are the same as polycubes up to isometry, the computations for d at
most 4, and Table 1. Section 13 of the paper lists where the formal proof differs from the printed one.

## Files by Jonathan Dumas

The proof uses the rounding and concentration results from Jonathan Dumas's
[Almost all trees are graceful](https://github.com/udoj/almost-all-trees-are-graceful). That repository states no licence, so
its files are not copied here. `python3 scripts/fetch_dumas.py` downloads the 14 files at commit f802a23, checks their
hashes, applies the small changes in `scripts/dumas-port.json` (import paths, port to Lean 4.36) and puts them in
`LeanProofs/CubeTiling/Dumas/`. Run it once before `lake build`.

## Mutation tests

`scripts/mutants.toml` alters 26 statements and definitions (a wrong modulus, limit or constant; a wrong rolling rule; wrong
slots; translates of P only). Each makes the unchanged proofs fail. This shows that the proofs depend on these details, not
that every altered statement is false. Run after a build: `cd scripts && python3 mutate.py mutants.toml`.

`PaperLib/` and the TauCeti dependency belong to the shared Lake project and are not used by this proof.

Build: `python3 scripts/fetch_dumas.py && lake exe cache get && lake build && lake env lean CheckClaims.lean`.
