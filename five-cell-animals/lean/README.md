# Lean proof: most five-celled animals tile the plane

| Paper | Lean | Axioms |
|---|---|---|
| Lemma 4 | `FiveCell.lemma_four` | standard |
| Lemma 6 | `FiveCell.lemma_six` | standard |
| Lemma 7 | `FiveCell.lemma_seven` | standard |
| Theorem 2 | `FiveCell.theorem_two` | standard |
| Theorem 3 | `FiveCell.theorem_three` | standard |
| Theorem 8 | `FiveCell.theorem_eight` | standard |
| Proposition 9 | `FiveCell.proposition_nine` | standard |
| Proposition 10 (a), (b) | `FiveCell.proposition_ten_a`, `FiveCell.proposition_ten_b` | standard |
| Proposition 11 | `FiveCell.proposition_eleven` | standard |

The standard axioms are propext, Classical.choice and Quot.sound. No result from the literature is assumed.

**Not formalised:** Theorem 1 and the counting in Section 5, the remark that the tilings can be chosen periodic, and Proposition 14.

## Definitions

- `TilesPlane A` says that the plane is a disjoint union of translates of the four rotated copies of `A`. `tilesPlane_iff` states this as a
  set of placed copies that are pairwise disjoint and cover the plane.
- `TilesHalf A` allows translations and half-turns only. `TilesHalf.tilesPlane` gives `TilesPlane A` from it.
- `Generic`, `TypeT` and `TypeC` are the definitions of Section 3, with the types read modulo `5 G`.
- `nu` is the valuation at `1 + i` in Mathlib's Gaussian integers, `SpansFive` says that the cells do not lie on one line modulo 5, and
  `SameDir` compares directions modulo 5.

Theorem 2 is stated for the cells `p + t v`, where `t` runs over five integers whose differences have no common factor.

## Files, in `LeanProofs/FiveCell/`

| File | Content |
|---|---|
| `Defs.lean` | tilings, and how to translate them and repeat them in cosets |
| `TwoColour.lean` | Lemmas 4, 6 and 7 |
| `Line.lean`, `Signs.lean`, `Main.lean` | five cells in a line; the sign arrays of Case 3 |
| `Theorems.lean` | Theorems 2 and 3 |
| `Plane.lean` | Theorem 8 |
| `TypeT.lean` | Proposition 9 |
| `Gaussian.lean` | the valuation at `1 + i`, Proposition 10 |
| `FourCopies.lean` | Proposition 11 |

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # prints the axioms of every theorem in the first table
```

`scripts/mutants.toml` plants 14 false or broken variants and `scripts/mutants-plane.toml` plants 17. All are rejected, and the untouched files
pass:

```
cd scripts && python3 mutate.py mutants.toml && python3 mutate.py mutants-plane.toml      # Python 3.11 or later
```

`PaperLib/` is vendored by the source project and is not used by this proof.
