# Lean proofs for Delannoy's double exchanges

Lean 4 (v4.36.0) with Mathlib. Positions are `ZMod m`, `s i` exchanges positions i and i + 1, and the move is
`g p i = s i * s (i + p)`.

| Paper | Lean | File |
|---|---|---|
| Lemma 3, the product identity: g<sub>i</sub> g<sub>i+p</sub> ⋯ g<sub>i+(k−1)p</sub> = s<sub>i</sub> s<sub>i+kp</sub> (the gcd step and the membership conclusion are on paper) | `DelannoySwaps.tele` | `LeanProofs/DelannoySwaps/Basic.lean` |
| Lemma 4, key step: (XY)² = (s<sub>d</sub>s<sub>d+1</sub>)⁻¹ for X = s<sub>0</sub>s<sub>d</sub>, Y = s<sub>d+1</sub>s<sub>2d+1</sub>, d ≥ 2, m ≥ 2d + 3 | `DelannoySwaps.gen_identity` (from the group identity `sq_identity`) | same |
| Rotation conjugates s<sub>i</sub> to s<sub>i+1</sub> (that it then permutes the moves is one line on paper) | `DelannoySwaps.rot_conj` | same |
| Part 1, obstruction: for m = 2n, p = n ≥ 2, every product of moves commutes with j ↦ j + n | `DelannoySwaps.closure_le_centralizer` | same |
| Part 1, Delannoy's belief fails: the 3-cycle s<sub>0</sub>s<sub>1</sub> is not a product of moves | `DelannoySwaps.three_cycle_not_mem` | same |

Not formalised: Lemma 2 (adjacent 3-cycles generate A<sub>m</sub>, classical), the generation half of Proposition 5
and Proposition 6. The case n = 2 of `three_cycle_not_mem` evaluates one equation in `ZMod 4` with `decide`.

## Check

```
lake exe cache get        # Mathlib build cache
lake build                # build-validation.log is the log of the release build
lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the five statements and `#print axioms` for each; each depends only on `propext`,
`Classical.choice` and `Quot.sound` (`axiom-validation.txt`). No `sorry`, no `native_decide`.

## Mutation tests

`scripts/mutants.toml` plants 6 false or stronger statements (telescoping one move too far; the identity without the
inverse; d = 1 allowed; m = 2d + 2 allowed; the group identity without `a` commuting with `e`; the obstruction for
n = 1). Each makes the build fail and the unmutated file compiles; `scripts/mutation-run.txt` gives each first error.
Two (d = 1, m = 2d + 2) fail inside the proof, so they test the proof's dependence on that hypothesis. The mutant that
drops `hae` fails with an unknown identifier, which by itself only shows the proof uses the binder; the mutated
statement is false, though (b = c = 1, a = (1 2), e = (2 3) gives (ae)² a 3-cycle, not 1), so rejecting it is right. Run: `cd scripts && python3 mutate.py mutants.toml`.

`PaperLib/` is vendored from DeepMind's PaperLib (Apache-2.0, see `NOTICE` and `LICENSES/`); these proofs do not use it.
