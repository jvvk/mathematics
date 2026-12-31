# Lean proofs for cubic chains and necklaces

Lean 4 (v4.36.0) with Mathlib. `IsCube s` means s = t³ for some t > 0, and `c u r = (u + 7 - r) / 8` is the child
upper bound for residue r (the paper's c<sub>r</sub>(u)). Everything is in `LeanProofs/CubicChains/Basic.lean`.

| Paper | Lean |
|---|---|
| 8t³ = (2t)³: eight times a cube is a cube | `CubicChains.cube_mul_eight` |
| Decomposition table, rows 1 to 5: every child edge maps to a parent edge (B children on residues r, 6 − r and r, 7 − r; the H child on residue 3; the G child on residue 7) | `lift_GF_pair`, `lift_GF_three`, `lift_GF_seven`, `lift_H`, `lift_B` |
| Every child bound is ⌊u/8⌋ or ⌊u/8⌋ + 1 | `child_bound` |
| Children are smaller than the parent (u ≥ 8) and at least L when u ≥ 8L | `child_lt`, `child_ge` |
| The two sides of every bipartite child differ by at most one (B parents with m ∈ {n, n + 1}; G/F and H parents) | `child_balanced_B`, `child_balanced_G`, `child_balanced_H` |
| The residue classes cover [8L, u) exactly once: each x is 8z + r with L ≤ z < c<sub>r</sub>(u) for a unique (z, r), and conversely every such 8z + r lies in [8L, u) | `residue_cover`, `residue_mem` |
| Lemma 3, degree-one facts: for 256 ≤ n ≤ 472, vertex 256 lies in 1..n, is adjacent to 87 (256 + 87 = 7³) and to nothing else; for 344 ≤ n ≤ 384 the same for 343 with 169 and 344 with 168 (sums 8³) | `degreeOne_256`, `degreeOne_343`, `degreeOne_344` (built from `deg_one_256_472`, `deg_one_343_384`, `deg_one_344_384` and `SoleNeighbour.mono`, which says "no other neighbour" passes to shorter ranges) |

Not formalised: the skeleton substitution argument (Section 3 of the paper, proved by hand), the finite certificate
(checked by two programs in `../verify`), the small-case searches of Proposition 4, the full degree count of Lemma 3
(the Python checker runs it for every n ≤ 472), and the graph-theoretic step that a Hamiltonian path has at most two
vertices of degree one. The single-neighbour facts reduce, by `isCube_iff_small`, to
a check over the cubes t³ with t < 10, done by `decide`.

## Check

```
lake exe cache get        # Mathlib build cache
lake build                # build-validation.log is the log of the release build
lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the statements and `#print axioms` for each; each depends only on `propext`,
`Classical.choice` and `Quot.sound` (`axiom-validation.txt`). No `sorry`, no `native_decide`.

## Mutation tests

`scripts/mutants.toml` plants 23 stronger, false statements, at least one per theorem above: 4t³ in place of 8t³; the
wrong partner residue in each lift, including `lift_H` (6 − r, 7 − r, residue 4) or the wrong child test (x + y + 1
for G); child bound always ⌊u/8⌋; child smaller from u ≥ 1; at least L from 7L ≤ u; a B parent with m = n + 2; in G
and H, one side of the bipartite child never larger than the other; the residue cover from 8L − 1, and its converse
one step too strict; `isCube_iff_small` up to 1000; monotonicity reversed; 88 as the neighbour of 256; the
single-neighbour facts one step too far (343 up to 386, 344 up to 385, 256 up to 473, where 729 − 343 = 386,
729 − 344 = 385 and 729 − 256 = 473 enter); and the degree-one statements over a wider range (256 up to 473, 343 from
342, 344 up to 385). Each makes the build fail at the mutated theorem and the unmutated file compiles;
`scripts/mutation-run.txt` gives each first error. Two of the range mutants (256 up to 473, 344 up to 385) fail where
the proof applies monotonicity, so by themselves they show the proof uses the range; the statements are false all
the same, since 473 and 385 are second neighbours. Run: `cd scripts && python3 mutate.py mutants.toml`.

`PaperLib/` is vendored from DeepMind's PaperLib (Apache-2.0, see `NOTICE` and `LICENSES/`); these proofs do not use it.
