# Lean proof: words that stay delicate under many changes

| Paper | Lean | Axioms |
|---|---|---|
| Theorem 1 | `Delicate.thueMorse_isDelicate_iff`, `Delicate.exists_delicate_overlapFree` | standard |
| Theorem 2 | `Delicate.Binary.exists_cubeFree_interval`, `Delicate.Binary.not_isDelicate_cubeFree` | standard and six compiled checks |
| Theorem 3 | `Delicate.Ternary.exists_squareFree_near`, `Delicate.Ternary.not_isDelicate_squareFree` | standard and nine compiled checks |

The standard axioms are propext, Classical.choice and Quot.sound. In each family `IsDelicate k w` says that `w` is nonempty and free of the
repetition in question, and that no other such word of the same length is at Hamming distance between 1 and `k` from it. No result from the
literature is assumed.

## The compiled checks

Theorems 2 and 3 need facts about automata with up to six million states. `DelicateCompute/` builds their tables and checks them. It does not
import Mathlib and is compiled to native code. The files in `LeanProofs/Delicate/Cert/` run the checks with `native_decide`, which adds one
axiom for each run. The program that builds the tables is not verified and need not be: `LeanProofs/Delicate/Automaton.lean`,
`CubeAutomaton.lean` and the files after them prove that any table that passes the checks has the stated meaning. What is taken on trust is
that the compiled checks compute what their definitions say. The programs in `../verify` confirm the same estimates independently.

## Paper to Lean

| Paper | Lean, in `LeanProofs/Delicate/` |
|---|---|
| Sections 2 to 4, Theorem 1 | `OverlapFree.lean`: `tm_overlapFree`, `shifted_dist`, `no_parity_change` (Lemma 4), `rigid` (Proposition 5) |
| Lemma 6 | `Packing.lean`, and `CF.not_two_shifts` in `CubePacking.lean` |
| Proposition 7 | the structure `CEst` in `CubeFreeEst.lean`, proved in `CubeAutomaton.lean`, `CubeCounts.lean`, `CubeFreeTheorem.lean` |
| Lemma 8 | `cube_hit_separated`, `card_near` |
| Lemma 9 | `card_huge` |
| Section 6.3 | `exists_pair`, `exists_one`, `no_huge` in `CubeFreeMain.lean` |
| Section 6.4 | `mem_bad` in `CubeFreeFill.lean`; `card_A` to `card_D` and `exists_fill` in `CubeFreeLoss.lean` |
| Proposition 10 | the structure `Est` in `SquareFreeEst.lean`, proved in `States.lean`, `Weights.lean`, `BridgeCount.lean`, `SquareSum.lean`, `Scores.lean` |
| Lemmas 11 and 12 | `hit_separated` in `Packing.lean`; `SquareFreeMarks.lean` |
| Sections 7.2 to 7.4 | the other files `SquareFree*.lean` |

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # prints the axioms of every theorem above
```

The compiled checks take 5 to 50 seconds each, and several run at once; the largest needs a few gigabytes of memory.

`scripts/mutants.toml` plants 23 false or unprovable variants in the proofs, and `scripts/compute_mutants.py` plants 16 errors in the compiled
tables. All are rejected, and the untouched files pass:

```
cd scripts && python3 mutate.py mutants.toml && python3 -I compute_mutants.py      # Python 3.11 or later
```

`PaperLib/` is vendored by the source project and is not used by this proof.
