# Lean proof: M<sub>2</sub>(3) has a Hamilton cycle

| Paper | Lean | Axioms |
|---|---|---|
| Theorem 1 for q = 2 | `QMiddleLevels.M_isHamiltonian` | standard |
| A Hamilton cycle exists (existential form) | `QMiddleLevels.exists_hamiltonianCycle` | standard |

The standard axioms are propext, Classical.choice and Quot.sound. `M` is the `SimpleGraph` on
`Vert = {U : Submodule (ZMod 2) (Fin 7 → ZMod 2) // finrank U = 3 ∨ finrank U = 4}`, with a 3-dimensional vertex adjacent to each
4-dimensional vertex that contains it. `M_isHamiltonian` is Mathlib's `SimpleGraph.IsHamiltonian M`. No result from the
literature is assumed. Only q = 2 is formalised; the arguments for q ≥ 3 are in the paper and in `../verify/`.

## Paper to Lean

The proof follows Section 8.1 of the paper: a block of 186 subspaces and its images under multiplication by α<sup>114</sup>,
where α<sup>7</sup> = α + 1.

| Step | Lean, in `LeanProofs/QMiddleLevels/` |
|---|---|
| The block (186 sets of exponents of α) and the table of powers of α | `Data.lean`: `pwTable`, `blockList`, `dShift` (= 114), `keyShifts`; generated from the certified cycle |
| Sets of exponents as subspaces of 𝔽<sub>2</sub><sup>7</sup> | `Bridge.lean`: `pw`, `vec`, `e`, `mem_W_iff` |
| The block alternates 3- and 4-spaces, each nested in the next | `Main.lean`: `blk_closed`, `blk_card`, `blk_chain` |
| Multiplication by α keeps subspaces, sizes and containments | `Shift.lean`: `sh`, `closed_sh`, `card_sh`, `sh_subset` |
| α<sup>114</sup> times the first subspace lies in the last, so the copies join up | `Main.lean`: `blk_junction`, `vtx_adj`, `vtx_period` |
| The 23,622 vertices are distinct: a shift fixing a set of 7 or 15 exponents is trivial | `Shift.lean`: `sh_fixed`; `Main.lean`: `blk_key_inj`, `vtx_inj` |
| There are 11,811 subspaces of each dimension | `Count.lean`: `card_subspaces_mul`, from Mathlib's `card_linearIndependent`; `Main.lean`: `card_vert` |

The cycle itself is the explicit sequence `vtx` (`vtx_adj`, `vtx_period`, `vtx_inj`, `card_vert`).

The finite checks on the 186 listed sets and the 127 powers of α run in the Lean kernel (`decide +kernel`). They check
listed data only; no search runs in Lean.

## Check it

```
lake exe cache get
lake build LeanProofs
lake env lean CheckClaims.lean      # prints the axioms of both theorems
```

`scripts/mutants.toml` plants 11 false variants (wrong vertex count, wrong levels, reversed containment, a junction shift
that does not join the copies, wrong field polynomial, off-by-one ranges, a wrong count formula and others). A variant
counts as rejected only when Lean reports an error in the mutated file itself. All are rejected, and the untouched
files pass:

```
cd scripts && python3 mutate.py mutants.toml      # Python 3.11 or later
```

`PaperLib/` is vendored by the source project and is not used by this proof.
