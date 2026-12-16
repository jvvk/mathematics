# When a product state stays a product state

**Vamshi Jandhyala · Lean companion v1 · 16 December 2026**

This standalone archive accompanies the Hexagon edition. It extends the
[preprint v2 development](https://doi.org/10.5281/zenodo.24448298).
The version number here refers to the proof archive. The earlier manuscript,
computational examples and mutation tests remain available in the v2 record.

## Reproduce

With Lean's elan and Python 3 installed, run these commands from the extracted directory.

```sh
lake exe cache get
python3 audit.py
```

Lean and Mathlib are pinned to v4.34.0. The script builds 28 Lean files in
dependency order in a fresh temporary directory and checks the reports of
36 declarations against the list `propext`, `Classical.choice`, `Quot.sound`.
It writes the statements and their axiom dependencies to `axiom-validation.txt`.
The recorded build used the dependency cache for the supplied manifest
via `MATHLIB_LEAN_PATH`. By default the script uses Lake's environment.
For an ordinary incremental build use `lake build` and `lake env lean CheckClaims.lean`.

## Guide to the statements

All names are relative to `ProductTrajectory`. The matrices are in fixed
product bases. The action on a state is `evolve H v t`, the matrix exponential
of −itH applied to v. The quantifier over the local generators precedes the
quantifier over real times. The construction only requires this one orbit
to consist of product vectors.

| Paper | Declaration |
| --- | --- |
| 1. Constant local generators | `bipartite` |
| 2. Any positive number of parties | `multipartite` |
| 3. Agreement on the smallest invariant subspace | `cyclic_local` |
| 4. Orthogonal exponential sums, including frequency membership | `main` |
| 5. Frequency lattice | `exists_lattice` |
| 6. Injectivity of evaluation along the torus trajectory | `eq_zero_of_eval_zt` |
| 7. Rank-one factorisation over a GCD domain | `exists_vecMulVec_of_minors` |
| 8. Weighted homogeneity | `isWeightedHomogeneous_of_mul` |
| 9. Orthogonality of both polynomial factors | `core` |
| 10. Maximally entangled two-qubit trajectories | `maximal_local` |
| Exchange counterexample | `Heisenberg.actual_motion`, `Heisenberg.schmidt`, `Heisenberg.constant_concurrence`, `Heisenberg.no_constant_local` |
| Opening examples | `Heisenberg.zz_example`, `Heisenberg.exchange_example` |

The spectral and algebraic arguments allow collisions of eigenvalues.
For Theorem 10 maximal entanglement is expressed by the reduced matrix
being proportional to the identity. In the counterexample the Schmidt
statement computes the spectrum after trace normalisation. The conclusions
are mathematical existence statements. No executable solver is required.

The original development was prepared with Anthropic Claude. OpenAI Codex
extended the formalisation to the Hamiltonian statements, both corollaries,
the frequency refinement and the examples, and prepared this archive.
The reports record kernel checking of the stated results. They do not
assess historical priority, cited literature or peer review.

Code is distributed under the MIT licence in LICENSE.
