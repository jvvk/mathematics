# The largest cyclic critical group on a star or a complete graph

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A star with six leaves. The centre carries the number 1 and the leaves carry 2, 3, 7, 43, 3612 and 3612."></p>

<p align="center"><b>These six numbers give the largest cyclic critical group on a star with six leaves: it has order 2 · 3 · 7 · 43 = 1806.</b><br><sub>Proves Conjecture 25 of Archer, Diaz-Lopez, Glass and Louwsma, Electronic J. Combinatorics 31(1) (2024), P1.5</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An *arithmetical structure* on a graph puts positive integers d and r on every vertex so that d times r at a vertex is the sum of the r
at its neighbours, and the r have no common factor. Its *critical group* is the finite part of the cokernel of diag(d) − A. On a star with
n leaves the structures are the solutions of 1/d₁ + … + 1/dₙ = d₀ in positive integers.

Let a₁ = 1 and aₖ₊₁ = aₖ² + aₖ, so that the sequence is 1, 2, 6, 42, 1806, 3263442, …

- **Theorem 1.** For n ≥ 4 the largest cyclic group that is the critical group of an arithmetical structure on the star with n leaves is
  Z/aₙ₋₁Z. The same is true for the complete graph with n vertices.

That this group occurs is due to Archer, Diaz-Lopez, Glass and Louwsma. New here is that no larger cyclic group does.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25713592](https://doi.org/10.5281/zenodo.25713592),
identical to this folder at tag `star-critical-groups-v1`. Hexagon: [2612.10225](https://hexagonmath.org/2612.10225). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, for stars and for complete graphs | **formalised in Lean 4 with Mathlib** from the definition of the critical group, standard axioms only |
| n = 4, 5, 6 | a program that lists all 20, 170 and 3650 structures; for n = 4, 5 it computes the groups from the matrices |
| Numerical claims in the proof | the same program |

## Contents
- `paper/`: `starcyclic.tex` and `starcyclic.pdf`.
- `verify/`: `check.py` and its output `expected.txt`; `mutants.toml` holds seven planted errors that it rejects.
- `lean/`: the formal proof, `StarCritical.largest_cyclic_star` and `StarCritical.largest_cyclic_complete`. See `lean/README.md`.

## Reproduce
Requirements: Python 3.10 or later and a LaTeX installation. This takes a few seconds.

```
cd verify && python3 -I check.py 6 | diff - expected.txt
cd ../paper && latexmk -pdf starcyclic.tex
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
