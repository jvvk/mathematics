# Right triangles with a given area plus perimeter

<!-- visual:start -->
<p align="center"><b>Almost every value of area plus perimeter of an integer right triangle comes from exactly one triangle, yet at least (X/7776)^(1/10) − 2 values up to X come from at least two.</b><br><sub>a problem from an early Greek manuscript · square sieve and multiplicative large sieve · polynomial collision family in Lean · census of all 260,500,604 triangles to 10¹⁵</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An early Greek manuscript, edited by Heiberg and Zeuthen and recorded in Dickson's *History* (Vol. II, p. 176), asks for the integer right triangle whose area plus perimeter is a given number A, and solves it for A = 280, 270, 100, 90 by writing A = s(r + 2), with s the semiperimeter and r the inradius. Let R(A) be the number of integer right triangles with area plus perimeter A. Two triangles can share a value ((18, 80, 82) and (25, 60, 65) both give 900), and three can ((39, 760, 761), (72, 429, 435), (140, 225, 265) all give 16380).

- **Theorem 1.** The number of triangles whose value is at most X and is shared with another triangle is O(√X (log X)^(1−1/500)), while all triangles with value at most X number (I/π²) √X log X + O(√X), where I = ½B(¼, ½) = 2.62205… (the main term is, in substance, the Lambek–Moser count of Pythagorean triangles by area, 1955, summed over scales). So almost every attained value is attained exactly once.
- **Theorem 2.** At least (X/7776)^(1/10) − 2 values A ≤ X have R(A) ≥ 2. Scaling any integer right triangle by p = (N + C)(N − 3) + 2, where C is its semiperimeter, d its inradius and N = Cd, gives a triangle with the same value as the triangle of shape (m, n) = (N − 2, 1) at scale N + C.
- **Computation.** All 260,500,604 triangles with value at most 10¹⁵: no value has R(A) ≥ 4, and 98 values have R(A) = 3. Whether R(A) = 2 infinitely often, and whether R is bounded, are open.

The proof of Theorem 1 transfers a divisor of r + 2 between two triangles and tests the resulting quadratic for being a square: a square sieve with the Weil bound and the multiplicative large sieve when the divisor is a little below the square root, and an Erdős multiplication-table argument when both factors are near it.

Preprint v1, 24 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25601277](https://doi.org/10.5281/zenodo.25601277), identical to this folder at tag `right-triangle-area-plus-perimeter-v1`. Hexagon: [2612.07216](https://hexagonmath.org/2612.07216). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Proposition 1 (the collision identity), Theorem 2 (two different triangles for each member, A_k strictly increasing, A_k < 7776(k+1)¹⁰), the parametrisation identities of Section 2 | Lean 4 with Mathlib (`lean/`), standard axioms; 11 planted errors rejected |
| Theorem 1 (the density theorem) | hand proof, Sections 4 to 6; external inputs cited (Weil, Weil–Estermann, the multiplicative large sieve, Mertens) |
| Table 1, the census to 10¹⁵ | `verify/census.c` (divisor enumeration by inradius), checked by `verify/check_census.py` |
| Table 1 to 10⁹ and the small cases of the introduction | `verify/recheck.py` (Euclid parameters), shares no code with `census.c` |
| R(A_k) = 2 for k ≤ 5, Proposition 1 and the bound of Theorem 2 | `verify/family.py` (divisor criterion and exact polynomial algebra) |
| Planted errors in the programs | 15 mutants (4 + 2 in the census and its program, 4 + 5 in the other two), all rejected |

## Contents

- `paper/`: `right-triangle-area-plus-perimeter.tex` and `right-triangle-area-plus-perimeter.pdf`.
- `verify/`: `README.md` there lists each command, what it checks and how long it takes.
- `lean/`: the Lean project; `lean/README.md` maps the paper's results to Lean names.

## Reproduce

```
cd paper && latexmk -pdf right-triangle-area-plus-perimeter.tex
cd ../verify
sh check.sh                       # census to 1e15 (about 30 s, needs about 4 GB of memory), recheck, family; ends with ALL CHECKS PASSED
python3 -I mutate.py mutants/census.toml && python3 -I mutate.py mutants/census_c.toml && python3 -I mutate.py mutants/recheck.toml && python3 -I mutate.py mutants/family.toml   # optional, about 7 minutes
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
