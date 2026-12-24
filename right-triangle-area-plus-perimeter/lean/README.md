# Lean formalisation: right triangles with a given area plus perimeter

Module `LeanProofs/RightTriangleAP.lean` (Lean v4.36.0, Mathlib `v4.36.0`). Area plus perimeter V of a right
triangle with legs a, b and hypotenuse c is stated doubled, `a * b + 2 * (a + b + c) = 2 * V`, so that everything
stays in the integers; `RT a b c V` also requires a, b, c > 0. Members of the Theorem 2 family are indexed by `j : ℕ` with k = j + 1.

Axioms: `propext`, `Classical.choice`, `Quot.sound` or a subset (`axiom-validation.txt`).

| Paper (`paper/right-triangle-area-plus-perimeter.tex`) | Lean |
|---|---|
| Section 2: area = rs, and the semiperimeter and inradius of the triangle of shape (m, n) at scale g | `RightTriangleAP.area_eq_rs`, `RightTriangleAP.shape` |
| Proposition 1 (the collision identity; that both are triangles is formalised for the Theorem 2 family) | `RightTriangleAP.collision` |
| Theorem 2: for each k, p·(3k, 4k, 5k) and g·(m² − 1, 2m, m² + 1) are integer right triangles with value A_k and different hypotenuses | `RightTriangleAPFamily.two_triangles` |
| Theorem 2: A_k strictly increasing | `RightTriangleAPFamily.A_strictMono` |
| Theorem 2: A_k < 7776(k + 1)¹⁰, and the step used for the count | `RightTriangleAPFamily.A_lt`, `RightTriangleAPFamily.count_step` |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (eleven false variants, each must be
rejected; the unmutated file must compile).

Not formalised: Theorem 1 (the density theorem, Sections 4 to 6), which rests on the Weil bounds and the
multiplicative large sieve, none of them in Mathlib; the census and the exact counts R(A_k) = 2 for k ≤ 5
(`verify/`).
