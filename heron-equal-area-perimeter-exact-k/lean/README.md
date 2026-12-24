# Lean formalisation: exactly k Heron triangles with the same perimeter and area

Module `LeanProofs/HeronAreaPerimeter.lean` (Lean v4.36.0, Mathlib `v4.36.0`). The cubic 36xyz = (x + y + z)³ is
mapped to E: Y² = X³ − 9X + 9 with G = (−3, 3) and T = (3, −3), and the 3-isogenous curve is
E′: y² = x³ − 189x − 999 with G′ = (−8, 1); `D n` is the square root of the denominator of x(nG′).
`H P A` counts the triangles with integer sides a ≤ b ≤ c, perimeter P and area A.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`axiom-validation.txt`). No `sorry`.

## Cited inputs, taken as hypotheses

Each is a `Prop` in the file, with its source in the docstring. A theorem that uses one has it as an argument.

| Prop | Paper | Source |
|---|---|---|
| `MordellWeil` | Lemma 2: every point is m G + j T for unique m ∈ ℤ, j ∈ {0, 1, 2} | rank and generator certified by `verify/certificate.gp` |
| `PositiveOdd` | Lemma 3: m G + j T lies on the bounded oval iff m is odd | the paper's lemma (Silverman, AEC, Cor. V.2.3.1) |
| `Velu` | Lemma 5: the 3-isogeny E → E′ with kernel ⟨T⟩, its x-map, and G ↦ G′ | Vélu 1971; ψ(G) = ±G′ checked by the certificate |
| `StrongDiv` | Lemma 6: gcd(D_m, D_n) = D_gcd(m,n) | Silverman, AEC, Prop. VII.2.2 |
| `Growth` | Lemma 7: D_d < D_m for odd d ∣ m, d < m | Silverman 1990 height bounds with certified constants |

## Results

| Paper | Lean | Uses |
|---|---|---|
| Lemma 1: the model, its symmetries and torsion | `model`, `toE_cycle`, `toE_swap`, `toE_perm`, `toE_G`, `toE_T`, `onC_flex`, `two_T`, `three_T` | none |
| Lemma 4: scaling | `scale` | none |
| Lemma 5: isogeny algebra and denominators | `velu_identity`, `isog_den`, `den_sq_of_weierstrass` | none |
| D_1 = 1, D_2 | `D_one`, `D_two` | none |
| Least perimeter 12 D_m | `least_perimeter` | `Velu` |
| Bound in Lemma 7 | `x_bound` | `PositiveOdd`, `Velu` |
| Theorem 2(a): H(12λ, 6λ²) = #{m odd : D_m ∣ λ} | `count_formula` | `MordellWeil`, `PositiveOdd`, `Velu` |
| Theorem 2(b): H(12 D_n, 6 D_n²) = τ(n) for odd n | `formula` | all five |
| Corollary 1 (a), (b), (c) | `cor_a`, `cor_b`, `cor_c` | (a) none; (b), (c) all five |
| Theorem 1: for every k ≥ 0, infinitely many (P, A) with H(P, A) = k | `main` | all five |

`count_formula` uses integrality of rational roots in place of Lemma 4 and the gcd part of Lemma 5 (recorded in the
file header). For k = 0 the witnesses in `main` are odd perimeters with area 0; the paper uses odd perimeters too.
Not formalised: the minimality and conductor remarks of Lemma 1 (not used).

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (15 false variants, each must be rejected;
the unmutated file must compile).
