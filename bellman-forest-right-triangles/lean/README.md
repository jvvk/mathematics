# Lean 4: the three generic lemmas behind every certificate

Lean 4 v4.36.0 with Mathlib (revision pinned in `lake-manifest.json`). One file, `LeanProofs/BellmanRightTriangle.lean`,
namespace `Bellman.RightTriangle`. Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) for the three
theorems below (`axiom-validation.txt`); no `sorry`, no `native_decide`. Written by Anthropic's Claude.

| Paper (Section 3) | Lean |
|---|---|
| The support test: a rotated compact set has a translate inside the open right triangle with legs `a`, `b` exactly when its weighted support sum is below `a b` | `fits_iff` |
| The interpolation step: if `f(u) = A cos u + B sin u` is at least 1 at both ends of an interval shorter than π, it is at least 1 on the interval | `sine_interp` |
| Equation (3), summation by parts: if every prefix sum of the forces has norm at most 1 and the last point is the origin, then the sum of `F_i · x_i` is at most the length of the polygonal path | `mass_le_length` |

`fits_iff` is stated for a general right triangle `tri a b = {x > 0, y > 0, b x + a y < a b}` with the support sum
`Hab a b θ K` over the three side normals weighted by the opposite sides. `mass_le_length` holds in any real inner
product space.

Lean covers these three generic statements only. Not in Lean: the reduction from rectifiable curves to finite tours
and the early and late classification of directions (hand arguments, written out in the paper's Section 3), and every
statement about a particular range of `k` (the interval certificates in `../verify/`, apart from the steps the paper's
Section 4 lists as checked only numerically).

## Check

```
lake exe cache get && lake build
lake env lean CheckClaims.lean           # the three statements and their axioms
cd scripts && python3 mutate.py mutants.toml
```

`scripts/mutants.toml` plants eight stronger, false statements (a non-strict support bound, the threshold halved, a
wrong hypotenuse weight, an interval up to 2π, a strict conclusion, prefix norms up to 2, an endpoint away from the
origin, half the length). All eight are rejected and the untouched file passes (`scripts/mutation-run.txt`). A mutant counts as rejected only
if Lean exits with status 1 and prints an error diagnostic located in the mutated file itself; a timeout, a crash or
any other failure is inconclusive and fails the suite.
