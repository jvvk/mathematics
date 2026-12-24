# Lean formalisation: integers that are a square plus a cube in exactly k ways

Module `LeanProofs/SquarePlusCube.lean` (Lean v4.36.0, Mathlib `v4.36.0`). `r N` counts the representations
N = x² + y³ with x, y ≥ 1; E is Y² = X³ + 2 with P = (−1, 1), X(nP) = A_n / D_n², and 𝒜 = {m ≥ 1 : X(mP) < 0}.

Axioms: `propext`, `Classical.choice`, `Quot.sound` (`axiom-validation.txt`). No `sorry`.

## Cited inputs, taken as hypotheses

| Prop | Paper | Source |
|---|---|---|
| `MordellWeil` | Lemma 2: E(ℚ) = ℤP | Cremona 1728a1; rank and generator certified by `verify/certificate.gp` |
| `StrongDiv` | Lemma 3: gcd(D_m, D_n) = D_gcd(m,n) | Silverman, AEC, Prop. VII.2.2 |
| `Growth` | Lemma 4: D_g < D_m for m ∈ 𝒜, g ∣ m, g < m | height bounds with certified constants |
| `MiddleThird` | Theorem 3, first part: m ∈ 𝒜 iff {mθ} ∈ (1/3, 2/3) for an irrational θ | the paper's Lemma 5 (elliptic logarithm) |
| `Vinogradov` | {pθ} over primes p meets every open subinterval of [0, 1) infinitely often | Vinogradov 1954 |
| `Siegel` | finitely many integer points on Y² = X³ + k, k ≠ 0 | Siegel 1929 |

## Results

| Paper | Lean | Uses |
|---|---|---|
| Lemma 1: representations of 2d⁶ and points | `rep_point`, `ofRep`, `mem_reps` | none |
| Denominator facts | `den_of_weierstrass`, `den_eq_one_of_sq`, `no_two_torsion`, `D_pos`, `A_dvd_iff` | `A_dvd_iff`: `StrongDiv`, `Growth` |
| The bound X³ ≥ −2 behind Lemma 4 | `X_cube_ge` | none |
| Theorem 2: r(2d⁶) = #{m ∈ 𝒜 : D_m ∣ d}, and the closed form | `count_formula`, `formula` | `MordellWeil`; `formula` also `StrongDiv`, `Growth` |
| Theorem 3, second part: r(2 D(3^(k−1) p)⁶) = k for infinitely many primes p | `arc` (with `pattern`, `divisors_count`) | the first four and `Vinogradov` |
| Theorem 1, k = 0 | `main_zero` | none |
| Theorem 1: for every k, infinitely many N with r(N) = k | `main` (with `D_fibre_finite`) | all six |

`arc` starts from u₀ = 1/(2·3^c) instead of the paper's ternary-digit choice; the conclusion is the same.

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (12 false variants, each must be rejected;
the unmutated file must compile).
