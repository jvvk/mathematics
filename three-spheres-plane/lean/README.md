# Lean formalisation: three spheres and a plane

Lean 4.36 with Mathlib. The first assertion of Theorem 1 is formalised for every middle point and all orthogonally
invariant laws of the two outer offsets. Only the standard axioms are used (`axiom-validation.txt`); there is no
`sorry`, no `native_decide` and no new axiom.

| Note | Lean | File |
|---|---|---|
| Lemma 2 (Thales): (A − b)·(C − b) = 0 when \|b\| = 1 | `ThreeSpheres.thales` | `LeanProofs/ThreeSpheres/Main.lean` |
| Lemma 3: the involution (a, c) ↦ (−Ra, Rc) reverses the sign of h(α)h(γ) | `ThreeSpheres.S_T` | `Main.lean` |
| Theorem 1, first assertion: P(h(α)h(γ) < 0) = P(h(α)h(γ) > 0) for each fixed b | `ThreeSpheres.crossing_eq_missing` | `Main.lean` |

In Lean the two events are stated through the sign product `S b (a, c) = h(α) h(γ)`, a product of 3 × 3
determinants. Two steps of the note are not formalised: that S < 0 and S > 0 are the events "crosses the open
segment" and "misses the closed segment" (one line of the note), and that S = 0 has probability zero for uniform
laws on the spheres (the null-set step).

## Mutation tests

From `scripts/`: `python3 mutate.py mutants.toml`. Each of the 4 mutants plants one false statement (Thales with
\|b\|² = 2, the involution keeping the sign, the missing event including S = 0, the middle point with \|b\|² = 1/2)
and must fail to compile. All 4 are rejected and the control passes (`scripts/mutants.log`).

## Build

```
lake exe cache get   # or symlink .lake/packages from an existing Mathlib v4.36.0 build
lake build
lake env lean CheckClaims.lean   # prints the axioms of every theorem above
```
