# Lean formalisation: the elementary layer of Catalan's spheres

Lean v4.36.0 with Mathlib. The module `LeanProofs/CatalanSquares` (`Basic.lean`, `Fibre.lean`) proves the
elementary facts the paper uses; `Main.lean` lists them with `#print axioms`. Everything is in the namespace
`CatalanSquares`. `qx`, `qy`, `qz` are the three coordinates of a(i+j+k)ā for a = a₀ + a₁i + a₂j + a₃k.

Axioms: `propext`, `Classical.choice`, `Quot.sound` only, or a subset (`axiom-validation.txt`).

| Paper (`paper/catalan-three-prime-squares.tex`) | Lean |
|---|---|
| Section 1: a sum of three squares of primes above 3 is at least 75, so the claim fails at m = 1, 3 | `seventyfive_le`, `catalan_fails_one`, `catalan_fails_three` |
| Lemma 3.1 and Section 6: X(a) = a(i+j+k)ā has coordinates `qx`, `qy`, `qz`, and x²+y²+z² = 3N(a)² | `quat_coords_eq` (in Mathlib's `ℍ[ℤ]`), `quat_coords_identity` |
| Section 6: a ≡ 1 (mod 30) gives x ≡ y ≡ z ≡ 1 (mod 30) | `coords_mod_thirty` |
| Lemma 3.1: m odd forces x, y, z odd | `odd_of_sum_three_sq` |
| Section 4: 3 ∤ m forces 3 ∤ xyz | `not_three_dvd` |
| Lemma 6.1 (no rational zeros) | `two_sq_ne_three_sq` (3-adic descent), `coords_ne_zero` |
| Proposition 2.2: a number divisible exactly once by a prime ℓ ≡ 3 (mod 4) is not a sum of two squares | `not_sum_two_sq_of_val_one` |
| Lemma 6.5 (injectivity): equal primitive images of two quaternions of the same norm force a′ = ±a | `fibre_injective` |

Build: `lake exe cache get && lake build`, then `lake env lean CheckClaims.lean` prints each statement and its
axioms. Mutation tests: `cd scripts && python3 mutate.py mutants.toml` (12 false variants, each a stronger claim
such as "fails at m = 7" or "76 ≤ p²+q²+r²"; each must be rejected, and the unmutated files must compile).

Not formalised: Propositions 2.1, 3.2 and 4.1 (Proposition 3.2 rests on the Ramanujan bound for weight-two forms,
which is not in Mathlib), the Fourier bounds of Section 6, Poisson summation, the sieve and its constants. The
constants are certified in exact arithmetic in `verify/`.
