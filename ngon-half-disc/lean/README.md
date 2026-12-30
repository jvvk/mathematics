# Lean 4 formalisation: random inscribed polygons covering half the disc

Lean 4 v4.36.0 with Mathlib (revision pinned in `lake-manifest.json`). Standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`) for all 522 declarations audited in `LeanProofs/NgonHalfDisc/Main.lean`; no `sorry`,
no `native_decide`. The formalisation was written by OpenAI's Codex in two rounds; `LeanProofs/NgonHalfDisc/STATUS.md`
is its account of the proofs.

`Model.lean` defines the model from the question: `n` independent uniform angles on `[0, 2π)`, the polygon through the
points in angular order from a fixed label, its area by the shoelace formula, and `p n` as the probability that the
area exceeds `π/2`.

| Paper | Lean (namespace `Ngon`) |
|---|---|
| p<sub>1</sub> = p<sub>2</sub> = p<sub>3</sub> = 0 | `p_one`, `p_two`, `p_three` (`Model.lean`) |
| Theorem 1, the finite integral | `finite_integral` (`Integral.lean`) |
| Semicircle probability n/2<sup>n−1</sup> | `semicircle_probability` (`Contract.lean`) |
| Theorem 2, q<sub>n</sub> = n 2<sup>−m</sup> E R<sup>m</sup> | `largest_gap` (`Identity.lean`) |
| Theorem 2, the bound for n ≥ 26 | `uniform_bound`, `five_nines` (`Uniform.lean`) |
| Theorem 3, both limits | `asymptotic`, `second_order` (`Limit.lean`) |
| Equation (2), expansion through m<sup>−3</sup>, one constant for all n ≥ 4 | `third_order` (`Third.lean`) |
| An expansion in powers of 1/m to every order | `every_order` (`AllOrders.lean`) |
| 0.12623 < p<sub>4</sub> < 0.12667 | `Quad.p4_interval` (`Numeric.lean`) |
| 0.126493723960228 < p<sub>4</sub> < 0.126493723960231 | `Quad.p4_tight` (`Precision.lean`) |
| Rational intervals for 5 ≤ n ≤ 25 | `p5_interval` … `p25_interval` (`Table.lean`) |
| Arithmetic margins of the table certificate | `Envelope.margins` (`Margins.lean`) |

Not in Lean: the 48 digits of p<sub>4</sub> and the six-place table of the paper. Those are certified computations in
`../verify/certificates/`. `Cauchy.lean` proves the coarser remainder bound 2<sup>1−N</sup>, enough for
`Quad.p4_tight`; the paper's 48 digits use the sharper bound 2(2L)<sup>N+1</sup>/(1−2L), checked in ball arithmetic.
`Envelope.margins` proves the numerical margins of the floating-point error budget, not the floating-point model.

## Build and check

```
lake exe cache get        # prebuilt Mathlib
lake build
lake env lean CheckClaims.lean                   # 522 declarations, standard axioms only
cd scripts && python3 mutate.py mutants.toml     # 14 stronger, false variants, each rejected
```

`axiom-validation.txt` and `build-validation.log` are the outputs of the release build, `scripts/mutation-run.txt` is
the record of the mutation run, and `SOURCE-SNAPSHOT.json` records the source revision.
