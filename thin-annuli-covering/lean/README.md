# Lean proof

Lean 4 v4.36.0 with Mathlib v4.36.0. The files are `LeanProofs/ThinRings/Cover.lean`, `Annuli.lean` and `Report.lean`.

| Paper | Lean |
|---|---|
| Section 2: the segment system Σ_b | `ThinRings.OnHoriz`, `ThinRings.OnVert`, `ThinRings.OnSystem` |
| Facts (F1), (F2), (F3) | `width_mono`, `g_sub_le`, `f_g` |
| Theorem 3: every point is at distance exactly 1 from Σ_b, for 0 ≤ b ≤ 1/2 | `ThinRings.covers` |
| From segments to annuli: the sampled centres cover the plane by annuli of radii 1 − ε, 1 | `ThinRings.annuli_cover` |
| Every centre lies in F + λℤ(X, 1) + λℤ(0, 4) for an explicit finite set F; the bound on \|F\| | `centres_periodic`, `card_F_le` |
| The inequality \|F\| · area(annulus) / (4Xλ²) ≤ 2π(1 + b)/X + 4πε/(Xλ) | `density_bound` |
| The value at b = 1/22 and the comparison with π√(51√17 − 107)/16 | `value_at_b`, `beats_conjecture` |
| At b = 1/22 and each fixed 0 < ε ≤ 1: the covering, the density inequality with the closed form, and the comparison | `ThinRings.headline` |

Not formalised: the definition of density, the fact that a family of distinct centres contained in F + Λ has density at most
\|F\| · area(annulus) / covol(Λ), the covolume 4Xλ², the passage to ε → 0, and Theorem 2 (the lower bound).

The proof follows the paper. Fact (F1) is proved through the identity (f(t) + g(t))² = 1 + 2w + 2√(w(2 + w)) with
w = t(1 − t), in place of a concavity argument.

## Packaging

The lakefile, manifest, `NOTICE`, `LICENSES/` and `PaperLib/` are those of the shared Lean project the files were
developed in. The thin rings files import only Mathlib: `TauCeti`, `PaperLib` and the `DelicateCompute` library are not
used by them (the default target is `LeanProofs`), and the `NOTICE` paragraphs about other folders do not apply here.

## Check

```
lake exe cache get
lake build
lake env lean CheckClaims.lean
```

`CheckClaims.lean` prints the axioms of the eight named theorems (`covers` through `headline`; the facts (F1)–(F3) are
lemmas used by `covers`). Each depends only on `propext`, `Classical.choice` and `Quot.sound`; the recorded output is
`axiom-validation.txt`, and the isolated build log is `build-validation.log`. `scripts/mutants.toml` plants 12 false
variants (wider columns, shorter or displaced segments, a lower leading constant, a wrong closed form, a horizontal
segment missing from the period, too few sample points, a wrong scale factor, a narrower annulus, a wrong lattice vector); run `cd scripts && python3 mutate.py mutants.toml` (Python 3.11 or later). A
rejection requires exit code 1 and an error in the mutated file. The variant named "half as many samples on horizontal
segments" halves the number of intervals before rounding up. All 12 were rejected; the run is recorded in
`scripts/mutation-run.txt`.
