# Lean formalisation: the pentagram petal probability

Lean 4.36 with Mathlib. The algebra behind the certificate is formalised: the petal area, the factorisation of the
area ratio, the structure of a slice and the root enclosure the program relies on. Only the standard axioms are
used (`axiom-validation.txt`); there is no `sorry`, no `native_decide` and no new axiom.

| Note | Lean | File |
|---|---|---|
| Chord cross product on the unit circle | `Pentagram.chord_cross` | `LeanProofs/Pentagram/Area.lean` |
| Lemma 2 (petal area): the crossings lie on the chord and the petal has the stated area | `Pentagram.petal_area` | `Area.lean` |
| Ptolemy's identity in sine form | `Pentagram.ptolemy` | `LeanProofs/Pentagram/Reduction.lean` |
| Lemma 3 (factorisation) A₀²/(A₁A₂) = D²q³(q + C) | `Pentagram.ratio_factor` | `Reduction.lean` |
| Lemma 4: q increases strictly on a slice | `Pentagram.q_strictMonoOn` | `Reduction.lean` |
| Lemma 4: the event is the initial interval (0, e*) of the slice | `Pentagram.slice_set` | `Reduction.lean` |
| Lemma 4: e* = arg(1 + q* e^{iπt})/π | `Pentagram.slice_angle` | `Reduction.lean` |
| Root enclosure q* ∈ [q/max(1, F_h), q/min(1, F_l)] used by `certify.cpp` | `Pentagram.root_bracket` | `Reduction.lean` |

Not formalised: the density reduction to the triple integral (1), the analytic error bounds (Lemma 5 and the
trapezoidal bound) and the interval-arithmetic sum itself. Those are checked by the certificate and by the
independent programs in `../verify/`.

## Mutation tests

From `scripts/`: `python3 mutate.py mutants.toml`. Each of the 10 mutants plants one false statement (petal area
without the factor 1/2, q² for q³, q − C for q + C, a wrong Ptolemy identity, the event as the upper part of the
slice, the slice results for t < 2, a wrong root bracket, a chord factor 2) and must fail to compile. All 10 are
rejected and both controls pass (`scripts/mutants.log`).

## Build

```
lake exe cache get   # or symlink .lake/packages from an existing Mathlib v4.36.0 build
lake build
lake env lean CheckClaims.lean   # prints the axioms of every theorem above
```
