# Lean formalisation

Lean 4 with Mathlib (toolchain and Mathlib revision in `lean-toolchain` and `lake-manifest.json`). Proved here,
on the literal definition of an arrow pattern: Theorem 1.1 in the form of the cubic (1), and Theorem 1.2 as the
refined identity and the equivalence (not the bivariate generating function). `θ⁻¹` is computed from the one-line notation by cutting
at left-to-right maxima, and the avoiders are the permutations of `{0, …, n-1}` with no occurrence. Values are
0-based here, so the paper's fixed point `m` is `M = m - 1`. Every theorem below depends only on the standard
axioms `propext`, `Classical.choice` and `Quot.sound` (`axiom-validation.txt`).

This formalisation is ours and independent of the Omega Institute's Lean proofs of the same two statements
(the-omega-institute/trureturing, pull requests #11203 and #9968).

## Theorem 1.1: the class avoiding (32; 1→3)

| Paper | Lean (`LeanProofs/Arrow32/`) |
|---|---|
| Definition of containment, `S_n(32;1→3)` | `Contains`, `avoiders` (`Perm.lean`) |
| Lemmas 3.1 and 3.2 (Lemma 2.1 is not stated separately; its content is built into this argument): inserting a new minimum creates an occurrence iff there was one already or the gap is not one of the three valid kinds | `cont_ins` (`Insert.lean`) |
| Lemma 3.3: the valid gaps carry one step of the walk on labels | `sum_valid` (`Label.lean`) |
| Lemma 4.1: a walk splits at the moves that touch the bottom letter | `walks_append` (`Walks.lean`) |
| `a_{n+1}` = number of walks of `n` moves from the stack `C` | `card_avoiders_succ` (`Count.lean`) |
| The walk series satisfies the cubic (1) | `cubic_Z_nil` (`Series.lean`) |
| **Theorem 1.1**: `F = Σ a_n x^n` satisfies `x³F³ + (1-x)(1-2x)F² - (2-3x)F + 1 = 0` | `cubic_avoiders` (`Count.lean`) |

The parametrisation `F = 1 + t - t³`, the double sum (2) and the asymptotics are checked in exact arithmetic and
numerically by `../verify/`, not in Lean. The cubic with `a_0 = a_1 = 1` determines every coefficient.

## Theorem 1.2: the refined equivalence of (12; 3→3) and (23; 1→1)

| Paper | Lean (`LeanProofs/ArrowCompanion/`) |
|---|---|
| Fixed points of `θ⁻¹`: `C(j,f) d_{j-f}` permutations of `j` letters have `f` of them | `card_fix` (`Fix.lean`) |
| The two families used to count each class | `card_BQ` (`ClassB.lean`), `sum_AQ` (`CountA.lean`) |
| Zhou–Yu Theorem 3.1, proved rather than assumed | `card_av12` (`CountA.lean`) |
| Zhou–Yu Theorem 5.5, proved rather than assumed | `card_av23` (`CountB.lean`) |
| The two closed forms agree | `A_eq_B` (`Identity.lean`) |
| **Theorem 1.2**, refined: largest fixed point `M` of `(12;3→3)` pairs with smallest fixed point `n-1-M` of `(23;1→1)` | `refined` (`Main.lean`) |
| `\|S_n(12;3→3)\| = \|S_n(23;1→1)\|` | `arrow_wilf` (`Main.lean`) |

The Lean route to Theorem 1.2 goes through Zhou and Yu's two formulas and a closed-form identity; the paper's
route is the bivariate generating function. Both reach the same refined count.

## Build and check

```
lake exe cache get && lake build && lake env lean CheckClaims.lean
```

`CheckClaims.lean` runs `#check` and `#print axioms` on every theorem above. `build-validation.log` and
`axiom-validation.txt` record the isolated build of this folder. `SOURCE-SNAPSHOT.json` gives the source commit
and a hash of the listed source and configuration files.

## Mutants

`scripts/arrow32.toml` (7 planted wrong statements for Theorem 1.1) and `scripts/arrowcompanion.toml` (8 for
Theorem 1.2), run with `cd scripts && python3 mutate.py <suite>.toml`. Each mutant must make the build fail with
a Lean error; the runner first checks that the unmutated build passes, and counts a timeout or crash as
inconclusive, not as a rejection. Both suites ran against these sources in lean-proofs before release: 7/7
rejected (commit `e3ee313`) and 8/8 rejected (commit `1c137e0`). The `example` in `Arrow32/Perm.lean`
(`4167253`) is a further worked example of `θ⁻¹`, not the paper's (`2537164`).
