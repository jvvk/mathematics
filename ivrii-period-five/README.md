# No five-reflective complex analytic planar billiards, and Ivrii's conjecture for period five

Ivrii's conjecture says that in a billiard with smooth boundary the periodic orbits form a set of measure
zero. In the plane it was known for periods 3 (Rychlik; Stojanov, Wojtkowski, Vorobets) and 4 (Glutsyuk and
Kudryashov). Glutsyuk reduced the piecewise-analytic case to complex billiards and conjectured that for odd $`k`$
there is no $`k`$-reflective complex analytic planar billiard (Conjecture A). He proved it for $`k=3`$, and for every
odd $`k`$ when all mirrors are algebraic and avoid the isotropic points at infinity, which excludes every circle.

This paper proves:

1. No five complex analytic mirrors of which at least two are algebraic form a 5-reflective billiard, with no
   condition at the isotropic points. In particular no complex algebraic planar billiard is 5-reflective.
2. No complex analytic planar billiard is 5-reflective: Conjecture A holds for $`k=5`$.
3. Consequently, in every planar billiard whose boundary is a finite union of real-analytic arcs, the 5-periodic
   orbits have measure zero.

The algebraic case degenerates one edge of an orbit to an isotropic line. The other three vertices then escape to an
isotropic point at rates $`u`$, $`v/(1+u)`$, $`v`$, and comparing two such degenerations forces $`u^2=u+1`$, which has
no rational root. For transcendental mirrors the proof first places a hypothetical 5-reflective billiard in an
algebraic family of such billiards (the fourth derivatives of the mirrors are rational in their third jets, through
the fourth derivative of the signed perimeter), then shows with the first variation of the perimeter that each mirror
satisfies an algebraic first-order differential equation, and finally replaces the degree comparison of the
algebraic case by a weight attached to a meromorphic differential.

Preprint v1, 13 December 2026; not peer reviewed. The proofs rely on results of Glutsyuk (J. Dyn. Control Syst. 2014;
J. Geom. Anal. 2017), which are used as stated and not reproved. Nothing here is formalised in Lean: the analytic
geometry the proofs need (maximal normalisations, Puiseux expansions, proper mapping theorems) is not available in
Lean's library. The proofs were found by Codex (OpenAI) in two rounds of attempts directed by the author. Each was
checked independently by Claude (Anthropic), which re-derived the steps, and by separate Codex sessions with no access
to the proving session, one of which tested every general lemma against the known 4-reflective billiards. Claude did
the literature search and wrote the exposition, figures and verification code. The author is responsible for the
content.

## Contents

- `paper/ivrii-period-five.tex`, `.pdf`: the paper (15 pages), with figures in `paper/figs/`.
- `verify/poncelet.py`: Figure 1, five-periodic orbits in an ellipse; checks the reflection law, closure and the
  common caustic.
- `verify/round1_checks.py`, `verify/round1_cold_check.py`: symbolic checks of the algebraic case (Puiseux
  asymptotics, the balancing cases at the middle vertex, the cycle $`u^2=u+1`$, the polynomial and $`xy=k`$ cases).
- `verify/round2_checks.py`, `verify/round2_cold_check.py`: symbolic checks of the analytic case (quartic
  Vandermonde, fourth-derivative coefficients, the pencil polynomial of Section 7.6, the weight under pull-back).
- `verify/round2_pentagon_search.py`: closed pentagons whose formal mirror jets satisfy the perimeter constraints to
  fourth order; the fifth- and sixth-order obstructions have no common root in every case tested.
- `verify/round2_four_reflective_test.py`: the general lemmas of Section 7 run on a genuine 4-reflective billiard with
  transcendental mirrors, showing where the period-five hypotheses enter.

The finite computations illustrate and test the argument; none of them is part of a proof.

## Reproduce

```sh
cd verify
python3 -I poncelet.py
for f in round1_checks round1_cold_check round2_checks round2_cold_check round2_pentagon_search round2_four_reflective_test; do
  python3 -I -B $f.py > $f.out; done
cd ../paper && latexmk -pdf ivrii-period-five.tex
```

Python 3 with SymPy 1.14. Each script runs in under ten seconds; the saved `.out` files are the expected output.
