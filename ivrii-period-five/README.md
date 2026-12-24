# No five-reflective complex analytic planar billiards, and Ivrii's conjecture for period five

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="680" alt="Seven five-periodic billiard orbits in the ellipse x^2/4 + y^2 = 1, one in copper and six in grey, all tangent to the same confocal caustic, which shows as their envelope. In an ellipse the five-periodic orbits come in finitely many one-parameter families, a set of measure zero; Ivrii's conjecture says no table can do better."></p>

<p align="center"><b>Glutsyuk's Conjecture A for period five: no five-reflective complex analytic planar billiard. Hence Ivrii's conjecture for period five on every planar table bounded by finitely many analytic arcs, and, with Fierobe's smooth-to-analytic reduction, by finitely many smooth arcs.</b><br><sub>Ivrii's conjecture (open in general) · open case solved for period five · proofs by hand, not formalised</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Ivrii's conjecture says that in a billiard with smooth boundary, in dimension at least two, the periodic orbits form
a set of measure zero. In the plane it was known for periods 3 (Rychlik; Stojanov, Wojtkowski, Vorobets) and 4 (Glutsyuk and
Kudryashov), for every period when the boundary is a single analytic, regular, convex curve (Vasil'ev 1984) or is piecewise smooth
and concave, polyhedra included (Vasil'ev 1986). For curves of degree at least 2, Weinreich proved it for every period in
domains bounded by a generic real algebraic curve, and showed that the complex Fermat hyperbola billiard and the generic
complex algebraic billiard are not reflective in his sense, which is more restrictive than Glutsyuk's. Gutkin's 2006 announcement of the full planar
conjecture contained a mistake, as he reported in 2012.
For general boundaries made of several analytic arcs, with corners, it was open; Glutsyuk calls this its principal case. Glutsyuk reduced the piecewise-analytic case to complex billiards and conjectured that for odd $`k`$
there is no $`k`$-reflective complex analytic planar billiard (Conjecture A). He proved it for $`k=3`$, and for every
odd $`k`$ when all mirrors are algebraic and avoid the isotropic points at infinity, which excludes every circle. He has
also announced, for every k ≥ 3 (odd or even), that there is no k-reflective billiard whose mirrors all lie on one
irreducible algebraic curve that is smooth or satisfies mild conditions on its singularities or tangential
correspondence, such as one circle.

This paper proves:

1. No five complex analytic mirrors of which at least two are algebraic form a 5-reflective billiard, with no
   condition at the isotropic points. In particular no complex algebraic planar billiard is 5-reflective.
2. No complex analytic planar billiard is 5-reflective: Conjecture A holds for $`k=5`$.
3. Consequently, in every planar billiard whose boundary is a finite union of real-analytic arcs, corners and
   non-convex tables included, the 5-periodic orbits have measure zero.
4. With Fierobe's theorem that a smooth billiard with positive measure of $`k`$-periodic orbits forces an analytic one
   with an open set of them (thesis, ENS de Lyon 2021, Theorem 3.40), the same holds for boundaries made of finitely
   many $`C^\infty`$ arcs. This step uses Fierobe's theorem without reproving it, for a positive-measure set of
   periodic pairs that need not be a product, the form stated in his introduction and given by his proof.

The algebraic case degenerates one edge of an orbit to an isotropic line. The other three vertices then escape to an
isotropic point; when the escapes are bounded they do so at rates $`u`$, $`v/(1+u)`$, $`v`$ with $`0<u\le v`$ (unbounded
escapes are handled separately), and comparing two such degenerations forces $`u^2=u+1`$, which has
no rational root. For transcendental mirrors the proof first places a hypothetical 5-reflective billiard in an
algebraic family of such billiards (the fourth derivatives of the mirrors are rational in their third jets, through
the fourth derivative of the signed perimeter), then shows with the first variation of the perimeter that each mirror
satisfies an algebraic first-order differential equation, and finally replaces the degree comparison of the
algebraic case by a weight attached to a meromorphic differential.

Preprint v1.1, 13 December 2026 (v1: 13 December 2026); not peer reviewed. Zenodo: [doi:10.5281/zenodo.25166118](https://doi.org/10.5281/zenodo.25166118) (v1: [doi:10.5281/zenodo.25164791](https://doi.org/10.5281/zenodo.25164791)); tag `ivrii-period-five-v1.1`. Hexagon: [2612.01865](https://hexagonmath.org/2612.01865).
Version 1.1, after a second referee review: credits Glutsyuk's single-curve announcement and Vasil'ev's 1986 concave case, qualifies Weinreich's results, states the form of Fierobe's theorem used, corrects Figure 2 and clarifies Section 7's scope; theorem statements and proof strategies unchanged; several hypotheses and proof details clarified. The proofs rely on results of Glutsyuk (J. Dyn. Control Syst. 2014;
J. Geom. Anal. 2017), which are used as stated and not reproved. Nothing here is formalised in Lean: the analytic
geometry the proofs need (maximal normalisations, Puiseux expansions, proper mapping theorems) is not available in
Lean's library. The proofs were found by Codex (OpenAI) in two rounds of attempts directed by the author. Each was
checked independently by Claude (Anthropic), which re-derived the steps, and by separate Codex sessions with no access
to the proving session, one of which tested selected identities and examples from the general lemmas against the known 4-reflective
billiards; the continuation, deformation and specialisation arguments were checked by reading, not by computation. Claude did
the literature search and wrote the exposition, figures and verification code. The author is responsible for the
content.

## Contents

- `paper/ivrii-period-five.tex`, `.pdf`: the paper (18 pages), with figures in `paper/figs/`.
- `verify/poncelet.py`: Figure 1, and `verify/visual.py`: the header picture; five-periodic orbits in an ellipse; asserts closure and the full vector reflection law to $`10^{-12}`$ on the
  unrounded orbits, and the common caustic.
- `verify/round1_checks.py`, `verify/round1_cold_check.py`: symbolic checks of the algebraic case (Puiseux
  asymptotics, the balancing cases at the middle vertex, the cycle $`u^2=u+1`$, the polynomial and $`xy=k`$ cases).
- `verify/round2_checks.py`, `verify/round2_cold_check.py`: symbolic checks of the analytic case (quartic
  Vandermonde, fourth-derivative coefficients, the pencil polynomial of Section 7.6, the weight under pull-back).
- `verify/round2_pentagon_search.py`: closed pentagons whose formal mirror jets satisfy the perimeter constraints to
  fourth order; the fifth- and sixth-order obstructions have no common root in every case tested.
- `verify/reproduce.sh`: reruns every check and stops at the first failure; the six `round*.py` outputs are compared
  with their saved `.out` files, and `poncelet.py` and `visual.py` assert their own checks.
- `verify/round2_four_reflective_test.py`: identities and examples from the general lemmas of Section 7 run on a genuine 4-reflective billiard with
  transcendental mirrors, showing where the period-five hypotheses enter.

The finite computations illustrate and test the argument; none of them is part of a proof.

## Reproduce

```sh
verify/reproduce.sh
cd paper && latexmk -pdf ivrii-period-five.tex
```

Python 3 with SymPy 1.14. Each script runs in under ten seconds. Some assert their conclusions; others print them, and `reproduce.sh` compares
the six `round*.py` outputs with the saved `.out` files and exits non-zero at the first mismatch or failed assertion. It also regenerates
Figure 1 and the header picture.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS) and the code under the [MIT licence](../LICENSE-CODE).
