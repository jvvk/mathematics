# Optimal Searcher strategies of quadratic support for two hidden objects among boxes with two search times

[Paper](paper/box-search.pdf) · [GitHub tag box-search-quadratic-support-v3](https://github.com/jvvk/mathematics/tree/box-search-quadratic-support-v3/box-search-quadratic-support)

Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 18 December 2026). Not peer reviewed. Contributed by Vamshi Jandhyala. Hexagon: [2612.04050](https://hexagonmath.org/2612.04050). Zenodo: [doi:10.5281/zenodo.25462259](https://doi.org/10.5281/zenodo.25462259) (all versions; v1 is [25462260](https://doi.org/10.5281/zenodo.25462260); v2 is [25499823](https://doi.org/10.5281/zenodo.25499823); v3 is [25671439](https://doi.org/10.5281/zenodo.25671439)).

**Version 3.** The remark on Yuster's perfect sequence covering arrays now allows repeated rows (a repeated order takes the summed weight), and the four asserting checks refuse to run under `python -O`; theorems, proofs and the checked statements are unchanged.

**Version 2.** The footrule identity behind Theorem 2 is due to Wang, Xiao and Xu (Ann. Statist. 46, 2018, Theorem 4); v1 presented it as new. v2 credits them and keeps the functional-equation proof as a short alternative, adds constructions with 440 orders for m = 10 and 312 orders for m = 12 (Proposition 10, found by OpenAI Codex while reviewing v1 and a draft of v2; v1 listed m = 10 as open), notes that Lidbetter's strategy combined with Yuster's perfect sequence covering arrays already gave an explicit O(n³ (log n)^2.81) strategy for k = 2, corrects the list of m covered by Theorem 1 only (4, 7, 13, 16, not 8 and 9), weakens a hypothesis of Lemma 4 to what the proof of Theorem 1 provides, and makes every check script exit nonzero on failure.

<!-- visual:start -->
| m boxes of each time | Labelling of the boxes | Orders mixed |
|:---|:---|:---|
| m a prime power | one random affine map of the field with m elements, both classes; identity or reversed coupling | at most 6m(m − 1) |
| 2m + 1 prime | independent multiplier maps folded modulo 2m + 1, one per class | at most n² = 4m² |
| m = 10 | rotations of two rank vectors, weights 2/3 and 1/3 | 440 |
| m = 12 | rotations of one rank vector | 312 |
| m = 22, 24, 28, … | not covered by these constructions | |

For comparison: Lidbetter's optimal strategy mixes C(n,2)(n − 2)! orders, and replacing its random order of the unopened boxes by Yuster's perfect sequence covering arrays of strength 3 gives O(n³ (log n)^2.81).

All these strategies are explicit, their weights are rational functions of the two times, and both theorems are verified in Lean 4.
<!-- visual:end -->

## Result

In Lidbetter's box search game a Hider places k objects in k of n boxes, and a Searcher opens the boxes one at a time, box i taking time t_i, and pays the total time until every object is found. Lidbetter (2013) found the value of the game, T − e_{k+1}/e_k, and an optimal Searcher who mixes C(n,k)(n − k)! orders. In his 2025 review he asked for an optimal Searcher strategy in closed form that uses only O(n^k) orders.

This note answers the question for k = 2 when the times take two values a and b, each on m boxes (n = 2m).

**Theorem 1.** If m is a prime power, an explicit mixture of at most 6m(m − 1) orders is an optimal Searcher strategy.

**Theorem 2.** If 2m + 1 is prime, an explicit mixture of at most n² orders is an optimal Searcher strategy.

Both proofs reduce optimality to showing that every pair of boxes has the same expected cost, T − e₃/e₂. Pairs of boxes with equal times are handled by mixing four words of P's and Q's whose weights λ, μ are found in closed form. Pairs with different times need more. Theorem 1 labels both classes with one random affine map and mixes the identity and reversed couplings of the two labellings with a weight θ. Theorem 2 labels the classes independently by z ↦ ‖vz‖, the distance of vz to 0 modulo 2m + 1. Its key fact is a footrule identity: for a prime ℓ = 2m + 1 and r ≠ 0, ±1, the sum over A = 1, …, m of |A − ‖rA‖| is m(m + 1)/3. This is due to Wang, Xiao and Xu (2018, Theorem 4), who show that the square with entries ‖ij‖ has all rows at the same L1-distance; this preprint gives an alternative proof by a functional equation.

**Proposition 10.** For m = 10, the rotations of two rank vectors, drawn with probabilities 2/3 and 1/3, give an optimal strategy with 440 orders; for m = 12 the rotations of one rank vector give one with 312 orders.

## Contents and scope

- [Paper source](paper/box-search.tex) and [nine-page PDF](paper/box-search.pdf).
- [lean/](lean): Lean 4 formalisation of both theorems, from the definition of the game and Lidbetter's criterion to `Lidbetter.AGL.optimal` and `Lidbetter.Fold.optimal`, with 20 mutation tests ([lean/README.md](lean/README.md) maps the paper to the Lean names).
- [verify/recheck_independent.py](verify/recheck_independent.py): an end-to-end checker that shares no code with the others. It builds every order of both strategies from the definitions and checks, in exact rational arithmetic, that every pair of boxes has expected cost T − e₃/e₂ (Theorem 1 for m = 2, 3, 4, 5, 7, 8, 9, 11; Theorem 2 for m = 2, 3, 5, 6, 8, 9, 11, 14; five time ratios each). Four negative controls (no reversed coupling, a wrong θ, a shifted λ, the modulus 9) must fail ([log](verify/recheck_independent.log)).
- [verify/verify_writeup.py](verify/verify_writeup.py): checks the displayed formulas for V, λ, μ, the word table and the footrule identity (every prime from 5 to 397, and its failure for every odd composite from 9 to 399) ([log](verify/verify_writeup.log)).
- [verify/verify_agl_writeup.py](verify/verify_agl_writeup.py) with [construct_agl.py](verify/construct_agl.py): checks the hand values of Lemma 6 column by column and the six-column strategy of Theorem 1 end to end, including the printed closed forms of θ ([log](verify/verify_agl_writeup.log)).
- [verify/check_cyclic.py](verify/check_cyclic.py): builds the 440 and 312 orders of Proposition 10 (all distinct) and checks every pair's expected cost in exact arithmetic for five time ratios ([log](verify/check_cyclic.log)). Proposition 10 is not formalised.
- Every script exits nonzero on failure. `verify_writeup.py` checks by assertions, so run it without `python -O`.
- Lean scope: the Lean theorems give a probability distribution on an index set of 6m(m − 1) (or 4m²) elements, each giving an order; they do not prove that different indices give different orders, so the support is at most that size. θ is the defining ratio in Lean; its closed forms are checked by `verify_agl_writeup.py`.
- Scope: k = 2, two search times, equal multiplicities, m a prime power or 2m + 1 prime, and m = 10, 12. For other m (the smallest is m = 22) no explicit O(n²) construction is given here; unequal multiplicities and k ≥ 3 are also not treated.
- Use of AI: the constructions, the proofs, the Lean formalisation, the checking scripts and the text were produced by Claude Opus 5.5 (Anthropic) in Claude Code at the author's direction. Earlier exploratory rounds in November 2026 by Claude Fable (Anthropic) and by OpenAI Codex observed that the affine-group orders are optimal when all times are equal and, with one box of a different time, after mixing two placements of that box; this led to the labelling of Theorem 1. For v2, OpenAI Codex, asked to referee v1, found the prior work of Wang, Xiao and Xu, Pan's theorem and the reduction to Yuster's arrays, corrected the cases covered by one theorem only, and found the m = 10 and m = 12 constructions; Claude checked each finding against the sources and in exact arithmetic and made the revision. No other AI tools were used. The author is responsible for the content.

## Reproduce

From this directory, with Python 3.10 or later (SymPy for verify_writeup.py). Each script takes under a minute.

```sh
(cd verify && python3 recheck_independent.py)    # ends RECHECK PASSED
(cd verify && python3 verify_writeup.py)         # every line OK
(cd verify && python3 verify_agl_writeup.py)     # ends ALL OK
(cd verify && python3 check_cyclic.py)           # ends ALL OK (about a minute)
(cd paper && pdflatex box-search && pdflatex box-search)
```

Lean (Lean 4.36.0 through elan; see [lean/README.md](lean/README.md)):

```sh
cd lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper and prose are [CC BY 4.0](../LICENSE-PAPERS). Code is [MIT licensed](../LICENSE-CODE).
