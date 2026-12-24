# A direct proof of Wilf's identity for permutations without long increasing subsequences

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A history of two coloured walkers beside a wall, its two closed curves of singly occupied sites, and the partner history obtained by swapping colours on one curve"></p>

<p align="center"><b>Two teams of walkers beside a wall: swapping colours along one closed curve pairs off every negative term of Wilf's alternating sum.</b><br><sub>Wilf (1992) asked for a combinatorial proof; Bóna (2022): "none is known to this day".</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`u_k(n)`$ count the permutations of $`[n]`$ with no increasing subsequence longer than $`k`$, and $`y_k(r)`$ the involutions of $`[r]`$ with the same property. Wilf (J. Combin. Theory Ser. A 60, 1992) proved, by determinants of Bessel functions, that for every even $`k`$

```math
\binom{2n}{n}\,u_k(n)=\sum_{r=0}^{2n}(-1)^r\binom{2n}{r}\,y_k(r)\,y_k(2n-r),
```

and asked for a combinatorial proof. Bóna gave one when $`k\ge 2n`$ (and reported a bijection of Smith and Coleman for $`k=2`$); his book *Combinatorics of Permutations* (3rd ed., 2022, Chapter 7) still records the general even case as open.

The paper gives a direct proof for every even $`k=2m`$: one explicit sign-reversing involution on the triples counted by the right side, whose fixed points all have sign $`+1`$ and correspond bijectively to an $`n`$-subset of $`[2n]`$ with a pair of same-shape standard Young tableaux. Each involution becomes a team of $`m`$ walkers beside a wall; with the colours forgotten, the singly occupied sites trace closed curves, and a parity rule (colour plus the number of singles to the left is constant along a curve) forces every wall bounce on one curve to have the same colour. Unfolding the wall turns the fixed points into $`2m`$ non-colliding walkers on a line, and a local swap sorts those. Grabiner (1995) proved the underlying determinant identity for walks with the involution principle; the proof here uses no reflection argument and no involution principle.

Preprint v1, 18 December 2026, not peer reviewed; new proof of a known result, answering Wilf's request for a combinatorial proof. Zenodo: [doi:10.5281/zenodo.25386693](https://doi.org/10.5281/zenodo.25386693), identical to this folder at the tag `wilf-identity-involutions-v1`. Hexagon: [2612.03934](https://hexagonmath.org/2612.03934).

AI use: much of the mathematics was originated by AI systems under the author's direction, and the paper's acknowledgements record which system did what. OpenAI Codex proposed the route (folded walkers, the colour-switch involution, the unfolding and the sorting), checked the written proof and refereed the paper; Claude Opus 5.5 (Anthropic) proved the wall lemma, wrote the independent checks, wrote the paper and the Lean formalisation. The author is responsible for the content.

## Contents

- `paper/`: `wilf.tex` and `wilf.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. `wilf_even_perms` states the identity with $`u_k(n)`$ the number of permutations with no increasing subsequence longer than $`k`$ and $`y_k(r)`$ the number of involutions with no *decreasing* subsequence longer than $`k`$; the one fact quoted, not formalised, is that the two involution counts agree (Bóna 2022, Theorems 7.5, 7.7 and 7.11). Standard axioms only; four mutation suites, 51 mutants, all rejected. `lean/README.md` maps the paper to the Lean names.
- `verify/` (Python 3; every check asserts and exits nonzero on failure):
  - `direct_involution.py` (Codex): runs the involution on every history with $`k\le 8`$, $`n\le 5`$ (2,855,220 histories) and checks involution, sign reversal, positivity and number of fixed points against $`\binom{2n}{n}u_k(n)`$; stored output `exhaustive_results.txt`.
  - `check_codex_involution.py`, `check_unfold.py` (Claude): the same involution run on Claude's own enumeration of histories (`model.py`, `walkers.py` for the targets), and the unfolding checked to be a bijection onto closed walks of $`2m`$ walkers.
  - `model.py` (Claude): the identity itself in the lattice-word model, $`k = 2, 4, 6`$.
  - `cold_check/` (Codex cold check, shares no code with the above): Lemma 1, the tableau encoding, the local swap, the involution, wall lemma, unfolding and sorting rebuilt from the paper alone, plus seeded stress tests; stored outputs `*.out`.

## Reproduce

```
cd verify
python3 model.py
python3 check_codex_involution.py
python3 check_unfold.py
python3 direct_involution.py --k 2 4 6 8 --max-n 5     # several minutes
cd cold_check && for f in independent_counts independent_histories independent_stress independent_wall_rule; do python3 $f.py; done
cd ../../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 run_mutants.py                    # resumable
cd ../../paper && latexmk -pdf wilf.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
