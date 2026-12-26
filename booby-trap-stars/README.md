# The partition strategy is optimal on every star: a booby trap conjecture of Lidbetter and Lin

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A star with arcs 1/4, 1/4, 1/5, 1/5, 1/10: the defender puts the trap at the centre with probability 3/5 or close to the centre on a long arc; the attacker splits the star into three boxes; both hold the payoff to 1/5"></p>

<p align="center"><b>The defender spreads the trap near the centre with density W/(a − y)², which makes every tail of a long arc that starts inside the support pay exactly W (and every other piece of an arc pay at most W). Then every connected set through the centre is no better than a partition of the star into connected pieces, and no such partition beats the attacker's partition strategy.</b><br><sub>Lidbetter and Lin, A booby trap game, arXiv:2412.01688 (Operations Research, 2026), Section 6.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A defender hides one booby trap on a network of total length 1; an attacker chooses a connected subset and gains its length unless the trap is inside it. Lidbetter and Lin solved this game on symmetric stars and stars with three arcs, found the attacker's *partition strategy* optimal in every solved example, and conjectured that it is optimal on every star network, and even on every tree.

This note proves the conjecture for every star. For a star with arcs $`a_{1} \ge \dots \ge a_{n}`$, all shorter than `1/2`, the value is

`W* = max over nonempty sets S of arcs of (n − |S|) / ( Σ_{j ∉ S} 1/a_j + 1/a(S) )`,

the guarantee of the partition strategy, and an explicit defender attains it: the trap goes on arc $`j`$ with probability `(1 − W*/a_j)⁺`, with density `W*/(a_j − y)²` at distance $`y \le a_{j} - W*`$ from the centre, and otherwise at the centre. Under this defender every interval inside an arc pays at most $`W*`$, and every connected set through the centre pays at most the guarantee of a partition of the star into connected pieces; a convexity argument shows that such a partition never beats $`W*`$. Stars with an arc of length at least `1/2` have value `1/4` by Lidbetter and Lin's Lemma 4, attained by the partition strategy. On 22 December 2026 Salim Rostami reported a proof for every tree, which includes the stars treated here, in [The Booby Trap Game on Trees and Beyond](https://arxiv.org/abs/2612.38048); that proof has not been checked here.

Preprint v2, 1 December 2026 (v1: 29 November 2026), not peer reviewed; open problem solved for stars (the star case of a conjecture). Version 2 adds a Lean 4 formalisation of the two guarantees that make up Theorem 1 (the attacker's partition strategy pays $`W*`$; the defender holds every connected set to $`W*`$), without the game itself as a zero-sum game over mixed strategies; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.24718770](https://doi.org/10.5281/zenodo.24718770) (v1: [doi:10.5281/zenodo.24665282](https://doi.org/10.5281/zenodo.24665282)), identical to this folder at the tag `booby-trap-stars-v2`. Hexagon: [2612.04902](https://hexagonmath.org/2612.04902).

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) searched for prior work, checked the proof independently, found a gap in one step and supplied the repair used here, and wrote `independent_check.py` and `boundaries.py`. The author is responsible for the content.

## Contents

- `paper/`: `boobytrap.tex` and `boobytrap.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. For every star whose arcs are all shorter than `1/2`, with $`W* = \max_{S} W(S)`$, it proves that the partition strategy of a maximising $`S`$ pays exactly $`W*`$ whichever box holds the trap, and that the defender's arc masses lie in `[0, 1]` and sum to at most one, the centre taking the remainder (F2), and that under this strategy every interval inside an arc (Lemma 2) and every connected set through the centre ($`(*)`$ and Lemma 3) pays at most $`W*`$. Not formalised: the game itself as a zero-sum game over mixed strategies (payoffs are written through the defender's escape probabilities, which are shown to be the integrals of the density $`W*/(a_{j} - y)^{2}`$), and the case $`a_{1} \ge 1/2`$ (Lidbetter and Lin's Lemma 4, cited). Standard axioms only, eleven false variants all rejected. `lean/README.md` maps the Lean names to the note.
- `verify/` (Python 3.11 or later, standard library only; the mutation runner needs `tomllib`). Each check exits nonzero on failure.
  - `certificate.py` (Claude): for 307 stars (random rational stars with $`n \le 5`$, symmetric stars with $`n \le 8`$, the opening example), computes $`W*`$ and the defender exactly and checks in rational arithmetic that the defender is a probability distribution, Lemma 3 at its minimiser and on a grid, and the attacker's payoff from the density itself for every interval inside an arc and every set through the centre on a rational mesh.
  - `independent_check.py` (Codex, shares no code with `certificate.py`): modes `lemma` (every star with rational arcs of denominator at most 24 and $`n \le 7`$), `grid` (direct density integration, denominators up to 12, $`n \le 5`$) and `edge` (random and boundary stars); `boundaries.py` (Codex): zero-mass boundaries and symmetric stars up to $`n = 100`$.
  - `run_all.py`: runs everything; `mutants/claims.toml` and `mutants/independent.toml` with `mutate.py`: eight false variants, all rejected.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
python3 mutants/mutate.py mutants/independent.toml
cd ../paper && latexmk -pdf boobytrap.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
```

`run_all.py` takes about a minute; the Python mutation suites a few minutes; the Lean build a few minutes after the Mathlib cache (`lean/build-validation.log`; machine-dependent), and its mutation suite about as long.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
