# Myopic play is optimal in Feldman's bandit with any number of arms

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Graph of the regret of arm 2 against the weight of arm 3. It is constant, 4/27, while arm 3 weighs less than arm 2, and rises once arm 3 is heavier."></p>

<p align="center"><b>One slot machine differs from all the others and you do not know which: always playing the likeliest winner gives the best chance of reaching any number of wins.</b><br><sub>Proves the conjecture of Nouiehed and Ross, J. Appl. Probab. 55 (2018)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

One of m arms wins with probability a, each of the others with probability b, and there is a prior on which arm is the special one. The
*myopic* strategy always plays an arm that is most likely to win at the next play.

- **Theorem 1 and Corollary 2.** For every m, every prior, all k and n, the myopic strategy maximises the probability of at least k wins in
  n plays. Equivalently, it maximises the expected value of every nondecreasing function of the number of wins.
- **Theorem 6.** Let there be at least two arms, let the special arm pay according to a law F₁ and the others according to F₂, and let φ be a bounded Borel utility
  function. Always playing an arm most likely to be special is optimal for all horizons, priors and initial fortunes if and only if the
  special arm is at least as good as another arm for a single play at every fortune.

Known before: the expected number of wins (Feldman 1962 for two arms; Zaborskis 1976 and Rodman 1978 for many), k = 1 and k = n (Nouiehed
and Ross 2018), and essentially both theorems for two arms (Chen, Lin and Zhang 2024).

The proof is an induction on three properties of the *regret* of an arm, the loss caused by playing it first, computed with weights that are not
divided by their sum. The picture shows the one that
takes the step from two arms to many: the regret of an arm does not depend on the arms ranked below it.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25716181](https://doi.org/10.5281/zenodo.25716181),
identical to this folder at tag `feldman-bandit-myopic-v1`. Hexagon: [2612.10294](https://hexagonmath.org/2612.10294). AI tools contributed substantially to this research; the paper ends with a note that says how.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, Corollary 2 | **formalised in Lean 4 with Mathlib**, standard axioms only, for strategies without extra randomness |
| Theorem 6, both directions | **formalised**, for bounded Borel φ and Borel strategies without extra randomness |
| Existence of a measurable myopic strategy for general payoffs; strategies with extra randomness; arbitrary φ when there are finitely many payoffs | argued in the paper; **not formalised** |
| Numbers in the introduction | recomputed and compared with the text of the paper: the table over all sequences of results, its optimum by dynamic programming, the regrets over all strategies for three plays |
| The three properties of the regret | tested in exact arithmetic on random cases; the proofs do not depend on this |

The author has not had access to the full texts of Rodman (1978) and Nouiehed and Ross (2018), which are described from their abstracts and
from later papers. Zaborskis (1976) was consulted only as machine-read text of the Russian original, and its proof was not checked.

## Contents
- `paper/`: `feldman.tex` and `feldman.pdf`.
- `verify/`: `regret_check.py` tests the three properties for wins and losses, `general_payoffs.py` for payoffs 0, 1, 2 and random
  utilities, and `recheck_table.py` recomputes the numbers in the introduction. `mutants.toml` holds planted errors that they reject.
  `expected.txt` is the output of the commands below.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce
Requirements: Python 3.11 or later and a LaTeX installation. No Python packages are needed.

```
(
set -e -o pipefail   # bash or zsh: stop at the first failure
cd verify
{ python3 -I regret_check.py
  python3 -I recheck_table.py
  python3 -I general_payoffs.py; } | diff - expected.txt
python3 ../lean/scripts/mutate.py mutants.toml
cd ../paper && latexmk -pdf feldman.tex
)
```

This takes less than two minutes. For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
