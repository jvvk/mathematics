# The P-positions of two-heap ALBUS

<!-- visual:start -->
<p align="center"><b>Two-heap ALBUS is solved: the P-positions are {k, k}, {k, 2k}, {2k, 3k} and {3k, 5k}, with k restricted by the exponents of 2, 3 and 5.</b><br><sub>Nowakowski, Unsolved problems in combinatorial games (Games of No Chance 6, 2025), A19 · {1,1}, {1,2}, {2,3}, {3,5}, {4,4}, {4,8}, … · every heap size is the larger heap of exactly one P-position</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

ALBUS, a game of Larsson and Nowakowski, is Nim in which a player may not remove a number of counters equal to the
size of any current heap. Nowakowski's list of unsolved problems in combinatorial games (Games of No Chance 6, 2025,
problem A19) says that "two heaps is still unsolved". Mullen and Nowakowski (Integers 20, 2020), who call the game
JENNIFER, report that several people at Games-at-Dal 2014 claimed a two-heap solution, "but no one has
written it down".

- **Theorem.** Write s(n) for the total exponent of 2, 3 and 5 in n. The P-positions of two-heap ALBUS are {k, k} and
  {k, 2k} with s(k) even, and {2k, 3k} and {3k, 5k} with k odd and the exponents of 3 and 5 in k both even.
- **Partners.** For every n, the heaps that pair with n in a P-position are {u} or {u, u + n} for some u ≤ n. A move
  between two P-positions would remove exactly the other heap, which is illegal; a short case analysis on the
  exponents of 2, 3 and 5 gives a move into a P-position from everywhere else.
- **Corollary.** Every heap size n is the larger heap of exactly one P-position.

Preprint v1, 24 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25602647](https://doi.org/10.5281/zenodo.25602647), identical to this folder at tag `albus-two-heaps-v1`. Hexagon: [2612.07220](https://hexagonmath.org/2612.07220). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, Lemmas 4, 5, Corollary 3, and Lemma 2 in the form the proofs use | Lean (`lean/`), complete, no hypotheses; axioms standard; 10 mutants rejected |
| P-positions for both heaps ≤ 1000, outcomes computed from the rule | `verify/recheck.py` |
| Lemma 2's five partner sets, and their structure, for n ≤ 100,000 | `verify/recheck.py` |
| Planted errors in the recheck | 8 mutants, all rejected with an assertion failure (`verify/mutants/`) |

## Contents

- `paper/`: `albus-two-heaps.tex` and `albus-two-heaps.pdf`.
- `verify/`: `recheck.py` (Python standard library, about 20 seconds), `mutate.py` and `mutants/` (the suite and its last run).
- `lean/`: the Lean 4 formalisation; see `lean/README.md`.

## Reproduce

```
cd paper && latexmk -pdf albus-two-heaps.tex
cd ../verify && python3 -I recheck.py                      # prints ALL CHECKS PASSED; refuses to run under -O
python3 -I mutate.py mutants/recheck.toml                  # optional, about 3 minutes, Python 3.11 or later
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml               # optional, about 10 minutes
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
