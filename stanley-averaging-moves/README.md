# Stanley's averaging procedure on {1, …, n}: the least and the most numbers of moves

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Left: seven chips stacked at site 4 of a number line. An arrow labelled fire points right and one labelled average points back. Right: one chip at each of sites 1 to 7, with bars of heights 0, 1, 3, 6, 3, 1, 0 above them, the number of times each site fires, totalling 14. Beside it a table of the least and most numbers of averaging moves from {1,...,n} for n = 3 to 13: least 1, 2, 2, 2, 3, 4, 4, 4, 5, 6, 6 and most 1, 2, 5, 8, 14, 20, 30, 40, 55, 70, 91"></p>

<p align="center"><b>Replace two numbers of the same parity by two copies of their average until no move is left. From {1, …, n} the longest run is the stabilisation of a single pile of chips, read backwards; the shortest counts distinct values. Both are now exact for every n.</b><br><sub>Richard Stanley, An averaging game on finite multisets of integers, MathOverflow 373175 (2020).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A move on a finite multiset of integers replaces two distinct elements a ≠ b of the same parity by two copies of (a+b)/2; the procedure stops when every value of each parity is the same. Stanley asked for the least and the most numbers of moves from {1, …, n}.

- **Theorem.** The most is (n³ − n)/24 for odd n and (n³ − 4n)/24 for even n; the least is (n − 1)/2 for odd n and 2⌊n/4⌋ for even n.
- **Upper bound.** The variance Σ(x − (n+1)/2)² drops by (a − b)²/2 ≥ 2 at each move, and for even n it cannot reach 0.
- **Attained.** Averaging x − 1 and x + 1 is a chip-firing move at x run backwards (Propp's "reverse chip-firing", 2017). A pile of n chips at the centre (two piles of n/2 for even n) stabilises to one chip on each of 1, …, n with the explicit odometer v = C(m − d + 1, 2), by the least action principle and a convexity argument; reversed, it is a sequence of the maximal length.
- **Lower bound.** The number of distinct values drops by at most 2 per move; for n = 4k a tight sequence would pair off the removed values symmetrically about the two final values, which is impossible by parity.
- **Open.** The two-player game for odd n (first player wins for 3 ≤ n ≤ 15 by computation).

Preprint v1, 30 November 2026, not peer reviewed; open problem solved (Stanley's first question; the game for odd n stays open). Zenodo: [doi:10.5281/zenodo.24698885](https://doi.org/10.5281/zenodo.24698885), identical to this folder at the tag `stanley-averaging-moves-v1`. Hexagon: [2612.02831](https://hexagonmath.org/2612.02831). The whole theorem (both bounds and both constructions, for every n) is formally verified in Lean 4: see [lean/](lean).

AI use: the arguments were found by Claude (Anthropic), which also wrote the programs, the Lean formalisation and the paper. Codex (OpenAI) checked the proof independently, found the integrality hypothesis needed in the least action lemma, wrote the independent programs in `verify/independent/` without reading the author's code, and searched for prior work. The author is responsible for the content.

## Contents

- `paper/`: `averaging.tex`, `averaging.pdf`.
- `verify/` (Python 3.11 or later, standard library only; sympy for one optional symbolic step).
  - `extremes.py`: exact least and most numbers of moves by memoised search over all reachable multisets (n ≤ 15 in seconds).
  - `game.py`: normal-play Grundy values and misère outcomes of Stanley's game (imports `extremes.py`).
  - `verify_constructions.py`: for every n ≤ 300, stabilises the chip pile, checks the odometer against the closed form and the end state against {1, …, n}, replays the reversed firings as legal averaging moves, and replays the minimal sequences.
  - `independent/independent_check.py` (Codex, shares no code): exhaustive search with the theorem's values asserted, both constructions to n = 300, and the odometer algebra in sympy.
  - `run_all.py`: runs everything and compares with the paper (about two minutes; the independent search runs to n = 14 there, and `cd independent && python3 independent_check.py exhaust 16` repeats the paper's n = 16 in a few minutes).
  - `mutants/`: `constructions.toml` (seven planted errors in `verify_constructions.py`) and `independent-exhaust.toml`, `independent-construct.toml` (one each in the independent check), run with `mutate.py`: nine false variants, all rejected. A variant counts as rejected only on a nonzero exit with Python's own `AssertionError` traceback line; a variant that exits 0 is a survivor.
- `lean/`: Lean 4 + Mathlib formalisation of Theorem 2 (`U_isGreatest`, `L_isLeast`); see its README. 16 planted false statements, all rejected.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/constructions.toml
python3 mutants/mutate.py mutants/independent-exhaust.toml
python3 mutants/mutate.py mutants/independent-construct.toml
cd ../paper && latexmk -pdf averaging.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
