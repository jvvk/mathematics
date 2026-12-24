# Searching the easy place last: a counterexample to a conjecture on backjumping in search and rescue games

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The five-location tree (0,((1,2),(3,4))) with leaf weights 9/10, 2/5, 2/5, 1/4, 1/4 and Bayesian factors 101/100, 3/2, 3/2"></p>

<p align="center"><b>Five locations, all Bayesian factors above one, and no optimal Searcher strategy ever plays a backjumping search: the easy location is best searched late, and backjumping forces it into the first two visits.</b><br><sub>Brethouwer and Fokkink, Search and Rescue on a Poset, arXiv:2312.06622v2, Conjecture 14 (Brethouwer's thesis, Conjecture 7.14).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In Lidbetter's search and rescue game a Searcher visits locations in some order, every visit must succeed for the mission to continue, and a Hider picks the location to be rescued. Brethouwer and Fokkink studied the version in which the visits succeed or fail in a correlated way described by a tree (a completely reducible distribution), and conjectured that when all Bayesian factors are at least one, some optimal Searcher strategy plays a *backjumping* search with positive probability: at every node, the first two visits below it go to different children.

This note gives a counterexample on five locations: location `0` succeeds with probability `9/10`, independently, and two pairs $`\lbrace 1,2\rbrace`$, $`\lbrace 3,4\rbrace`$ are negatively correlated, with Bayesian factors `3/2`, `3/2` and `101/100`. The value of the game is `57946023/306400000`; the Hider hides at $`0,1,2,3,4`$ in proportion to $`5, 54, 54, 135, 135`$, and against that every best order visits `0` third or fourth, while backjumping at the root forces `0` into the first two visits. So every optimal Searcher strategy gives probability zero to every backjumping order. Requiring backjumping only below the root also fails.

Preprint v1, 29 November 2026, not peer reviewed; open problem solved (a conjecture disproved). Zenodo: [doi:10.5281/zenodo.24657488](https://doi.org/10.5281/zenodo.24657488), identical to this folder at the tag `backjumping-counterexample-v1`. Hexagon: [2612.03525](https://hexagonmath.org/2612.03525).

AI use: the example was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) checked it independently, wrote `codex_check.py`, and supplied the explicit form of the distribution and the remark on the below-root variant. The author is responsible for the content.

## Contents

- `paper/`: `backjumping.tex` and `backjumping.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure.
  - `certificate.py` (Claude): in exact rational arithmetic, the distribution and its 32 atoms, complete reducibility, the uniqueness of the tree, the Bayesian factors, the value, both optimal strategies, Table 1, all 30 rows of the appendix with their backjumping marks, and the Section 5 remark (720 orders).
  - `codex_check.py` (Codex, shares no code with `certificate.py`): an independent exact recomputation that reads the appendix table from the paper's source.
  - `run_all.py`: runs both; `mutants/claims.toml` with `mutate.py`: seven false variants, all rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It formalises Lemma 1 and Theorem 2: the distribution, complete reducibility and the forced tree from Definitions 8 and 9 of the source, the Bayesian factors, both optimal strategies, and the conclusion that every optimal Searcher strategy gives probability zero to every backjumping order (the averaging step is proved in general; the finite tables are checked by the kernel). Standard axioms only, with eight false variants all rejected. `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf backjumping.tex
```

`run_all.py` takes under a second; the Lean build of this project about a minute after the Mathlib cache; the Lean mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
