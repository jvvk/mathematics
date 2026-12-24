# Matching a richer stack lowers the risk of going out first: the all-in conjecture of Angel and Holmes

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The plane of x/y from 0 to 1 against the third stack z/y on a log scale, split into three bands: z/y at most 2^-14 and z/y at least 32 proved analytically, and the middle band covered by an exact certificate of 70,373 cells; beside it the conjecture that raising x to y lowers player 1's chance of going out first"></p>

<p align="center"><b>Three players bet all-in in random pairs. Raising your stack to match a richer opponent's always lowers your chance of being the first one out, although more money in general does not. Small and large third stacks are handled by an immortal-opponent game; the middle band by an exact cell certificate, re-verified by an independent program.</b><br><sub>He and Holmes, All In: Give me your money!, arXiv:2410.15329, Conjecture 9 (due to Angel and Holmes).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Three players hold capital $`x, y, z > 0`$. At each step two of them, chosen uniformly at random, bet the poorer one's whole stack on a fair coin, so the poorer of the pair is eliminated or doubles. Let $`f(x,y,z)`$ be the probability that the first player is the first eliminated. Angel and Holmes conjectured that $`f(x,y,z) > f(y,y,z)`$ whenever $`x < y`$, although $`f`$ is not monotone in $`x`$; He and Holmes's computer-assisted method proved a related ordering and became too slow for this one.

This note proves the conjecture. Normalise $`y = 1`$ and write $`D(x,z) = f(x,1,z) - f(1,1,z)`$.

- $`z \ge 32`$: `D ≥ 1/56`, by coupling with two stacks playing an immortal opponent, whose first-elimination probability $`p`$ is monotone with a jump `p(1-) - p(1) ≥ 5/84` at equal stacks.
- $`z \le 2^{-14}`$: `D ≥ 1/193536`, by an exact 12-round coupling with a boundary process for a tiny third stack.
- $`2^{-14} < z < 32`$: an exact certificate partitions the rectangle into 70,373 relatively open convex cells (polygons, segments, points); on each, a truncated recursion with sign-decided comparisons and the proved tail bound `2/3` gives $`D > 0`$. The smallest certified margin is `1/20155392`.

Preprint v1, 30 November 2026, not peer reviewed; open problem solved (computer-assisted). Zenodo: [doi:10.5281/zenodo.24681382](https://doi.org/10.5281/zenodo.24681382), identical to this folder at the tag `all-in-matching-stacks-v1`. Hexagon: [2612.03815](https://hexagonmath.org/2612.03815). There is no Lean formalisation.

AI use: the analytic parts (small and large $`z`$) were found by Codex (OpenAI) and checked line by line by Claude (Anthropic). The certificate, its algorithm and code (`verify/certificate/`) were written by Claude. Codex wrote the independent checker (`verify/independent/`), which shares no code with the certificate, and searched for prior work. The author is responsible for the content.

## Contents

- `paper/`: `allin.tex`, `allin.pdf`, the figure `cells.png` and `make_fig.py`, which draws it from the certificate log.
- `verify/` (Python 3.11 or later, standard library only, and a C++17 compiler). Each check exits nonzero on failure.
  - `faces.txt.gz`: the certificate, one line per cell (`dim;vertices;depth;margin`).
  - `certificate/` (Claude): `cert.py` (exact Python evaluator and exact face splitting), `fastcert.cpp` (the same evaluator in exact integer arithmetic, with size guards), `drive_clean.py` (the worklist that builds the certificate).
  - `check_certificate.py`: rebuilds the certificate from scratch (stopping at the first failed cell, or once the splits exceed the number of logged cells), requires a log identical to `faces.txt.gz`, and re-evaluates 300 random cells with the Python evaluator.
  - `independent/` (Codex): `verify_cover.py` (the cells partition the open rectangle exactly: polygon areas and boundary cancellation, every internal edge interval and vertex covered once), `verify_margins.cpp` (every margin recomputed by its own evaluator), `test_cover_failures.py` (corrupted logs are rejected).
  - `run_all.py`: runs everything; `mutants/claims.toml` (four wrong game rules or bounds in the evaluator) and `mutants/independent.toml` (two false cover claims) with `mutate.py`: six false variants, all rejected.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
python3 mutants/mutate.py mutants/independent.toml
cd ../paper && latexmk -pdf allin.tex
```

`run_all.py` takes about four minutes on one core; the evaluator mutation suite about ten minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
