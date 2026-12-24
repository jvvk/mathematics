# Alignment games with two fixed-size choices: the solution for every k

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Optimal inclusion probabilities for weights 10, 6, 6, 6, 5, 5, 3, 1 with k = 2: both players use level probabilities on the six heavy locations, nobody uses the location of weight 3, and the Searcher always searches the location of weight 1"></p>

<p align="center"><b>Two levels s ≤ t decide everything. Above t both players use "level" probabilities, between s and t nobody goes, and below s the Searcher always searches. One saddle point of a convex-concave function produces the two levels.</b><br><sub>Gerum and Lidbetter, Alignment games, arXiv:2509.04509, Section 5.2 (European J. Oper. Res. 335 (2026) 1039–1051).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Locations $`1, \dots , n`$ carry weights $`c_{i} > 0`$. A Hider and a Searcher each choose a set of $`k`$ locations, and the Searcher pays the total weight of the locations in exactly one of the two sets. Gerum and Lidbetter solved this game for $`k = 1`$ and left $`k \ge 2`$ open ("we present here a solution only for k = 1, leaving other cases for future work", Section 5.2, also in the journal version).

This note solves it for every $`k`$. With $`x_{i}`$ and $`y_{i}`$ the probabilities that the Searcher and the Hider use location $`i`$, there are levels $`0 \le s \le t`$ such that the Hider plays `y_i = 1/2 - s/(2c_i)` and the Searcher `x_i = 1/2 - t/(2c_i)` on the locations heavier than $`t`$, the Hider also uses ties at $`t`$, nobody uses the locations strictly between $`s`$ and $`t`$, and the Searcher always searches the locations lighter than $`s`$ (with ties at $`s`$ taking up the remainder). The value is $`\sum c_{i} x_{i} + k t`$. Only inclusion probabilities matter, any vector of them summing to $`k`$ is realisable (pipage rounding), and optimality follows from a complementary-slackness certificate. The levels exist because a convex-concave function $`\Psi (t, s)`$ has a saddle point (Sion's theorem); its one-sided derivatives are exactly the two level conditions. For `k ≥ n/2` both players take complements. The game is a special case of the catcher-evader games of Li, Conitzer and Korzhyk (IJCAI 2016), whose threshold best responses give the certificate and whose algorithm computes equilibria numerically; the explicit two-level solution and the existence of the levels are new here.

Preprint v1, 29 November 2026, not peer reviewed; open problem solved (the case left open in the source). Zenodo: [doi:10.5281/zenodo.24664837](https://doi.org/10.5281/zenodo.24664837), identical to this folder at the tag `alignment-games-k-v1`. Hexagon: [2612.02612](https://hexagonmath.org/2612.02612).

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) searched for prior work, checked the proof independently and wrote `independent_check.py`. The author is responsible for the content.

## Contents

- `paper/`: `alignment.tex` and `alignment.pdf`.
- `verify/`. Each check exits nonzero on failure.
  - `certificate.py` (Claude, Python 3.10 or later, standard library only): for 3000 random weight vectors with $`n \le 11`$, ties included, and every $`1 \le k < n`$ (16,412 instances), solves the level conditions exactly and checks in rational arithmetic that the two best-response guarantees agree; also the worked examples, the tie example $`10, 10, 10, 1`$ and equal weights.
  - `independent_check.py` (Codex, shares no code with `certificate.py`; needs numpy and scipy): its own construction of the levels, every weight vector with entries in $`\lbrace 1, \dots , 5\rbrace`$ and $`n \le 10`$, the Section 6 formulas where they apply (full support; both levels between weights), the source's value for $`k = 1`$, and full payoff-matrix linear programs for $`n \le 7`$.
  - `run_all.py`: runs both; `mutants/claims.toml` with `mutate.py`: eight false variants, all rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. For every $`n`$ and $`k`$ it proves that the levels exist (through Mathlib's Sion theorem) and that the table, with each tie remainder spread equally, is realised by mixed strategies (pipage rounding) that are optimal with value $`\sum c_{i} x_{i} + k t`$, and complementation for `k ≥ n/2`; standard axioms only, eight false variants all rejected. Arbitrary tie allocations, the second value formula and the Section 6 formulas are not formalised. `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf alignment.tex
```

`run_all.py` takes about a minute; the Lean build of this project a few minutes after the Mathlib cache (`lean/build-validation.log`; machine-dependent); each mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
