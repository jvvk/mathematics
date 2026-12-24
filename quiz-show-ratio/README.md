# The quiz show bound only gets better: a monotonicity conjecture of Yao, Lidbetter and Baykal-Gürsoy

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The polygons F (value) and G (bound) for success probabilities 0.2, 0.4, 0.9, with G's corners on the rays u = 4s, u = 3s/2, u = s/9 and F's best point Q below the ray through G's best corner"></p>

<p align="center"><b>The contestant's problem is planar: the value v and the bound vₖ are support functions of two nested polygons, and the best point of the smaller one never lies steeper than the best corner of the larger, so v / vₖ only grows with the main pot M.</b><br><sub>Yao, Lidbetter and Baykal-Gürsoy, Quiz Show Games: Searching with Bimodal Hiding, arXiv:2607.12867v1, Section 6.3.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A quiz show host splits a main prize pot $`M`$ and a consolation pot $`C`$ among $`n`$ questions; the contestant, who answers question $`i`$ correctly with probability $`\alpha _{i}`$ independently of the others, chooses the order in which to answer them, wins the main prize of each question she gets right, and stops with the consolation prize of her first wrong answer. Yao, Lidbetter and Baykal-Gürsoy gave an explicit upper bound $`v_{k}`$ on the value $`v`$ of this zero-sum game (their Theorem 4), showed that it is exact once `M/C` is large, and conjectured from numerical examples that the ratio `v/v_k` is non-decreasing in $`M`$.

This note proves the conjecture for every $`n`$ and every choice of success probabilities. With $`s = \min t_{i} x_{i}`$ and $`u = \min x_{j}`$, the contestant's guarantee is $`M s + u`$, so $`v`$ is the maximum of $`M s + u`$ over a polygon $`F`$ in the plane, and $`v_{k}`$ is the same maximum over the larger polygon $`G`$ cut out by the whole-set constraint alone. The corners of $`G`$ lie on the rays $`u = c_{p} s`$, `c_p = (1 - α_p)/α_p`, and a perturbation argument that uses the form $`g(S) = 1 - \prod \alpha _{i}`$ shows that the best point of $`F`$ is never steeper than the best corner of $`G`$; monotonicity follows in one line.

Preprint v1, 29 November 2026, not peer reviewed; open problem solved (a conjecture proved). Zenodo: [doi:10.5281/zenodo.24659881](https://doi.org/10.5281/zenodo.24659881), identical to this folder at the tag `quiz-show-ratio-v1`. Hexagon: [2612.03606](https://hexagonmath.org/2612.03606).

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) checked it independently and wrote `independent_check.py`. The author is responsible for the content.

## Contents

- `paper/`: `quizshow.tex` and `quizshow.pdf`.
- `verify/` (Python 3.11 or later). Each check exits nonzero on failure.
  - `certificate.py` (Claude, standard library only): in exact rational arithmetic, rebuilds Tables 1 and 2 of the source (and its one slip, `λ₃ = 182/101` at $`M = 10`$, printed $`1.8200`$), then for 129 families of probabilities with up to six questions checks the theorem over all $`M > 0`$ (1,096 linear pieces), the key lemma at every maximiser, and that Theorem 4's bound, written literally, is the largest corner line of $`G`$.
  - `independent_check.py` (Codex, shares no code with `certificate.py`, needs `sympy`): exact polygons over 427 families and every interval of $`M`$, and 166 full permutation-versus-host matrix games solved by rational simplex with primal and dual certificates, checking the planar form against the game.
  - `run_all.py`: runs both; `mutants/claims.toml` with `mutate.py`: eight false variants, all rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It formalises, for the planar problem, Lemma 3 (Theorem 4's bound, written literally from the source, is the support function of $`G`$), Lemma 4 (the key lemma) and Theorem 1 (the conjecture), with standard axioms only and eight false variants all rejected. Lemma 2, the planar form of the game, rests on two classical polymatroid facts and is cited, not formalised. `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf quizshow.tex
```

`run_all.py` takes a few seconds; the Lean build of this project about two minutes after the Mathlib cache; the Lean mutation suite about fifteen minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
