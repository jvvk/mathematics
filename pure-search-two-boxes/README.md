# The best way to search two boxes: a proof of a conjecture of Bui, Lidbetter and Lin

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The best search order for detection probability 2/3: boxes 1, 2, then 2, 2, 1, 1 repeated, with bars comparing the slack in each box's budget (1/4) with the cheapest deviation from the pattern (1/3)"></p>

<p align="center"><b>After the first two looks each box has a fixed budget for its remaining expected search time. Every departure from the repeating pattern costs one box more than the slack in its budget, so the conjectured order is forced, and it is the only best one.</b><br><sub>Bui, Lidbetter and Lin, Optimal Pure Strategies for a Discrete Search Game, European J. Oper. Res. 313 (2024), Conjecture 21.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An object is hidden in one of two boxes. Each look into the right box finds it with probability `q = (m-1)/m`, independently of earlier looks, and each look takes one unit of time. The searcher must fix the whole order of looks in advance and is judged by the expected search time in the worse of the two cases. Bui, Lidbetter and Lin conjectured that the best order is $`1, 2`$ followed by `m-1` looks at box 2 and `m-1` looks at box 1, repeated forever, with expected search time `2 + 1/m + (m^(m-2)+m-2)/((m-1)(m^(m-1)-1))` (their Conjecture 21, arXiv:2306.10908). They had computational evidence for $`m = 3`$.

This note proves the conjecture for every $`m \ge 3`$. It also shows that this order and its mirror image (boxes swapped) are the only best orders, and that the value equals `2 + 1/(m-1) + (m-1)/(m^m - m)`. After the forced opening $`1, 2`$ the remaining expected times of the two boxes must stay within budgets $`Z_{1}`$ and $`Z_{2}`$, and both budgets have the same slack `δ = (m-1)ρ/(1-ρ)`, `ρ = m^(1-m)`. Looking at box 1 too early, or at box 2 too early, costs one box at least `m^(2-m) = mρ` (measured in the current period, which rescales both costs and slack by `ρ` per period) by a one-line bound on that box's sum alone, and $`m\rho > \delta`$ for every $`m \ge 3`$. One period of the pattern leaves the same problem scaled by `ρ`, so induction finishes the proof.

Preprint v1, 29 November 2026, not peer reviewed; open problem solved (a conjecture proved). Zenodo: [doi:10.5281/zenodo.24661870](https://doi.org/10.5281/zenodo.24661870), identical to this folder at the tag `pure-search-two-boxes-v1`. Hexagon: [2612.02617](https://hexagonmath.org/2612.02617).

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) checked it independently and wrote `independent_check.py`. The author is responsible for the content.

## Contents

- `paper/`: `puresearch.tex` and `puresearch.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure.
  - `certificate.py` (Claude): in exact rational arithmetic, reproduces the source's value `31/12` for `q = 2/3` and its closed form; checks every identity and inequality of the proof for $`m = 3, \dots , 120`$; and, for $`m = 3, \dots , 7`$, enumerates all prefixes of length $`4m`$, confirming that only the conjectured order and its mirror survive the single-box tail bounds.
  - `independent_check.py` (Codex, shares no code with `certificate.py`): the same values and bounds by its own route, and a prefix search to depth $`4m`$ for $`m = 3, \dots , 10`$ and to depth 202 for $`m = 3`$.
  - `run_all.py`: runs both; `mutants/claims.toml` with `mutate.py`: eight false variants, all rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It formalises the whole theorem for every $`m \ge 3`$: the budget lemma, the value of the conjectured order, its uniqueness up to the mirror image, the lower bound, and the closed form, with standard axioms only and eight false variants all rejected. `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf puresearch.tex
```

`run_all.py` takes about two seconds; the Lean build of this project about three minutes after the Mathlib cache (192 s in the archived build, `lean/build-validation.log`; machine-dependent); the Lean mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
