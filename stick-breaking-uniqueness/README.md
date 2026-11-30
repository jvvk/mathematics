# Breaking a stick evenly: the greedy assumption is not needed

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The greedy splitting tree: stick n breaks into sticks 2n and 2n+1, with the sticks present after four points, I₄ to I₇, shaded"></p>

<p align="center"><b>If n·Mₙ &lt; 1/ln 2 and n·mₙ &gt; 1/(2 ln 2) for every n, the sticks present after N points are exactly the N-th to the (2N−1)-th to be broken; so the splitting tree is greedy and the sequence is De Bruijn–Erdős–Toulmin.</b><br><sub>Brethouwer, Buijsrogge and Fokkink, arXiv:2610.05067, Section 5: "We do not know if the restriction of eventually greedy stick-breaking can be dropped."</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Break a stick, then keep breaking pieces, keeping the longest and shortest pieces as close as possible at every step. De Bruijn and Erdős (1949) found the best possible constants, and the sequence $`\log _{2}(2n-1) \bmod 1`$ (the BET sequence, also found by Toulmin) that stays strictly inside all three bounds $`n\cdot M_n < 1/\ln 2`$, $`n\cdot m_n > 1/(2 \ln 2)`$, $`M_n/m_n < 2`$ at every step. Brethouwer, Buijsrogge and Fokkink proved that BET is the only *eventually greedy* sequence with these strict bounds (their Theorem 8), and asked whether that restriction can be dropped.

It can. Name each stick by when it is broken: the bounds force the unique longest stick to break at every step, so the stick broken at step n+1 is the longest after n points, $`I_n`$, of length below $`c/n`$ ($`c = 1/\ln 2`$). A stick present after $`N`$ points has not been broken, so its index is at least $`N`$; its length is more than $`c/(2N)`$ and less than $`c/i`$, so its index is below $`2N`$. That window holds exactly $`N`$ indices for $`N`$ sticks, so the sticks present are exactly $`I_N, \dots , I_{2N-1}`$, which forces the pieces of $`I_N`$ to be $`I_{2N}`$ and $`I_{2N+1}`$: the greedy tree, from the first break. Their Theorem 8 argument then gives the BET lengths. The ratio bound follows from the other two and is not needed.

Preprint v1, 29 November 2026, not peer reviewed; released before the author's line-by-line reading; open problem solved. Zenodo: [doi:10.5281/zenodo.24657485](https://doi.org/10.5281/zenodo.24657485), identical to this folder at the tag `stick-breaking-uniqueness-v1`.

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `bet_check.py`; Codex (OpenAI) checked it independently and wrote `codex_check.py`. The author is responsible for the content.

## Contents

- `paper/`: `stickbreaking.tex` and `stickbreaking.pdf`.
- `verify/` (Python 3.11 or later). Each check exits nonzero on failure.
  - `bet_check.py` (Claude, standard library only): every number in the note, the BET stick lengths and the three strict bounds for $`n \le 4000`$, Lemma 2's bounds on BET for $`n \le 100000`$, the exact gap between the two bounding sums, and the non-greedy example in 96ths.
  - `codex_check.py` (Codex, needs `mpmath`; shares no code with `bet_check.py`): an exhaustive exact search over every split of stick-length multisets on the rational grids with denominators 12, 24, 48, 96, 192 and 384 (no accepted split of anything but the unique longest stick); the index-window inequality $`1/(2N) < 1/i`$ for $`N \le 100`$; the greedy frontier $`\lbrace N, \dots , 2N-1\rbrace`$ for $`N \le 10000`$; and the BET recurrence and reverse gluing to $`n = 10000`$ at 80 digits.
  - `run_all.py`: runs both; `mutants/claims.toml` with `mutate.py`: five false variants of the checks, all rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It formalises Theorem 1 from the two size bounds alone (the unique longest stick is broken, the index window, the counting step, the greedy tree, the squeeze, the BET lengths, the ratio bound), standard axioms only, with seven false variants all rejected. `lean/README.md` maps the Lean names to the note.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf stickbreaking.tex
```

`run_all.py` takes about a minute (most of it `codex_check.py`); the Lean mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
