# The q-analogue of the middle levels problem in dimension seven

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A ring of 127 arcs. One red arc is a block of 186 nested subspaces of the binary seven-dimensional space; the other 126 are its images under repeated multiplication by alpha to the 114, and together they form one Hamilton cycle through all 23,622 three- and four-dimensional subspaces."></p>

<p align="center"><b>The 3- and 4-dimensional subspaces of 𝔽<sub>q</sub><sup>7</sup> can be listed in one cycle, each nested in the next, for every prime power q.</b><br><sub>Settles the case k = 3 of a conjecture of Tuvi Etzion (Discrete Math. 331, 2014, Conjecture 1)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let M<sub>q</sub>(k) be the graph whose vertices are the k- and (k+1)-dimensional subspaces of 𝔽<sub>q</sub><sup>2k+1</sup>, with a
k-space joined to each (k+1)-space that contains it. Etzion conjectured that M<sub>q</sub>(k) has a Hamilton cycle for every k and
every prime power q, the q-analogue of the middle levels theorem, and proved it for k ≤ 2.

- **Theorem 1.** M<sub>q</sub>(3) has a Hamilton cycle for every prime power q.
- **Theorem 2.** M<sub>q</sub>(k) has a Hamilton cycle for every k ≥ 4 and every prime power q ≥ 16k².

The conjecture stays open for k ≥ 4 and q < 16k², in particular for q = 2 and every k ≥ 4.

Preprint v1, 29 December 2026; not peer reviewed.
Prepared with AI assistance: the mathematics was found by OpenAI's Codex and checked by Anthropic's Claude, as described in the
paper's acknowledgements.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, q = 2 (23,622 vertices) | **formalised in Lean 4 with Mathlib**, standard axioms only; the cycle is also checked by two independent Python programs |
| Theorem 1, 3 ≤ q ≤ 19 | a deterministic search (`finite.cpp`) regenerates each certificate and a separate checker (`audit.cpp`) verifies it; Table 1 lists the parameters |
| Theorem 1, q ≥ 23, and Theorem 2 | proved in the paper; every numerical inequality of Propositions 13 and 15 is checked in exact rational arithmetic by two scripts that share no code |
| Jacobi-sum estimate (Lemma 8) | cited: Lidl and Niederreiter, *Finite Fields* |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/run_all.sh`: runs the checks below; `expected.txt` is its output.
- `verify/q2/`: `cycle-k3-q2.txt` lists the Hamilton cycle of M<sub>2</sub>(3), one subspace per line as its nonzero vectors
  (integers 1 to 127, bit i is coordinate i). `claude_verify.py` and `check.py` check it independently.
- `verify/finite/`: `finite.cpp` (search) and `audit.cpp` (checker) for 3 ≤ q ≤ 19; `rerun-2026-12-29.txt` is the log of
  a full rerun with timings.
- `verify/bounds/`: `bounds.py` and `bounds_recheck.py` check the inequalities of Propositions 13 and 15; `mutants.toml` plants
  9 stronger false claims in `bounds_recheck.py`, all rejected (`python3 mutate.py mutants.toml`).
- `lean/`: the formal proof for q = 2. See `lean/README.md`.

## Reproduce

Requirements: Python 3.10 or later (standard library only), a C++17 compiler, and a LaTeX installation.

```
cd verify && ./run_all.sh | diff - <(head -14 expected.txt)     # about one minute
./run_all.sh all | diff - expected.txt                         # adds q = 16, 17, 19: about nine minutes, one core
cd bounds && python3 mutate.py mutants.toml                     # 9 of 9 rejected
cd ../../paper && latexmk -pdf note.tex
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
