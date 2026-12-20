# Every k-path Hamiltonian graph is (k−1)-path Hamiltonian

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three moves on a path of order m+1 carrying a red stretch of a shorter path P: slide the stretch along, then append the next vertex of P or rotate at the end of the stretch"></p>

<p align="center"><b>Slide, then append or rotate: a stretch of a shorter path grows one vertex at a time until the whole path lies on a longer one.</b><br><sub>Answers Problem 3.1 of Ping Zhang's chapter in <i>Graph Theory: Favorite Conjectures and Open Problems 1</i> (Springer, 2016).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A Hamiltonian graph $`G`$ of order $`n`$ is *$`k`$-path Hamiltonian* if every path of order exactly $`k`$ (that is, on $`k`$ vertices) lies on a Hamiltonian cycle. Zhang asked whether every $`k`$-path Hamiltonian graph is also $`(k-1)`$-path Hamiltonian (P. Zhang, *Hamiltonian extension*, in R. Gera, S. Hedetniemi and C. Larson (eds.), Graph Theory: Favorite Conjectures and Open Problems 1, Springer 2016, Problem 3.1, [doi:10.1007/978-3-319-31940-7_2](https://doi.org/10.1007/978-3-319-31940-7_2)). The answer had been verified for $`k\le 8`$ and for $`k\in\{n,n-1,n-2\}`$, and Fujie, Bi and Zhang (J. Combin. Math. Combin. Comput. 102, 2017) restated it as open in general.

**Theorem.** If $`G`$ is $`k`$-path Hamiltonian and $`2\le k\le n-1`$, then $`G`$ is $`(k-1)`$-path Hamiltonian. With the case $`k=n`$ recorded by Zhang, the answer to the question is yes for every $`k`$, and the Hamiltonian extension number of $`G`$ is simply the largest $`k`$ for which $`G`$ is $`k`$-path Hamiltonian.

The proof rests on an **extension lemma**, which holds in any graph: if both ends of every path of order $`m+1`$ have a neighbour off the path, then every path $`P`$ of order $`m`$ that meets some path of order $`m+1`$ extends at an end (and in fact both of its ends are open). A stretch of $`P`$ carried by a path of order $`m+1`$ is slid to the end of that path, then grown by one vertex, either by appending the next vertex of $`P`$ or, if that vertex is already on the path, by a Pósa rotation. In a $`k`$-path Hamiltonian graph with $`k<n`$ both ends of every $`k`$-path are open, and a window of a Hamiltonian cycle meets any given path, so every $`(k-1)`$-path extends to a $`k`$-path and lies on its Hamiltonian cycle.

Preprint v1, 20 December 2026, not peer reviewed; solves a published open problem. Zenodo: [doi:10.5281/zenodo.25461739](https://doi.org/10.5281/zenodo.25461739), identical to this folder at the tag `k-path-hamiltonian-graphs-v1`. Hexagon: [2612.05017](https://hexagonmath.org/2612.05017).

AI use: the mathematics was originated by an AI system under the author's direction. Claude Opus 5.5 (Anthropic) ran the novelty search, wrote the search and checking programs, found the extension lemma and its proof, wrote the Lean formalisation and its mutation tests, and wrote the paper. No other AI system was used. The author is responsible for the content.

## Contents

- `paper/`: `zhang31.tex` and `zhang31.pdf`.
- `lean/`: a Lean 4 project (v4.36.0, Mathlib pinned in `lake-manifest.json`) proving the extension lemma, the open-ends lemma and the theorem for $`3\le k\le n-1`$ (`Zhang31.zhang31`). No `sorry`, standard axioms only; 7 statement mutants, each a false claim, all rejected (`mutation-validation.log`). `lean/README.md` maps the paper to the Lean names. The corollary for connected graphs (Section 4) is not formalised.
- `verify/` (each check exits nonzero on failure):
  - `lphdp.c`: exact checker of $`\ell`$-path Hamiltonicity for every $`\ell`$ by subset dynamic programming; `run_exhaustive.sh` runs it on all connected graphs; stored output `exhaustive_results.txt` (no counterexample on any connected graph with at most 10 vertices, 11,716,571 graphs at $`n=10`$). `check_dp.sh` validates it against 22 graphs with known Hamiltonian extension numbers and a depth-first reference; `mutants_lphdp.toml`: 9 planted bugs, all caught.
  - `extension_lemma.py`: runs the proof of the extension lemma as an algorithm (start, slides, appends, rotations) on every path of every order in every connected graph with at most 8 vertices, asserting each move; 204,790 instances (`extension_lemma_results.txt`). `--mutant oneend` and `--mutant disconnected` weaken a hypothesis and produce failures of the conclusion; `--mutant norotate` removes the rotation and gets stuck.
  - `recheck.py`: independent brute force sharing no code with the above: all paths and Hamiltonian cycles of every graph with at most 8 vertices; checks the theorem, the connected-graph corollary (both ends open) and the Hamiltonian-graph counts of OEIS A003216 (`recheck_results.txt`); `mutants_recheck.toml`: 4 false variants, all rejected.

## Reproduce

Needs nauty's `geng`, a C compiler and Python 3.

```
cd verify
sh check_dp.sh lphdp.c
sh run_exhaustive.sh 9                  # about a minute; `sh run_exhaustive.sh 10 8` for n = 10 (hours, resumable)
for n in 3 4 5 6 7 8; do python3 recheck.py $n; done
python3 extension_lemma.py 3 4 5 6 7 8  # about 4 minutes
python3 mutate.py mutants_recheck.toml
python3 mutate.py mutants_lphdp.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf zhang31.tex
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
