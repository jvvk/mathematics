# Every k-path Hamiltonian graph is (k−1)-path Hamiltonian: Parsons's theorem and a formal proof

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three moves on a path of order m+1 carrying a red stretch of a shorter path P: slide the stretch along, then append the next vertex of P or rotate at the end of the stretch"></p>

<p align="center"><b>Slide, then append or rotate: a stretch of a shorter path grows one vertex at a time until the whole path lies on a longer one.</b><br><sub>A self-contained, Lean-checked proof of the answer to Problem 3.1 of Ping Zhang's chapter in <i>Graph Theory: Favorite Conjectures and Open Problems 1</i> (Springer, 2016). The answer itself follows from a theorem of T. D. Parsons (1978).</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A Hamiltonian graph $`G`$ of order $`n`$ is *$`k`$-path Hamiltonian* if every path of order exactly $`k`$ (that is, on $`k`$ vertices) lies on a Hamiltonian cycle. Zhang asked whether every $`k`$-path Hamiltonian graph is also $`(k-1)`$-path Hamiltonian (P. Zhang, *Hamiltonian extension*, in R. Gera, S. Hedetniemi and C. Larson (eds.), Graph Theory: Favorite Conjectures and Open Problems 1, Springer 2016, Problem 3.1, [doi:10.1007/978-3-319-31940-7_2](https://doi.org/10.1007/978-3-319-31940-7_2)). Zhang recorded the answer for $`k\le 8`$ and for $`k\in\{n,n-1,n-2\}`$; Fujie, Bi and Zhang published proofs for $`k\in\{n,n-1,n-2,n-3\}`$ (J. Combin. Math. Combin. Comput. 98, 2016, Corollaries 2.5 and 3.15) and restated the question as open in general (same journal, 102, 2017).

**The question was already settled.** T. D. Parsons, *Paths extendable to cycles*, J. Graph Theory 2 (1978) 337–339 ([doi:10.1002/jgt.3190020408](https://doi.org/10.1002/jgt.3190020408)), proved that if a connected graph contains a path with $`r`$ edges and every such path lies on a cycle whose length is in a set $`S`$, then every shorter path is a subpath of a path with $`r`$ edges. With $`r=k-1`$ and $`S=\{n\}`$ this answers Zhang's question for every $`k`$. Version 1 of this folder missed Parsons's theorem and presented the answer as the solution of an open problem; that claim is withdrawn. What this folder adds is the proof below, whose key lemma asks only for open ends of paths, not cycles, and its Lean formalisation.

**Theorem** (a consequence of Parsons's theorem). If $`G`$ is $`k`$-path Hamiltonian and $`2\le k\le n-1`$, then $`G`$ is $`(k-1)`$-path Hamiltonian. So the Hamiltonian extension number of $`G`$ is the largest $`k`$ for which $`G`$ is $`k`$-path Hamiltonian.

The proof rests on an **extension lemma**, which holds in any graph: if both ends of every path of order $`m+1`$ have a neighbour off the path, then every path $`P`$ of order $`m`$ that meets some path of order $`m+1`$ extends at an end (and in fact both of its ends are open). A stretch of $`P`$ carried by a path of order $`m+1`$ is slid to the end of that path, then grown by one vertex, either by appending the next vertex of $`P`$ or, if that vertex is already on the path, by a Pósa rotation. In a $`k`$-path Hamiltonian graph with $`k<n`$ both ends of every $`k`$-path are open, and a window of a Hamiltonian cycle meets any given path, so every $`(k-1)`$-path extends to a $`k`$-path and lies on its Hamiltonian cycle.

Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 20 December 2026), not peer reviewed; an alternative proof of a known result, formalised in Lean for 3 ≤ k ≤ n − 1. Version 2 cites Parsons (1978) and withdraws v1's claim to solve an open problem, cites Fujie, Bi and Zhang (2016), corrects the attribution of the order-6 dodecahedron path, fills two small gaps in the proof of the extension lemma, gives an explicit example showing one open end is not enough, and makes every check exit nonzero on failure under ordinary Python. Version 3 makes the Python checks refuse to run under `python -O`; the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.25461738](https://doi.org/10.5281/zenodo.25461738) (all versions; v1 is [25461739](https://doi.org/10.5281/zenodo.25461739); v2 is [25499746](https://doi.org/10.5281/zenodo.25499746); v3 is [25671440](https://doi.org/10.5281/zenodo.25671440)). Hexagon: [2612.05017](https://hexagonmath.org/2612.05017).

AI use: the mathematics was originated by an AI system under the author's direction. Claude Opus 5.5 (Anthropic) ran the novelty search, wrote the search and checking programs, found the extension lemma and its proof, wrote the Lean formalisation and its mutation tests, and wrote the paper. For version 2, OpenAI Codex, asked to referee the released folder, found Parsons's theorem, the 2016 paper of Fujie, Bi and Zhang and the gaps fixed in v2; Claude checked each finding and made the revision. The author is responsible for the content.

## Contents

- `paper/`: `zhang31.tex` and `zhang31.pdf`.
- `lean/`: a Lean 4 project (v4.36.0, Mathlib pinned in `lake-manifest.json`) proving the extension lemma, the open-ends lemma and the theorem for $`3\le k\le n-1`$ (`Zhang31.zhang31`). No `sorry`, standard axioms only; 7 statement mutants, each a false claim, all rejected (`mutation-validation.log`). `lean/README.md` maps the paper to the Lean names. The corollary for connected graphs (Section 4) is not formalised.
- `verify/` (each check exits nonzero on failure):
  - `lphdp.c`: exact checker of $`\ell`$-path Hamiltonicity for every $`\ell`$ by subset dynamic programming; `run_exhaustive.sh` runs it on all connected graphs; stored output `exhaustive_results.txt` (no counterexample on any connected graph with at most 10 vertices, 11,716,571 graphs at $`n=10`$). `check_dp.sh` validates it against 22 test cases with known Hamiltonian extension numbers (20 distinct graphs) and a depth-first reference; the runner also checks each order's graph total against OEIS A001349; `mutants_lphdp.toml`: 9 planted bugs, all caught.
  - `extension_lemma.py`: runs the proof of the extension lemma as an algorithm on every path of order at least 2 (taken up to reversal) to which it applies, in every connected graph with at most 8 vertices, starting from an arbitrary path of order $`m+1`$ (the start step of Corollary 5 is used 37,171 times), then slides, appends and rotations, asserting each move; 204,790 instances (`extension_lemma_results.txt`). `--mutant oneend` and `--mutant disconnected` weaken a hypothesis and produce failures of the conclusion; `--mutant norotate` removes the rotation and gets stuck.
  - `recheck.py`: independent brute force sharing no code with the above: all paths and Hamiltonian cycles of every graph with at most 8 vertices; checks the theorem, the connected-graph corollary (both ends open) and the Hamiltonian-graph counts of OEIS A003216 for $`3\le n\le 8`$ (`recheck_results.txt`); `mutants_recheck.toml`: 4 false variants, all rejected.

## Reproduce

Needs nauty's `geng`, a C compiler and Python 3.11 or later (for `tomllib`); the Lean step needs `elan`, the paper a TeX installation with `latexmk`.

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
