# The factorial tree and digraphs of paths and cycles: a bijective proof

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The walk J S S S on the vertex j = (0,1,1,2,3) of the factorial tree is sent by the bijection Theta_5 to the digraph with the cycle 1 to 4 to 2 to 1 and the path 5 to 3: one jump, one path"></p>

<p align="center"><b>The labels at height n of the factorial tree add up to the number of digraphs on n vertices made of directed paths and cycles, weighted by q per path, and here is a bijection that shows it.</b><br><sub>Stanley, Additional Exercises for Enumerative Combinatorics, Chapter 1, Problem 23(b) [5-]: "Is there a direct combinatorial proof?"</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In the factorial tree every vertex at height $`n`$ has $`n + 1`$ children. Label the root $`1`$; if $`t = t_0, t_1, \dots , t_m`$ is the path from a vertex $`t`$ at height $`m`$ down to the root, give the $`i`$-th child of $`t`$ the label $`\omega (t) + q\cdot \omega (t_{i-1})`$. So a child copies its parent's label and adds $`q`$ times the label of one ancestor of its own choosing. Stanley's Problem 1.23(a) says the labels at height $`n`$ add up to $`g_n(q)`$, the sum of $`q^{\text{number of paths}}`$ over the digraphs on $`\lbrace 1, \dots , n\rbrace`$ whose components are directed paths and directed cycles. At $`q = 1`$ this is Ulam's problem, solved by Kac. Part (b) asks for a direct combinatorial proof.

This note reads each label as a sum over down-walks in the tree, with a weight $`q`$ for each jump, and gives a recursive bijection $`\Theta_n`$ from the pairs (vertex, walk) to the digraphs, carrying jumps to paths. Each step of the walk inserts the new vertex into a smaller digraph; each jump starts a new path, whose vertices are read off the values the walk skipped. The cycles come along too: they correspond to the steps taken from a vertex $`m`$ with $`j_m = 0`$, which refines the identity to a bivariate one with a Laguerre-polynomial count.

Prior work: Bonner (PhD thesis, Wisconsin, 2022, Section 3.4) asks for a correspondence between the branches of the Ulam-Kac tree and these digraphs and leaves it open. Wallner (Annals of Combinatorics 2026, arXiv:2604.18617, Proposition 6.1 with Lemma 5.1) already gives a proof without generating functions, by a marking argument that covers each object $`p!`$ times; on the graph side, the cycle refinement is classical (Foata and Strehl, 1984). What is new here is the explicit bijection and the tree-side cycle statistic. Both are discussed in the paper.

Preprint v1, 28 November 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.24641509](https://doi.org/10.5281/zenodo.24641509), identical to this folder at the tag `factorial-tree-digraphs-v1`. Hexagon: [2612.03524](https://hexagonmath.org/2612.03524).

AI use: the bijection and its proof were found with Claude Opus 5.5 (Anthropic), which also wrote the first verification programs and the Lean formalisation and drafted the note. OpenAI's Codex (GPT-6.1) checked the proof independently, wrote the second verification program from the paper alone, and reviewed the note; its reports led to the comparison with Wallner and with Foata and Strehl. The author directed the work and is responsible for its content.

## Contents

- `paper/`: `factorial.tex` and `factorial.pdf`.
- `verify/` (Python 3.11 or later, standard library only). Each check exits nonzero on failure and refuses to run under `python3 -O`.
  - `bijection.py` (Claude): runs $`\Theta_n`$ on every pair for $`n \le 7`$ and checks a weight-preserving bijection onto the digraphs.
  - `refinement.py` (Claude): the cycle statistic, object by object, for $`n \le 6`$.
  - `codex_check.py` (Codex, written from the paper alone, shares no code with the others): enumerates both sides separately for $`n \le 8`$; checks injectivity, surjectivity, both statistics, the tree labels, Table 1, the worked example and the closed forms.
  - `run_all.py`: runs all three.
  - `mutants/claims.toml` with `mutate.py`: thirteen false variants of the claims; every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with: Lemma 2, Theorem 3 (injective, onto, jumps to paths), Corollary 4 and Theorem 1, standard axioms only. `lean/README.md` maps the Lean names to the paper.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
cd ../../paper && latexmk -pdf factorial.tex
```

`run_all.py` takes under a minute; each mutation suite a few minutes.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
