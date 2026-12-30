# Weak and strong cop numbers of metric graphs

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The complete graph on seven vertices numbered 0 to 6 around a heptagon. Edges between neighbours have length 100, edges three apart length 101, and edges two apart length 102."></p>

<p align="center"><b>On a metric graph, catching the robber costs no more cops than closing in on him whenever the lengths are commensurable or the treewidth is at most three; on K7 a weighting with lengths 100, 101, 102 needs three cops.</b><br><sub>Settles cases of Mohar's Problems 1 and 3 (Canad. J. Math. 77, 2025)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Mohar studied cops and robber on compact geodesic spaces, with the robber choosing the step lengths. The cop number
c(X) counts the cops needed to bring their distance to the robber arbitrarily close to zero, and the strong cop number
c<sub>0</sub>(X) the cops needed to land on him. For metric graphs (graphs whose edges are segments of given lengths)
he asked whether c(X) < c<sub>0</sub>(X) can happen (Problem 1), and what the largest cop number of a metric graph on
the complete graph K<sub>n</sub> is (Problem 3). Problem numbers are those of arXiv:2205.11633v1.

- **Theorem 1.** If all edge lengths are integer multiples of one length u, then c(X) = c<sub>0</sub>(X) = c(G<sup>(6)</sup>),
  where G<sup>(6)</sup> replaces an edge of length mu by a path of 6m edges. c(X) = c<sub>0</sub>(X) also holds whenever
  the distances between vertices are commensurable.
- **Theorem 2.** c<sub>0</sub>(X) ≤ max(2, ⌈(tw(G) + 1)/2⌉) for all lengths, so c(X) = c<sub>0</sub>(X) when tw(G) ≤ 3.
- **Theorem 3.** On at most eight vertices c<sub>0</sub>(X) ≤ 3 (≤ 2 on at most five), and the weighting of K<sub>7</sub>
  shown above, with any lengths within 1/10 of these after rescaling, has c(X) = c<sub>0</sub>(X) = 3. So the largest
  cop number over metric graphs on K<sub>n</sub> is 2 for 3 ≤ n ≤ 5 and 3 for n = 7, 8.

Problem 1 stays open for incommensurable lengths on graphs of treewidth at least four, and Problem 3 for n = 6 and
n ≥ 9.

Preprint v1, 30 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25805761](https://doi.org/10.5281/zenodo.25805761). Hexagon: [2612.12556](https://hexagonmath.org/2612.12556).
Prepared with AI assistance: the proofs were found by OpenAI's Codex; Anthropic's Claude checked them, searched the
literature, wrote the Lean formalisation, the programs and the text; a Codex referee report and two fix checks were
answered before release. See the paper's note on the use of AI.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorems 1 and 2, the continuous game, Lemmas 4 to 13 | proved in the paper; checked line by line, not formalised |
| Proposition 16 and Lemma 15 (two stationary cops on at most eight points) | **formalised in Lean 4 with Mathlib**, for any symmetric distance function |
| Condition (3) for the K<sub>7</sub> ranks, and the margin inequalities of Proposition 18 | formalised in Lean |
| Pointwise inequalities of Lemma 14 and of the star motion | formalised in Lean |
| The escape step on K<sub>7</sub> | `verify/k7_escape.py`, exact arithmetic over every cop position, 17 error patterns, 2 bases, 3 slacks |
| Proposition 16 | `verify/walks_check.py`, 18,000 distance tables with the proof's choice of cops, plus a nine-point example showing eight is the limit |
| The checks themselves | 14 false variants of the Lean statements fail to compile (`lean/scripts/mutants.toml`); 10 planted errors make the Python checks fail (`verify/mutants.toml`) |

## Contents

- `paper/`: `metric-cops.tex` and `metric-cops.pdf`.
- `verify/`: `k7_escape.py` and `walks_check.py` (pure Python, standard library), their outputs, and the mutation
  suite `mutants.toml` with its runner `mutate.py`.
- `lean/`: the formalisation. See `lean/README.md`.

## Reproduce

Requirements: Python 3.11 or later, Lean via `elan`, and a LaTeX installation.

```
cd verify
python3 -I k7_escape.py | diff - k7_escape.txt       # about a minute
python3 -I walks_check.py | diff - walks_check.txt   # about a minute
python3 -I mutate.py mutants.toml                    # 10 of 10 rejected
cd ../lean && lake exe cache get && lake build       # see lean/README.md
lake env lean CheckClaims.lean                       # standard axioms only
cd scripts && python3 mutate.py mutants.toml         # 14 of 14 rejected
cd ../../paper && latexmk -pdf metric-cops.tex
```

## Licence

Paper: CC BY 4.0. Code: MIT. See the repository root.
