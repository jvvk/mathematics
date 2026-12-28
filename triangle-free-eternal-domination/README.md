# Eternal domination and clique covering in triangle-free graphs

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A row of 15 vertices above a row of 8 disjoint edges whose ends are marked plus and minus. Two of the upper vertices are highlighted, each joined to one end of every edge."></p>

<p align="center"><b>A triangle-free graph can need exactly as many guards as its independence number, and still not split into that many cliques.</b><br><sub>Answers Question 7.2 of Klostermeyer and Mynhardt, Discuss. Math. Graph Theory 35 (2015)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Guards stand on some vertices of a graph. An attacker names a vertex without a guard, a neighbouring guard must move there, and so
on for ever. The least number of guards that can always answer is the *eternal domination number*. It is at least the independence
number α and at most the clique covering number θ. Klostermeyer and Mynhardt asked whether a triangle-free graph can have it equal
to α and smaller than θ.

- **Theorem 1.** Every Hadamard matrix of order t ≥ 28 gives a connected triangle-free graph on 4t − 1 vertices with independence
  number and eternal domination number 2t − 1 and clique covering number 2t.
- **Corollary 2.** The difference between θ and α can be any positive integer.
- **Proposition 8, by computer.** There is such a graph on 27 vertices.

The smallest order of such a graph is not known. It is odd, and lies between 15 and 27; the lower bound is due to MacGillivray,
Mynhardt and Virgile (2022).

Preprint v1, 27 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25698376](https://doi.org/10.5281/zenodo.25698376),
identical to this folder at tag `triangle-free-eternal-domination-v1`. Hexagon: [2612.09669](https://hexagonmath.org/2612.09669). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, except that the graph is connected | **formalised in Lean 4 with Mathlib**, standard axioms only |
| Connectedness, Corollary 2 | proved in the paper; **not formalised** |
| The strategy in the proof | played by a program for t = 28, 32 and 64, with every condition checked after every move |
| The graph on 27 vertices | two programs that share no code; **not formalised** |

## Contents
- `paper/`: `eternal.tex` and `eternal.pdf`.
- `verify/`: `strategy.py` plays the strategy; `mutants.toml` holds six planted errors that it rejects. `closure27.cpp` and `check27.py`
  check the graph on 27 vertices. `expected.txt` is the output of the commands below.
- `lean/`: the formal proof, `EternalHadamard.exists_graph_of_hadamard`. See `lean/README.md`.

## Reproduce
Requirements: Python 3.10 or later, numpy 2 (for `check27.py` only), a C++17 compiler and a LaTeX installation.

```
cd verify
c++ -O3 -std=c++17 -o closure27 closure27.cpp
{ python3 -I strategy.py 28 5000 1
  python3 -I strategy.py 32 5000 1
  python3 -I strategy.py 64 600 1
  python3 -I check27.py edges | xargs ./closure27 13 27
  python3 -I check27.py; } | diff - expected.txt
cd ../paper && latexmk -pdf eternal.tex
```

This takes about two minutes, most of it in `check27.py`. As a control, `./closure27 2 5 0 1 1 2 2 3 3 4 4 0` finds that two guards
cannot defend the 5-cycle, and with `3 5` in place of `2 5` that three can. For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
