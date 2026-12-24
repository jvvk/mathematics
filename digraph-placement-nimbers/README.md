# The nimber *n needs 2n vertices in Digraph placement: a conjecture of Clow and McKay

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The six-vertex Digraph placement game equal to *3: three blue-red pairs, each vertex pointing to its partner and to every vertex of the higher pairs; beside it, the lemma that a position no better than *m for Left but not at most *j lets Left make j + 1 moves in a row"></p>

<p align="center"><b>Clow and McKay realise *n on 2n vertices. Nothing smaller works: in any Digraph placement game equal to *n, Left can make n moves in a row, each on its own blue vertex, and by colour symmetry Right can do the same.</b><br><sub>Clow and McKay, Digraph placement games, arXiv:2407.12219 (Int. J. Game Theory, 2026), Conjecture 6.4.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In Digraph placement the vertices of a digraph are coloured blue (Left) or red (Right), and a move deletes a vertex of the mover's colour together with every vertex it points to; the player who cannot move loses. Clow and McKay showed that every short partisan game is a Digraph placement game, realised the nimber $`*n`$ on $`2n`$ vertices, and conjectured that no smaller digraph realises it (Conjecture 6.4).

This note proves the conjecture: every Digraph placement game equal to $`*n`$ has at least $`n`$ blue and at least $`n`$ red vertices, so the least order is exactly $`2n`$. The proof is one induction. Let $`\lambda (P)`$ be the longest run of consecutive Left moves in $`P`$. If $`P \le *m`$ and $`P \nleq *j`$ for some $`j < m`$, then $`\lambda (P) \ge j + 1`$; taking $`(m, j) = (n, n - 1)`$ gives $`n`$ blue vertices, and swapping colours gives $`n`$ red ones.

Preprint v2, 1 December 2026 (v1: 30 November 2026), not peer reviewed; open problem solved. Version 2 adds a Lean 4 formalisation of the main results (the run lemma, Lemma 2; both vertex bounds of Theorem 1; the stack construction; and $`f(*n) = 2n`$); the mathematics is unchanged. Zenodo: [doi:10.5281/zenodo.24718202](https://doi.org/10.5281/zenodo.24718202) (v1: [doi:10.5281/zenodo.24678335](https://doi.org/10.5281/zenodo.24678335)), identical to this folder at the tag `digraph-placement-nimbers-v2`. Hexagon: [2612.02615](https://hexagonmath.org/2612.02615).

AI use: the proof was found by Claude (Anthropic), which also wrote the Lean formalisation and `certificate.py`; Codex (OpenAI) searched for prior work, checked the proof independently and wrote `independent_check.cpp` and `independent_order_check.py`. The author is responsible for the content.

## Contents

- `paper/`: `nimbers.tex` and `nimbers.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It proves the run lemma, that every Digraph placement game equal to $`*n`$ has at least $`n`$ blue and $`n`$ red vertices, that the $`2n`$-vertex stack equals $`*n`$, and $`f(*n) = 2n`$, over every finite digraph and colouring; standard axioms only, eleven false variants all rejected. Mathlib has no combinatorial game theory, so a small core of short games is built from scratch, with Conway's recursive definition of the order (the standard equivalent of the definition through $`G - H`$ used in the note). `lean/README.md` maps the Lean names to the note; its mutation runner needs Python 3.11 or later.
- `verify/` (Python 3.11 or later, standard library only, and a C++17 compiler). Each check exits nonzero on failure. The independent checks rely on `assert`: they refuse to run under `python3 -O` or with `NDEBUG` defined.
  - `certificate.py` (Claude): outcomes of $`P + *k`$ by exact memoised search. Checks that the $`2n`$-vertex stack equals $`*n`$ with Left run $`n`$ for $`n \le 6`$, the lemma on about 3,300 instances from random positions with up to 9 vertices, and random walks through realisations of $`*2`$, $`*3`$ and $`*4`$ with up to $`2n + 3`$ vertices, each of which has at least $`n`$ vertices of each colour and a Left run of length $`n`$.
  - `independent_check.cpp` (Codex, shares no code with `certificate.py`): bitset minimax over every digraph with up to 5 vertices and every colouring (6.3 million positions, 2.56 million lemma instances), plus 7,000 random digraphs with 6 to 12 vertices; also checks deletion monotonicity of runs and runs against brute-force permutations.
  - `independent_order_check.py` (Codex): the recursive definition of the game order on interned game forms; every digraph with up to 4 vertices, the stack for $`n \le 64`$, and every single-arc, colour and deletion change of the stack for $`n \le 8`$.
  - `run_all.py`: runs all three; `mutants/claims.toml` and `mutants/independent.toml` with `mutate.py`: eight false variants, all rejected.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
python3 mutants/mutate.py mutants/independent.toml
cd ../paper && latexmk -pdf nimbers.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
```

`run_all.py` takes a few seconds, as do the Python mutation suites; the Lean build takes a few minutes after the Mathlib cache (`lean/build-validation.log`; machine-dependent) and its mutation suite about as long.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
