# Two questions on Digraph placement: connected realisations and games with one blue vertex

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A blue hub vertex joined by arcs in both directions to every vertex of a small two-coloured digraph, and beside it the two results: every value is a strongly connected game, with at most one extra vertex for nonzero values, and the full list of values with one blue vertex"></p>

<p align="center"><b>A blue vertex joined both ways to everything is a move that clears the board; when Left already has a winning move it is dominated, so it connects the digraph without changing the value. With a single blue vertex, Left moves at most once, and the values are exactly a few families of numbers and one tower of switches.</b><br><sub>Clow and McKay, Digraph placement games, arXiv:2407.12219, Question 6.6; Clow, Davies and McKay, Constructing all birthday 3 games as digraphs, arXiv:2505.06206, Open Problem 5.3.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

In Digraph placement the vertices of a digraph are blue (Left) or red (Right), and a move deletes a vertex of the mover's colour together with its out-neighbours. Clow and McKay showed that every short partisan game is a Digraph placement game and asked whether some values have no connected realisation (Question 6.6). Clow, Davies and McKay asked which values can be made with exactly one blue vertex (Open Problem 5.3).

This note answers both.

- Every value equals a strongly connected Digraph placement game. If $`X \ne 0`$, one extra vertex suffices, $`f_{sc}(X) \le f(X) + 1`$, and it is needed for every integer $`n`$ with $`|n| \ge 2`$; $`f_{c}(0) = 3`$ and $`f_{sc}(0) = 4`$. Exhaustively, $`f_{c}(X) = f(X)`$ for every $`X \ne 0`$ with $`f(X) \le 6`$; whether this holds in general is open.
- The values with exactly one blue vertex are exactly (the positive ones, $`2^{-j}`$, were found by Clow, Davies and McKay in the proof of their Lemma 3.2) `0`, $`2^{-j}`$, `-m`, `-m + 2^-j` and the switches $`T(a,b,t)`$, with $`T(a,b,1) = \lbrace -a | -b\rbrace`$, $`T(a,b,t+1) = \lbrace -a | -b, T(a,b,t)\rbrace`$, $`0 \le a \le b`$. They need $`j`$, `1`, $`m+1`$, $`m+j-1`$ and $`b+t`$ red vertices respectively, and $`C(k+3,3) + k`$ values need at most $`k`$ reds.

Preprint v3, 18 December 2026 (v2: 1 December 2026; v1: 30 November 2026), not peer reviewed; two open problems solved. Version 3 completes the Lean 4 formalisation: Theorem 3 is now formalised in full (the list, distinctness, the constructions, the least red counts and the count), as are Lemma 1 and Theorem 2; the mathematics is unchanged. Version 2 added the first part of the formalisation. Zenodo: [doi:10.5281/zenodo.25362763](https://doi.org/10.5281/zenodo.25362763) (v2: [doi:10.5281/zenodo.24718480](https://doi.org/10.5281/zenodo.24718480), v1: [doi:10.5281/zenodo.24681384](https://doi.org/10.5281/zenodo.24681384)), identical to this folder at the tag `digraph-placement-two-questions-v3`. Hexagon: [2612.03658](https://hexagonmath.org/2612.03658).

AI use: Question 6.6 was answered by Claude (Anthropic) and checked by Codex (OpenAI). For Open Problem 5.3, Claude computed the data and conjectured the list, Codex found the proof, and Claude checked it line by line. Codex wrote `oneblue_check.py` and the programs in `verify/independent/` (Claude added explicit failure exits to them at release), and searched for prior work. Claude wrote the Lean formalisation. The author is responsible for the content.

## Contents

- `paper/`: `digraph.tex` and `digraph.pdf`.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with, on a small core of short games built from scratch (Conway's recursive order, the standard equivalent of the definition through $`G - H`$). It proves the hub lemma; that every Digraph placement position equals a strongly connected one, with one more vertex when its value is not $`0`$; $`f(n) = n`$ and $`f_{sc}(\pm n) = n + 1`$ for $`n \ge 2`$; $`f_c(0) = 3`$ and $`f_{sc}(0) = 4`$; and Theorem 3 in full: every value with one blue vertex lies in the list, the listed values are distinct, each is realised with exactly its least number of reds, these are the least numbers, and $`C(k+3,3) + k`$ values need at most $`k`$ reds. Two steps of the note are bypassed rather than formalised: the canonical-form claim of Lemma 4 (4) (its consequences are proved, by incomparability with integers) and the bypass rule in Lemma 5 (replaced by a direct comparison). Not formalised: the computational remark on $`f_c`$; that every short game is a Digraph placement game is Clow and McKay's theorem, cited. Standard axioms only, 28 false variants all rejected. `lean/README.md` maps the Lean names to the note; its mutation runner needs Python 3.11 or later.
- `verify/` (Python 3.11 or later, standard library only, and a C++20 compiler). Each check exits nonzero on failure.
  - `cgt.py` (Claude): exact canonical forms of short games and values of Digraph placement positions.
  - `oneblue_check.py` (Codex, using `cgt.py`): every one-blue position with at most four reds (39 values), the constructions through ten reds, and random positions with five to ten reds, against the list, the parameters $`a, b`$ and the least red counts.
  - `hub_check.py` (Claude): the hub lemma on random positions, and the smallest strongly connected zero (four vertices).
  - `independent/` (Codex, raw game forms compared by the recursive order, no canonical reduction): `exhaustive.cpp` (every position on at most five vertices with $`f`$, $`f_{c}`$, $`f_{sc}`$, and every new value of a disconnected six-vertex position, as a sum of two smallest realisations whose orders add to six), `verify_witnesses.py` (the connected six-vertex witnesses), `integer_check.py` (strongly connected all-blue digraphs), `independent_check.py` (the hub lemma exhaustively to three vertices and randomly to eight; comparison with `sizes4.txt`, Claude's table for four vertices).
  - `run_all.py`: runs everything; `mutants/claims.toml` with `mutate.py`: six false variants, all rejected.

## Reproduce

```
cd verify
python3 run_all.py
python3 mutants/mutate.py mutants/claims.toml
cd ../paper && latexmk -pdf digraph.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd scripts && python3 mutate.py mutants.toml
```

`run_all.py` takes about thirty seconds; the mutation suite about two minutes; the Lean build a few minutes after the Mathlib cache (`lean/build-validation.log`; machine-dependent), and its mutation suite about as long.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
