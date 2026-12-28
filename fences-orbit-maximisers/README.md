# Fences do not maximise orbits of linear extensions

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/95d4ca70d3efe0a0745cf69ffcfe3f69c0489901/assets/fences-orbits.svg" width="760" alt="Fences do not maximise orbits of linear extensions"></p>

<p align="center"><b>A disjoint union of fences has the most orbits of linear extensions exactly for n ≤ 7, n = 9 and n = 13; Richard Stanley's question.</b><br><sub>Fence question settled, computer-assisted · Theorem 2 for n ≥ 181, and Theorem 3 from its enumerations, formally verified in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

The automorphism group of a finite poset $`P`$ acts freely on its linear extensions, so the number of orbits is `f(P) = e(P)/#Aut(P)`. Richard Stanley asked on MathOverflow (question 516140) about the largest value $`g(n)`$ over $`n`$-element posets, and whether the maximisers are disjoint unions of fences. The note finds $`g(n)`$ and every maximiser for $`n \le 11`$ by exhaustive search: fence unions maximise exactly for $`n \le 7`$ and $`n = 9`$, and the first failure is an eight-element poset with $`f = 2384`$ against `2100` for the best fence union. It then proves that for $`n = 12`$ and every $`n \ge 14`$ no maximiser is a union of fences, and that $`g(13) = 54954900`$ is attained only by the union of fences on 6, 4, 2 and 1 elements. So a union of fences attains $`g(n)`$ exactly when $`n \le 7`$, $`n = 9`$ or $`n = 13`$. For $`n = 12`$ and $`14 \le n \le 57`$ the competitor is the seven-element poset $`Q`$ (or the eight-element $`R`$) beside an optimal fence union, compared exactly. For $`n \ge 58`$ it is Graham's construction (posted as an answer on the thread, credited in the paper), set against an upper bound for fence unions that follows from the standard chain-partition bound on linear extensions. The table of Theorem 1 first appeared in the author's [MathOverflow answer](https://mathoverflow.net/a/516154) of 18 October 2026.

Preprint v3, 28 December 2026 (v1: 23 October), not peer reviewed. Zenodo, all versions: [doi:10.5281/zenodo.24365602](https://doi.org/10.5281/zenodo.24365602). Hexagon: [2612.04904](https://hexagonmath.org/2612.04904). Theorem 2 for $`n \ge 181`$, with Lemma 1, Proposition 2 and Lemma 4, is formally verified in Lean 4 (`lean/`, standard axioms only). Theorem 3 is verified in Lean from the results of its enumerations, which are taken as an explicit hypothesis and are not verified in Lean. Lemma 3 is proved by hand, and the ranges $`12 \le n \le 57`$ and $`58 \le n \le 180`$ and Theorem 1 are exact computations.

**Version 3** (28 December 2026, tag `fences-orbit-maximisers-v3`): the case $`n = 13`$, open in versions 1 and 2, is settled (Theorem 3, Section 6): every connected poset with many linear extensions is grown from a tree, two independent programs list them, and an exact comparison covers the disconnected posets. The Lean project moves to Lean 4.36.0.

**Version 2** (19 November 2026, tag `fences-orbit-maximisers-v2`): after an independent review by Codex, Theorem 2 is extended from $`n \ge 58`$ to $`n = 12`$ and $`n \ge 14`$ (new Lemma 3 and the comparison with $`Q + U`$ and $`R + U`$); Lemma 1 is credited as a case of the chain-partition bound (Pak 2021, Bochkov–Petrov 2020); the earlier MathOverflow answer is cited; the Figure 1 caption is corrected; every check exits nonzero on failure, `search.sh` and the Sage script compare the maximisers up to isomorphism, and the Lean mutants run under the mutation harness. The author used AI tools (Claude, Anthropic) in this work, as described in the paper's acknowledgement, and is responsible for its content.

## Contents

- `paper/`: `paper.tex` and `paper.pdf`.
- `verify/search.sh`: Theorem 1. Every poset on $`n \le 11`$ points from nauty's `genposetg`, $`e(P)`$ by dynamic programming over down-sets and $`\#\operatorname{Aut}(P)`$ by backtracking (`orbits.c`), maxima by `maxima.py`; the output is compared with `expected.txt` (poset counts match OEIS A000112), and `check_maximisers.py` checks every maximiser against Theorem 1 up to isomorphism.
- `verify/sage_g8.sage`: an independent recomputation of $`g(n)`$ and the maximisers for $`n \le 8`$ with Sage's own poset generator and counters, asserting agreement up to isomorphism. `describe.py` decodes a maximiser into its components.
- `verify/fences.py`: the exact best fence union for every $`n \le 200`$ against $`Q + U`$ and $`R + U`$ ($`n \le 57`$) and against Graham's bound $`(n - J(n))!`$, the brute-force checks of $`e(Z_{m}) = E_{m}`$, $`\#\operatorname{Aut}(Z_{m})`$, $`e(Q)`$ and $`e(R)`$, and the exact check of inequality (3).
- `verify/n13/`: Theorem 3. `run.sh` runs everything below in about a minute and a half and compares it with the paper. `grow.cpp` (C++ with nauty) and `second.py` (Python with networkx and numpy, no shared code) list the connected posets with many linear extensions on 12 and 13 points; `assemble.py` takes the exact maximum over all sums of components, from those lists and the 40 connected posets of largest $`f`$ for each size $`k \le 11`$ (`conn_top_k.txt`, made from the exhaustive search with `top40.py`: `genposetg k t c q | ../orbits | python3 -I top40.py`). `grow_mutants.sh` plants seven errors in `grow.cpp`, each rejected.
- `verify/recheck_fences.py`: an independent program (no shared code) for the same comparisons. `verify/mutants.toml` plants six errors in the two programs, each rejected (`python3 -I ../lean/scripts/mutate.py mutants.toml`).
- `lean/`: a Lake project pinned to Lean 4.36.0 and Mathlib. `lean/README.md` maps the results to Lean names; `SOURCE-SNAPSHOT.json` records the development commit and file hashes; `scripts/mutants.toml` plants 91 wrong changes, each rejected.

## Reproduce

```
cd verify
python3 fences.py                 # ALL PASS
python3 recheck_fences.py         # ALL PASS
PYTHON=python3 n13/run.sh         # ALL PASS; needs nauty, a C++17 compiler, networkx and numpy
./search.sh 11                    # needs nauty's genposetg on PATH and a C compiler; n = 11 takes a few minutes
sage sage_g8.sage                 # optional, needs SageMath
cd ../paper && latexmk -pdf paper.tex
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
python3 scripts/mutate.py scripts/mutants.toml    # 91 mutants, each rejected with a Lean error (compiles a mutated copy per mutant); log in mutation-validation.log
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
