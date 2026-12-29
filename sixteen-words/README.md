# The exact growth rate of binary subsequence covers

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/97c3ad8bc715004adbf4efa8b734cd4453ae1ef3/assets/sixteen-words.svg" width="760" alt="The exact growth rate of binary subsequence covers"></p>

<p align="center"><b>Deleting a third of the bits of every binary string leaves (2^(5/3)/3)^(n+o(n)) different strings at best: the counting lower bound from 2013 is the truth, and 15 &le; H(15,5) &le; 16.</b><br><sub>Open problem solved (growth rate) · rate theorem formally verified in Lean · H(15,5) by certified computation</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

From every binary string of length $`n = 3k`$ delete $`k`$ bits, choosing the deletions so that as few distinct strings of length $`2k`$ remain as possible ([MathOverflow 142857](https://mathoverflow.net/q/142857), 2013). Write $`H(n, n-m)`$ for the least number of words of length $`m`$ such that every word of length $`n`$ contains one of them as a subsequence. The 2013 thread showed that $`\alpha = \lim H(3k,k)^{1/(3k)}`$ exists and lies between `2^(5/3)/3 ≈ 1.0583` (counting) and `17^(1/15) ≈ 1.2079` (a 17-word cover); version 1 of this note lowered the upper bound to `16^(1/15) < 1.2031`.

**Theorem.** For $`1 \le m \le n`$, with $`g(r) = (1+r)^m (1-r)^{n-m}`$,

```math
g(r) \le H(n, n-m) \le 8mn^2(n+1)\max_{0\le r\le 1} g(r) + 1 \qquad (0 \le r \le 1).
```

So $`(32/27)^k \le H(3k,k) \le 144k^3(3k+1)(32/27)^k + 1`$ and **$`\alpha = 2^{5/3}/3`$**, the counting bound. For any deleted fraction $`x < 1/2`$ the count is $`(2x^x(1-x)^{1-x})^{n+o(n)}`$.

**Theorem.** $`15 \le H(15,5) \le 16`$. The sixteen words

```
0000000000 0000000011 0000111110 0011001100 0011111111 0110000110 0110101001 0111110000
1000001111 1001010110 1001111001 1100000000 1100110011 1111000001 1111111100 1111111111
```

cover length 15 (none can be dropped), and no fourteen words do. Whether fifteen suffice is open.

Preprint v2, 29 December 2026 (v1: 10 October 2026); not peer reviewed. Zenodo: [doi:10.5281/zenodo.25760071](https://doi.org/10.5281/zenodo.25760071). Hexagon: [2612.11362](https://hexagonmath.org/2612.11362). Version 2 adds the exact growth rate for every $`m \le n`$ and the lower bound $`H(15,5) \ge 15`$. Both bounds on $`H(n, n-m)`$ and the value of $`\alpha`$ are formally verified in Lean 4 (`lean/`, standard axioms only), following the paper's proof; the 16-word cover and $`H(15,5) \ge 15`$ are finite computations, each checked by two programs that share no code. Prepared with AI assistance: OpenAI's Codex found the proof of the upper bound and the search for $`H(15,5) \ge 15`$, and a separate Codex session checked both; Anthropic's Claude recast the proof, wrote the Lean proof and drafted the text (details in the paper's acknowledgement). The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf`, the figure `fig_splice.tex`.
- `lean/`: a Lake project pinned to Lean 4.36.0 and Mathlib v4.36.0. `LeanProofs/DeletionCover.lean` (blocks, Fekete, version 1's bound), `LeanProofs/DeletionRate.lean` and `LeanProofs/DeletionRate/` (the theorem above); `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, `scripts/mutants.toml` holds 13 mutation tests.
- `verify/`:
  - `verify15.py`: checks the 16-word cover over all $`2^{15}`$ strings, and that each of the 16 single-word deletions fails (pure Python).
  - `cover.py`, `cover_sym.py`: the CP-SAT searches of version 1; `sym15.log` (symmetric optimum 16), `asym15.log`, `run18.log`.
  - `check.py`: the rates and orbit structure stated in version 1, with four mutants.
  - `recheck/recheck_sym.py`: an independent check of the cover and of the symmetric optimum (Glucose via PySAT), with the DRAT proof `sym15.drat.gz`.
  - `h15/`: the two independent exhaustive searches showing $`H(15,5) \ge 15`$, with their logs (`h15/README.md`).

## Reproduce

```
cd verify
python3 verify15.py && python3 check.py
cd h15 && clang++ -std=c++17 -O3 -mcpu=native split.cpp -o split && ./split 12 280 0 1 r12.log   # seconds
#   the size-14 runs (about 40 minutes per half) are in h15/README.md
cd independent && clang++ -std=c++17 -O3 -mcpu=native independent.cpp -o independent && ./independent 12 0 1
cd ../../../paper && latexmk -pdf note.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
