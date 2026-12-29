# Polyomino rectangles: no for 8, 10 and 16 cells, yes for 9 and 11

<!-- visual:start -->
<p align="center"><img src="visual.png" width="760" alt="A 104 by 108 rectangle tiled by the 1,248 hole-free nonominoes, one of each, in five pastel colours with dark piece outlines."></p>

<p align="center"><b>One copy of every hole-free n-omino tiles no rectangle for n = 8, 10 or 16 (checkerboard imbalances add up to 2 mod 4),<br>and tiles a rectangle for n = 9 and 11, with every possible rectangle found. Above: the 1,248 nonominoes in 104 × 108.</b><br><sub>Partial progress on <a href="https://mathoverflow.net/q/378923">MathOverflow 378923</a> · parity argument in Lean · 25 tilings and the side counts checked by independent programs</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Can one copy of every hole-free $`n`$-omino tile a rectangle? On [MathOverflow 378923](https://mathoverflow.net/q/378923) (Ralph Morrison, 2020) the answer is yes for $`n = 1, 2, 5, 7`$, no for $`n = 3, 4, 6`$ by a parity argument, and no for $`n \ge 17`$ by cavity arguments in the answers (Stanley, Budd, Lehner; $`n = 17`$ by Hoffman's computer count). The cases $`8 \le n \le 16`$ were open.

**Theorem 1.** For $`n = 8`$, `10` and `16` the answer is no.

The reason is the checkerboard count that rules out 4 and 6. A placed piece covers $`\pm c(P)`$ more black than white squares; for even $`n`$ every $`c(P)`$ is even and the rectangle is balanced, so $`\sum c(P)`$ must be a multiple of 4. Over all hole-free $`n`$-ominoes the total $`S(n)`$ is

| n | 8 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|
| pieces | 363 | 4,460 | 58,937 | 805,475 | 11,230,003 |
| S(n) | 278 | 4,010 | 59,248 | 886,436 | 13,329,078 |
| S(n) mod 4 | **2** | **2** | 0 | 0 | **2** |

**Theorem 2.** With $`w \le L`$, the 1,248 hole-free 9-ominoes tile the $`w \times L`$ rectangle exactly when $`wL = 11{,}232`$ and $`w \ge 8`$ (19 rectangles), and the 16,094 hole-free 11-ominoes exactly when $`wL = 177{,}034`$ and $`w \ge 11`$ (6 rectangles).

Each of the 25 rectangles is a file of labels in `verify/tilings/`. The other rectangles of the right area are too narrow for the staircase piece, except $`6 \times 1872`$ for $`n = 9`$. There, count the cells along the two long sides: a placement that leaves free regions whose sizes are not multiples of 3 cannot occur, and the most side cells the allowed placements give add up to 3,725, short of the 3,744 needed.

**Corollary.** For $`n = 12`$ the only rectangle still possible is $`12 \times 58{,}937`$; for $`n = 14`$, $`7 \times 1{,}610{,}950`$ is impossible.

So the answer is yes for $`n = 1, 2, 5, 7, 9, 11`$ and no for $`3, 4, 6, 8, 10, 16`$ and $`n \ge 17`$. Open: $`n = 12`$ (one rectangle left), 13, 14, 15.

Preprint v2, 29 December 2026 (v1: 10 October 2026), not peer reviewed. Version 2 adds Theorem 2 and the corollary. The parity argument is formally verified in Lean 4 (`lean/`, standard axioms only) for any pieces and any placements; the totals $`S(n)`$ are its hypotheses, computed by two independent enumerations that both reproduce OEIS A000104, A000105 and A001168 for $`n \le 16`$. The tilings and side counts of version 2 are computations, checked twice by programs that share no code; they are not in Lean. The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found the 25 tilings, the band lemma and the side counts; Anthropic's Claude (Opus 5.5) ran the enumerations, checked everything with independent programs, wrote the Lean and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf`, the figures `fig_pieces.tex` (generator `make_fig.py`) and `fig_tiling9.pdf` (generator `make_fig9.py`).
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0; `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, `scripts/mutants.py` runs 8 mutation tests. Covers Theorem 1's argument only.
- `verify/` (Theorem 1):
  - `parity.c`: Redelmeier enumeration of fixed $`n`$-ominoes with a hole test, checkerboard imbalance and stabiliser size; Burnside weights give the free counts and $`S(n)`$.
  - `check.py`: builds `parity.c`, checks the counts against OEIS, recomputes $`n \le 10`$ in pure Python, checks the table, the figure's octominoes and the sign choices where the count is silent; each claim has a mutant (three broken C builds and a Python one).
  - `recheck/grow.c`, `recheck/recheck.py`: an independent enumeration (free pieces grown level by level in a hash table) that recomputes every count and $`S(n)`$; a stripe-colouring mutant is caught.
- `verify/` (Theorem 2 and the corollary):
  - `tilings/`: the 25 tilings, `n-WxH.txt`, $`H`$ lines of $`W`$ labels; equal labels mark one piece.
  - `v2-codex/`: the finder's checks. `check.py` checks one tiling against its own inventory; `six_bound.py` and `bound.cpp` (with `table.cpp`) compute the side counts; `audit.c` re-audits each tiling against `../parity.c`; `verify.py --native` runs them all (log in `verify-native.log`). Only the two include paths were changed for this layout.
  - `v2-recheck/`: an independent recheck sharing no code with `v2-codex/`. `claude_check_tiling.py` checks a tiling against its own enumeration; `band6.py` recomputes the $`6 \times 1872`$ bound; `side.c` (from `recheck/grow.c`) recomputes the $`n = 12`$ and 14 side counts and the narrowest-strip bound; `recheck_v2.py` runs everything and six mutants (log in `recheck-v2.log`).

## Reproduce

```
cd verify && python3 check.py --full            # about 3 minutes; without --full stops at n = 14
cd recheck && python3 recheck.py --full         # about 5 minutes, 630 MB at n = 16
cd ../v2-codex && python3 verify.py --native    # about 15 seconds; C and C++17 compilers
cd ../v2-recheck && python3 recheck_v2.py       # about 1 minute
cd ../../paper && latexmk -pdf note.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
