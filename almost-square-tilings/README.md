# Tiling almost-squares with smaller distinct almost-squares

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/c7403d6bbbc7106e1780d8c34833854afcb0116f/assets/almost-squares.svg" width="760" alt="Almost-squares in almost-squares"></p>

<p align="center"><b>Which k × (k+1) rectangles split into smaller distinct ones: exactly 4, 10, 12, 14, 15, 18 and every k ≥ 20. Friedman's conjecture.</b><br><sub>Open problem settled · formally verified in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An almost-square is a $`k \times (k+1)`$ rectangle. Erich Friedman asked for which $`n`$ the $`n \times (n+1)`$ almost-square can be cut into almost-squares of distinct sizes, all smaller than $`n`$ (Math Magic, Problem of the Month, May 2012), and conjectured that every $`n \ge 20`$ works.

The answer: exactly when $`n \in \lbrace 4, 10, 12, 14, 15, 18\rbrace`$ or $`n \ge 20`$ (Theorem 1). The construction scales a perfect squared square and moves each cut line by an integer so that every square becomes an almost-square; one counting identity proves it correct and gives a parity lemma explaining why the squared square of side 112 reaches only even $`n`$ and the one of side 110 only odd $`n`$. Explicit tilings cover the remaining $`n`$ from 20 to 248, and an exhaustive search settles $`n \le 19`$.

Preprint v4, 19 November 2026 (v1: 8 October 2026), not peer reviewed. Zenodo: [doi:10.5281/zenodo.24375063](https://doi.org/10.5281/zenodo.24375063), identical to this folder at tag `almost-square-tilings-v4`. Hexagon: [2612.02599](https://hexagonmath.org/2612.02599). Friedman's list of solved problems credits the result. The author used an AI tool (Claude, Anthropic) in this work, as described in the paper's acknowledgements, and is responsible for its content.

**Version 2** (23 October 2026, tag `almost-square-tilings-v2`): expository revision of the paper (one sentence of Section 2 reworded). The results, programs and Lean files are unchanged from v1.

**Version 4** (19 November 2026, tag `almost-square-tilings-v4`), after an AI review by Codex (OpenAI): the paper says which small cases Friedman's 2012 table already reported and what is newly proved; the audit checks admissibility strictly (no zero-size or repeated pieces), recomputes each class's offset, and checks the six small tilings; `reproduce.sh` compares every search result with Theorem 1; the search's catalogue inputs are shipped in `verify/ref/`; the Lean mutants run on the mutation harness, with the collision mutant now deleting the hypothesis and a min → max mutant that had been a typo corrected. The theorem, its proof and the Lean statements are unchanged.

**Version 3** (23 October 2026, tag `almost-square-tilings-v3`): credits Giovanni Resta for the m = 34 almost-square packing, describes the C search's skyline rule exactly, `reproduce.sh` checks `SHA256SUMS`, and every script exits nonzero on a failure. The results and the Lean statements are unchanged.

## Contents

- `paper/`: `almost.tex`, `almost.pdf` and the figure sources `fig_*.tex`.
- `verify/`: the programs and data behind the finite parts of the proof. `bash reproduce.sh` checks `SHA256SUMS`, then runs `verify/audit.py` (a checker sharing no code with the programs that found the tilings) checks every explicit tiling and the six small ones cell by cell (distinct sizes from 1 to n − 1), every inflation at its first two scales, each class's offset recomputed from its shifts, and the coverage of $`20 \le n \le 20000`$; `src/frame.c` is the exhaustive search for $`n \le 19`$ and `verify/small_sat.py` a second, independent one (z3; the script runs it for $`n \le 18`$, and `python3 verify/small_sat.py 19` adds the last case in a few minutes). The audit samples the conditions of Lemma 4 at 300 scales; the Lean formalisation checks them for every scale. `reproduce.sh` compares every search result with Theorem 1 and every script exits nonzero on a failure or an unexpected or unknown verdict. `out/` holds the squared squares, the 128 inflation classes, the 151 explicit tilings and the six small ones; `SHA256SUMS` their checksums. `src/fill.py` and `verify/base_reach.py` are the z3 searches that produced the fixed-scale tilings (`out/reach`); `ref/` holds the catalogues of perfect squared rectangles and squares that `fill.py` reads, with their source and checksums in `ref/SOURCES.md` (the proof does not need them).
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0, about 2,650 lines, formalising Theorem 1 (for real rectangles and for unit cells), every lemma and proposition, the class data and coverage counts, Table 2 and the worked examples; the historical minimality facts the paper cites and the search's node count are not formalised (see `lean/README.md`). `lean/README.md` maps each result to its Lean name; `AlmostSquares/Audit.lean` prints the axioms (saved output: `lean/axiom-validation.txt`). **Trust note:** the impossibility for $`n = 16, 17, 19`$ is checked with `native_decide`, which relies on Lean's compiler as well as its kernel (one auxiliary axiom per case, `AlmostSq.noTiling_16._native.native_decide.ax_1_1` and likewise for 17 and 19, printed by the audit), because the kernel run needs more memory than a laptop has; these three cases are also settled by the two independent searches in `verify/`. Everything else is kernel-checked with the standard axioms. `scripts/mutants.toml`, run by `scripts/mutate.py`, plants 28 wrong changes and checks that Lean rejects each with an error in the mutated copy (`mutation-validation.log`). `SOURCE-SNAPSHOT.json` records the development commit and the hash of every file. The paper itself does not describe the formalisation.

## Reproduce

```
cd verify && bash reproduce.sh             # the finite checks; needs python3 and a C compiler (z3 optional)
cd ../paper && latexmk -pdf almost.tex
cd ../lean && lake exe cache get && lake build && python3 -I scripts/mutate.py scripts/mutants.toml
```

## Licence

The paper and figures are released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
