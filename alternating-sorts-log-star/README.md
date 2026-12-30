# Alternating lexicographic sorts of a random binary matrix

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A random 20 by 20 binary matrix and the five sorts that take it to a fixed point: rows sorted, columns sorted, rows sorted, columns sorted, rows sorted. A block of leading zeros grows in the top left at each step."></p>

<p align="center"><b>Sorting the rows, then the columns, then the rows again of a random n × n binary matrix stops after 2 log* n + O(1) sorts on average.</b><br><sub>Answers MathOverflow question 513971 (2026), in the stronger form E|T − 2 log* n| = O(1)</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Sort the rows of a binary matrix into lexicographic order, then its columns, then its rows, and so on, until both
directions are sorted; let T be the number of sorts. MathOverflow question 513971 (Arlo, 5 August 2026) asks how the
mean μ<sub>n</sub> of T grows for a uniformly random n × n matrix. A comment there predicted 2 log* n + O(1) and said a
proof looked harder than expected.

- **Theorem.** For an n × n matrix of independent fair bits, E|T − 2 log* n| = O(1). In particular
  μ<sub>n</sub> = 2 log* n + O(1).

After one sort, the rows that are zero on the first few columns form a block whose other entries are still independent
fair bits. Its transpose, about log N by N, runs its own sorting process two steps behind the parent, so each level of
this recursion costs exactly two sorts, and there are log* n + O(1) levels.

Preprint v1, 30 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25789419](https://doi.org/10.5281/zenodo.25789419). Hexagon: [2612.12207](https://hexagonmath.org/2612.12207).
Prepared with AI assistance: the proof and the Lean formalisation were found and written by OpenAI's Codex, and checked
by Anthropic's Claude, as described in the paper's declaration.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| The whole theorem, every lemma and both probability estimates | **formalised in Lean 4 with Mathlib**, standard axioms only, no `sorry`; the definitions follow the question (`lean/LeanProofs/SortTime/Definitions.lean`) |
| Lemmas 2 and 3, inequality (2), the coupling (Lemma 5), the square reduction (Section 7) | tested by `verify/independent/check_sort.py`, which shares no code with the proof's own scripts: every matrix with mN ≤ 12, then 356 random rectangles and 833 random squares that meet the hypotheses |
| μ<sub>1</sub>, …, μ<sub>4</sub> | exhaustive count, `verify/independent/exact_dist.py`; matches the values in the question |
| Lean statements | 10 deliberately false variants of the stated theorems are each rejected (`lean/scripts/mutants.toml`) |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/independent/`: `check_sort.py` (pure Python) and `exact_dist.py` (with `sortsim.py`, NumPy), with their outputs.
- `verify/route/`: the proof as first written (`proof.md`) and the scripts that accompanied it (`explore.py`,
  `check.py`, `extra_checks.py`, NumPy), with their outputs.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce

Requirements: Python 3.10 or later with NumPy (3.11 or later for `mutate.py`), Lean via `elan`, and a LaTeX installation.

```
cd verify/independent
python3 check_sort.py && git diff --exit-code check_sort.txt     # about one minute
python3 exact_dist.py | diff - exact_dist.txt                    # a few seconds
cd ../route && python3 check.py | diff - checks.txt
cd ../../lean && lake exe cache get && lake build                # see lean/README.md
lake env lean CheckClaims.lean                                   # standard axioms only
cd scripts && python3 mutate.py mutants.toml                     # 10 of 10 rejected
cd ../../paper && latexmk -pdf note.tex
```

## Licence

Paper: CC BY 4.0. Code: MIT. See the repository root.
