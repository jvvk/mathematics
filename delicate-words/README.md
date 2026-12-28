# Words that stay delicate under many changes

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three kinds of words. No overlaps: two rows of sixteen binary digits that differ in four shaded places. No cubes: a long bar with a part of 480 letters highlighted. No squares: a long bar with a part of 1082 letters highlighted."></p>

<p align="center"><b>Can a word without repetitions be so fragile that every small change creates one? Without overlaps: yes, for any number of changes. Without cubes or squares: no.</b><br><sub>Answers Question 21 of Przybocki, Electronic J. Combinatorics 29(3) (2022), P3.7</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A *square* is a word uu, a *cube* is a word uuu, and an *overlap* is a word axaxa, where a is a letter and x a word, possibly empty. A
nonempty word without squares is *k-delicate* if changing between 1 and k of its letters always creates a square, and similarly for cubes
and overlaps. Przybocki asked in 2022 whether finite k-delicate words exist for every k in three families.

- **Theorem 1, overlap-free binary words: yes.** For r ≥ 3, every other overlap-free word of length 2^r differs from the first 2^r
  letters of the Thue–Morse word in at least 2^(r−2) places, and one of them differs in exactly that many.
- **Theorem 2, cube-free binary words: no.** Every nonempty cube-free binary word can be turned into another one of the same length by
  changes inside an interval of at most 480 letters.
- **Theorem 3, square-free words over three letters: no.** Every nonempty square-free word over three letters has another one of the
  same length that differs from it in at most 1082 places.

The constants 480 and 1082 are what the counting gives and are surely far from best possible.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25716744](https://doi.org/10.5281/zenodo.25716744), identical
to this folder at tag `delicate-words-v1`. Hexagon: [2612.10301](https://hexagonmath.org/2612.10301). Prepared with AI assistance.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1 | **formalised in Lean 4 with Mathlib**, standard axioms only |
| Theorems 2 and 3 | **formalised in Lean 4 with Mathlib**. The finite checks on graphs with up to six million states run as compiled code (`native_decide`: six runs for Theorem 2, nine for Theorem 3), so these two proofs also rely on the Lean compiler |
| The finite estimates, Propositions 7 and 10 | also by separate programs that share no code with the Lean proof |
| Every numerical inequality in Sections 6 and 7 | exact fractions |
| Theorem 1 for r = 3 to 6, also for blocks without their first or last letter | a program that lists all overlap-free words of these lengths |

## Contents
- `paper/`: `delicate.tex` and `delicate.pdf`.
- `verify/`: `overlapfree_distance.py`, `cubefree_estimates.py`, `squarefree_estimates.cpp` and `constants.py`, each with its output in a
  `.txt` file. The files `mutants*.toml` hold planted errors that the programs reject.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce
Requirements: Python 3.10 or later, numpy for one program, a C++20 compiler and a LaTeX installation. All of it takes about a minute.
The program for square-free words needs about 3 GB of memory.

```
cd verify
python3 -I overlapfree_distance.py 6 | diff - overlapfree_distance.txt
python3 -I constants.py | diff - constants.txt
python3 cubefree_estimates.py                       # ends with OK
c++ -O3 -std=c++20 -o squarefree squarefree_estimates.cpp && ./squarefree | diff - squarefree_estimates.txt
cd ../paper && latexmk -pdf delicate.tex
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
