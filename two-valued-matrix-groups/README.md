# A group of two-valued matrices that needs more letters than rows

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Three kinds of vector on a four by four grid: a single 4, a pattern of plus and minus signs, and all plus signs. A matrix of order three cycles them."></p>

<p align="center"><b>A group of 64 × 64 matrices with all entries ±1/4 that does not embed in S<sub>64</sub>. It embeds in S<sub>m</sub> exactly when m ≥ 96.</b><br><sub>Answers a question of Philip Weiss, <a href="https://mathoverflow.net/q/516032">MathOverflow 516032</a></sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let G be a group of real n × n matrices under multiplication, n ≥ 2, and suppose every entry of every matrix in G is one of two fixed
numbers. The identity of G may be a singular matrix. Must G be isomorphic to a subgroup of the symmetric group S_n?

- **Theorem 1.** No. There is a group of 64 × 64 matrices, with all entries ±1/4, that embeds in S_m if and only if m ≥ 96.
- **Theorem 2.** Yes for every prime n, and for every n with 2 ≤ n ≤ 8.

For non-negative entries the answer is always yes, by a theorem of Flor (1969). The smallest n for which the answer is no is not known.
It is a composite number between 9 and 64.

Preprint v1, 28 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25728488](https://doi.org/10.5281/zenodo.25728488). Hexagon: [2612.10599](https://hexagonmath.org/2612.10599).
Prepared with AI assistance, as described in the paper's acknowledgement.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1 | proved in the paper and **formalised in Lean 4 with Mathlib**, standard axioms only |
| Theorem 2, primes | proved in the paper and in Lean |
| Theorem 2, the cases left for n = 6 and n = 8 | **proved in Lean only**; the paper lists the cases and does not give the argument |
| Flor's theorem | cited; its two-valued case is also in Lean |
| The matrices of Theorem 1, the table in Section 4, the example for n = 8 | recomputed by the programs in `verify/` |
| The number 96 | also by a GAP search through all subgroups of index at most 64, for the subgroup K₀ of Section 4 |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: `check64.py` tests the counterexample and plants four errors in it, all rejected. `short_bound.py` tests the steps of the lower
  bound. `paper_numbers.py` recomputes the numbers printed in the paper. `run_all.sh` runs these, and `expected.txt` is its output.
  `lowindex.g` is the GAP search, with input `gens.g` and output `gap64.txt` and `gap96.txt`.
- `lean/`: the formal proof. See `lean/README.md`.

## Reproduce

Requirements: Python 3.10 or later with numpy, and a LaTeX installation. GAP is needed only for the last check.

```
cd verify && ./run_all.sh | diff - expected.txt      # a few seconds
cd ../paper && latexmk -pdf note.tex
cd ../verify && echo 'LIM:=64;;' > lim.g && gap -q -o 4g lim.g lowindex.g      # a few minutes; LIM:=96 is the control
```

For the Lean proof see `lean/README.md`.

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
