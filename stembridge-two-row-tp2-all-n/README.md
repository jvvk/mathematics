# Two-row monomial immanants are nonnegative on TP₂ matrices

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A permutation of cycle type (5,2) is multiplied by a transposition joining its two cycles, giving a 7-cycle; the change in weight is a 2 by 2 minor of the matrix, nonnegative on TP2 matrices when the two coloured arrows do not cross; a charging argument sends the weight of each n-cycle to permutations of type (a,b), none overpaid"></p>

<p align="center"><b>Stembridge asked in 1992 whether nonnegative 2 × 2 minors are enough to make a two-row monomial immanant nonnegative. They are, for every two-row shape and every n. The proof is a charging argument, and its main case, a > b ≥ 2, is formalised in Lean 4.</b><br><sub>Stembridge, Some conjectures for immanants, Canad. J. Math. 44 (1992), Question 2.9.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For a two-row shape $`\lambda=(a,b)`$ with $`a>b`$ and $`n=a+b`$, the monomial immanant is
$`\phi^{(a,b)}[A] = ab\,S_{a,b}(A) - n\,C_n(A)`$, where $`S_{a,b}`$ sums the weights $`\prod_i a_{i\sigma(i)}`$ of
permutations of cycle type $`(a,b)`$ and $`C_n`$ those of $`n`$-cycles. Stembridge asked in 1992 (Canad. J. Math.
44, Question 2.9) whether $`\phi^\lambda[A]\ge 0`$ whenever every minor of A of order at most ℓ(λ) is nonnegative.

**Theorem.** For every partition λ with at most two rows, $`\phi^\lambda[A]\ge 0`$ for every real matrix A whose
entries and 2 × 2 minors are all nonnegative.

The proof is a charging argument. In a multiplicative parametrisation of TP₂ matrices each permutation weight is a
monomial. Each n-cycle with a marked vertex splits its weight into portions along two trajectories, and each portion
is sent by the switch-and-rewind map of Ganesh and Nguyen to a permutation of type (a,b) with a marked vertex on
each cycle. A nesting property of the rectangles swept by the switches shows that no recipient receives more than
its own weight. One-row shapes are trivial and rectangles (a,a) are Stembridge's; the argument covers every
a > b ≥ 1, the hooks b = 1 included (settled earlier by Dong, Wu and Gao). The theorem is formalised in Lean 4
for a > b ≥ 2, and the hooks in the marked form (`lean/`).

Preprint v1, 13 December 2026; not peer reviewed; open problem solved (Stembridge's Question 2.9 for two-row
shapes). Also Hexagon preprint [2612.01525](https://hexagonmath.org/abs/2612.01525). Zenodo: [doi:10.5281/zenodo.25151240](https://doi.org/10.5281/zenodo.25151240), which holds this folder at the tag
`stembridge-two-row-tp2-all-n-v1`. The earlier partial result (n ≤ 8, rank two, the rank-one layer) is in
[`stembridge-two-row-tp2`](../stembridge-two-row-tp2/), [doi:10.5281/zenodo.24756558](https://doi.org/10.5281/zenodo.24756558).

AI use: Codex (OpenAI) found the charging proof, given the earlier results and failed routes and the paper of
Ganesh and Nguyen, and refereed the paper and checked the fixes. Claude (Anthropic) led the work, checked every
step of the proof by hand, wrote the Python audit, the Lean formalisation and its mutation suite, and wrote the
paper. The C++ audit was written separately from the Python one. The author is responsible for the content.

## Contents

- `visual.svg`: the figure above.
- `paper/`: `main.tex`, `main.pdf`.
- `lean/`: Lean 4 formalisation, `stembridge_two_row` in `LeanProofs/Stembridge/Density.lean`; standard axioms
  only; 13 planted false statements, all rejected. Result-to-name map in [`lean/README.md`](lean/README.md).
- `verify/` (Python 3.10 or later; `audit_cpp.py` also needs a C++17 compiler; run from `verify/`):
  - `audit.py N [1]`: exhaustive check, for every (a,b) with a > b ≥ 2 and n ≤ N (with `1`, also the hooks), of
    feasibility, the bijection between (source, time) and (target, eligible time), reconstruction, the sandwich,
    nesting, the weight relations, and the marked-object sum against a direct evaluation at rational points.
    `audit_n8.log` is `audit.py 8`, `audit_hooks.log` is `audit.py 7 1`.
  - `audit_cpp.py`: the separately written C++ audit, n = 5..9, embedded and compiled on run; `audit_cpp.log`.
  - `independent.py`: direct counts by brute force, compared with the C++ audit; `independent.log`.
  - `run_mutants.py` with `mut_*.py`: eight planted errors in the Python audit, each must be caught.

## Reproduce

```
cd verify
python3 -I audit.py 8
python3 -I audit.py 7 1
python3 -I audit_cpp.py
python3 -I independent.py
python3 -I run_mutants.py
cd ../lean
lake exe cache get && lake build && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
The Lean folder vendors Apache-2.0 modules; see `lean/NOTICE` and `lean/LICENSES`.
