# Which lists can be made equal by pairwise averages

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="Seven boxes per row, four rows. Arcs join the pairs averaged in each round of three moves. The pairs 1, 2, 3 with single −12 become −13, 2, 3 with single 16 after nine moves, each row rescaled by 2, 4 and 8."></p>

<p align="center"><b>A list of rationals can be made constant by pairwise averages exactly when, after translating its first entry to 0 and scaling to coprime integers z₁, …, zₙ,<br>the odd part of n divides z₁ + ⋯ + zₙ; for n = 3, exactly when the list is an arithmetic progression.</b><br><sub>Theorem of Coviello Gonzalez and Chrobak (2020) · a new constructive proof, formally verified in Lean · answers <a href="https://mathoverflow.net/q/421671">MathOverflow 421671</a></sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

A move replaces two entries of a list by two copies of their average. jh w asked on MathOverflow ([question 421671](https://mathoverflow.net/q/421671), 2022) which lists of rationals can be made all equal in finitely many moves. Lengths that are powers of two always can; Shi, Li, Johansson and Johansson showed that for every other length the generic real list cannot; three numbers can exactly when they are in arithmetic progression. An earlier note here, [five-numbers-many-averages](../five-numbers-many-averages), showed that five numbers can need arbitrarily many moves.

The answer was found first, in the language of microfluidic mixing graphs, by Coviello Gonzalez and Chrobak, [Towards a theory of mixing graphs: a characterization of perfect mixability](https://doi.org/10.1016/j.tcs.2020.09.007), *Theoret. Comput. Sci.* 845 (2020) 98–121 ([arXiv:1806.08875](https://arxiv.org/abs/1806.08875)). Their condition (MC), applied to the integers $`n z_i`$, is the divisibility below. What is new here is a different constructive proof and its Lean formalisation.

**Theorem** (Coviello Gonzalez and Chrobak 2020)**.** Let $`x \in \mathbb{Q}^n`$ be nonconstant, and let $`\delta > 0`$ generate the group spanned by the differences $`x_i - x_j`$. Put $`z_i = (x_i - x_1)/\delta`$, coprime integers with $`z_1 = 0`$.
- If $`n = 3`$, the list can be made constant if and only if its entries are in arithmetic progression.
- If $`n \ne 3`$, the list can be made constant if and only if the odd part of $`n`$ divides $`z_1 + \dots + z_n`$. Equivalently, the mean lies in $`x_1 + \delta\,\mathbb{Z}[1/2]`$.

For example $`(0,0,0,0,5)`$ has integer mean $`1`$ but cannot be made constant ($`z = (0,0,0,0,1)`$), while $`(40, 0, 32, 29, 29)`$ can ($`z`$ sums to $`-70`$). The solvable lists are dense, although for $`n`$ not a power of two the generic real list fails.

Necessity is the dyadic invariant. Sufficiency is constructive. A pairing step reduces to lists made of equal pairs; even lengths halve; five and six entries fall to a decreasing height. For odd $`n \ge 7`$, a path of averages around $`\mathbb{Z}/n`$ can be inverted by further averages, because $`2^r \equiv 1 \pmod n`$. The picture shows the resulting subtraction for $`n = 7`$. That gives $`x_i \leftarrow x_i + x_j - x_\ell`$ on pair values, and a binary Euclidean algorithm finishes.

Preprint v2, 30 December 2026 (v1: 29 December 2026); not peer reviewed. Version 2 credits the theorem to Coviello Gonzalez and Chrobak (2020), which v1 missed, and presents this note as a new proof; the mathematics, checks and Lean proof are unchanged. Zenodo: [doi:10.5281/zenodo.25798667](https://doi.org/10.5281/zenodo.25798667) (v1: [doi:10.5281/zenodo.25763098](https://doi.org/10.5281/zenodo.25763098)). Hexagon: [2612.11421](https://hexagonmath.org/2612.11421). Theorem 1 (both parts, every $`n`$) is formally verified in Lean 4; Corollary 2 (density) is not (`lean/`, standard axioms only). Prepared with AI assistance: OpenAI's Codex found the proof; Anthropic's Claude checked it line by line, wrote the Lean proof and the independent checks, and drafted the text (details in the paper's acknowledgement). The author is responsible for the content.

## What is checked, and how

| Part of the paper | Check |
|---|---|
| Theorem 1, both parts, for every $`n`$ (divisibility form, mean form, and $`n = 3`$) | **formalised in Lean 4 with Mathlib**, standard axioms only; 17 planted false variants all rejected |
| The construction | `verify/averaging.py` follows it and prints the moves; `verify/verify.py` replays 1,013,242 moves on 28,136 lists in exact arithmetic (`verify/checks.log`) |
| The criterion against brute force | `verify/recheck/recheck.py`, sharing no code with the solver, compares the criterion with exhaustive search for every small list of length 3 to 6, in both directions; three wrong criteria are rejected (`recheck/mutants.log`) |
| Every number in the text | `verify/examples.py` |

## Contents

- `paper/`: `note.tex` and `note.pdf`.
- `verify/`: the solver, its test suite and log, the independent recheck and the examples check.
- `lean/`: the formal proof. See `lean/README.md`.
- `visual.svg`: the picture above.

## Reproduce

Requirements: Python 3.10 or later (standard library only) and a LaTeX installation; for `lean/`, elan.

```
cd verify
python3 examples.py                # under a second
python3 verify.py                  # about a minute
python3 recheck/recheck.py         # about four minutes
cd ../paper && latexmk -pdf note.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
