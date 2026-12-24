# Two conjectures of Alanazi and Saikia on restricted overpartitions modulo powers of 7 and 13

<!-- visual:start -->
<p align="center"><b>P<sub>13,2</sub>(4·13<sup>k</sup>m − 1) is divisible by 13<sup>k</sup>, and P<sub>7,4</sub>(4·7<sup>k</sup>m − 1) by 7<sup>1+⌊k/2⌋</sup>, for all k, m ≥ 1. Neither exponent can be raised.</b><br><sub>Two published conjectures proved · the final induction is formalised in Lean 4, the modular forms are not</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="verify">code</a> · <a href="lean">Lean (part)</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

An overpartition of n is a partition of n in which the first occurrence of each part size may be overlined. Let $`P_{\ell,\mu}(n)`$ count those with no part divisible by ℓ and no overlined part divisible by μ. Alanazi and Saikia ([arXiv:2612.27900](https://arxiv.org/abs/2612.27900), Conjectures 7.1 and 7.2) conjectured the two families of congruences above.

- **Theorem 1.1.** Both conjectures hold for all k, m ≥ 1.
- **Theorem 1.2.** For every k, some m gives exactly the power stated, so the exponents are best possible.

The numbers are the coefficients of $`g, Ug, U^2g, \dots`$ for one modular function g, where U keeps every p-th coefficient. The paper writes U as an infinite matrix of blocks on an explicit family of modular functions. A trace argument controls the blocks far to the right, a recurrence of length p controls the rows far down, and the remaining corner is a finite computation: a 48 × 48 matrix modulo 13³ and a 120 × 120 matrix modulo 7³. Modulo p only the first block A survives. For 13 it is 0, so every step gains a factor 13. For 7 only its square is 0, so a factor 7 is gained every two steps.

Preprint v1, 22 December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25525569](https://doi.org/10.5281/zenodo.25525569), identical to this folder at tag `restricted-overpartitions-v1`. Hexagon: [2612.05976](https://hexagonmath.org/2612.05976). The author used AI tools in this work. Codex (OpenAI, model gpt-6.3-astra) found the proof of Theorem 1.1 and the first version of the computation, first computed the cycle of vectors behind Theorem 1.2, and refereed the draft. Claude (Anthropic, Opus 5.5 and Opus 5.6) wrote the independent second program, checked the argument line by line, proved Theorem 1.2, and wrote the Lean files and the paper. The author is responsible for its content.

## What is checked, and how

| Part of the proof | Check |
|---|---|
| Sections 2 to 4 and Lemma 6.1 (modular forms) | proved in the paper; numerical tests in `verify/modularity_checks.py`; not formalised |
| Section 5 (finite computation, Theorem 1.1) | two programs, the second written without reading the first; the results agree |
| Section 6, and Theorem 1.1 from it | Lean 4, with the results of Sections 2 to 5, Lemma 6.1 and the recurrence (6.2) as hypotheses |
| Theorem 1.2 | computed by the second program only; its predictions agree with 200 directly computed values |

## Contents

- `paper/`: `overpartitions.tex` and `overpartitions.pdf`.
- `verify/`:
  - `program1.py` (with `small.py`): the finite computation of Section 5, by Codex. Standard library only. Output in `program1_output.txt`.
  - `program2.py`: the same computation, by Claude, together with the computation for Theorem 1.2 and an exact check of Lemma 6.1. It compares its matrices with `program1_output.txt`. Output in `program2_output.txt`.
  - `program2_mutants.toml`, run by `mutate.py`: 14 planted errors, each of which must make `program2.py` fail. Summary in `mutation_output.txt`.
  - `exactness_direct.py`: compares the residues predicted by the proof of Theorem 1.2 with 200 values computed from the eta quotient.
  - `modularity_checks.py`: numerical tests of cusp orders, weights and characters.
  - `small_values.py`: every value quoted in the introduction.
- `lean/`: Lean 4.36.0 and Mathlib v4.36.0. `lean/README.md` lists the hypotheses and maps them to the paper.

## Reproduce

Python 3.11 or later with `numpy`, `mpmath` and `python-flint`.

```
cd paper && latexmk -pdf overpartitions.tex
cd ../verify
python3 program1.py                              # seconds
python3 program2.py                              # seconds
python3 exactness_direct.py                      # seconds
python3 small_values.py                          # seconds
python3 modularity_checks.py 13                  # about two minutes; likewise with 7
python3 -I mutate.py program2_mutants.toml       # optional: 14 planted errors, about a minute
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
