# The superdiagonals of the Mahonian triangle: a proof of Conjecture 15 of Claesson, Franklín and Steingrímsson

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The Mahonian triangle Iₙ(k) for n up to 8, with the main diagonal k = n and the superdiagonals k = n+1 and k = n+2 shaded"></p>

<p align="center"><b>x<sup>i</sup>S<sub>−i</sub> = S<sub>0</sub>C<sup>−i</sup> + P<sub>i</sub>/(1−x)<sup>i</sup>: each superdiagonal of the Mahonian triangle is the main diagonal divided by (xC(x))<sup>i</sup>, up to P<sub>i</sub>/(x<sup>i</sup>(1−x)<sup>i</sup>), with P<sub>i</sub> of exact degree 3i−2.</b><br><sub>Conjecture 15 of Claesson, Franklín and Steingrímsson (Electron. J. Combin. 30(4) (2023), P4.7), proved.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Let $`I_n(k)`$ be the number of permutations of $`[n]`$ with $`k`$ inversions and $`S_i(x) = \sum_n I_n(n-i) x^{n}`$ the generating function of the diagonal $`k = n - i`$. Claesson, Franklín and Steingrímsson proved $`S_i = (xC)^{i} S_0`$ for $`i \ge 0`$, with $`C`$ the Catalan generating function, and conjectured that above the main diagonal

```math
x^i S_{-i}(x) = S_0(x)\, C(x)^{-i} + \frac{P_i(x)}{(1-x)^i}, \qquad P_i \in \mathbb{Z}[x] \text{ of degree } 3i-2.
```

This note proves the conjecture, with an explicit formula for $`P_i`$ and its leading term $`(-1)^{i} x^{3i-2}`$ ($`i \ge 2`$). The Mahonian product is Euler's product times $`(1-q)^{-n}`$, corrected by $`\prod_{j>n}(1-q^j)^{-1} = 1 + q^{n+1}/(1-q) + O(q^{2n+2})`$. A three-term recurrence linking neighbouring diagonals, whose solution is singled out by the subdiagonals, gives the main term; single parts of the correction give the denominator $`(1-x)^{i}`$; the first two-part partition $`(n+1)+(n+1)`$ gives the leading term. The coefficient-level truncation for $`k < 2n+2`$ is in Mennen's 2010 note, credited in the paper.

Preprint v2, 17 December 2026 (v1: 25 November 2026), not peer reviewed. Version 2 replaces the proof of Lemma 3, which cited Lagrange inversion for Laurent series (Gessel 2016), by a direct recurrence argument, and the Lean formalisation now proves Lemma 3, so Theorem 1 holds in Lean with no hypothesis; the theorem and the formula for $`P_i`$ are unchanged. Zenodo: version 2 [doi:10.5281/zenodo.25337937](https://doi.org/10.5281/zenodo.25337937), identical to this folder at the tag `mahonian-superdiagonals-v2`; all versions [doi:10.5281/zenodo.24536365](https://doi.org/10.5281/zenodo.24536365) (v1: [doi:10.5281/zenodo.24536366](https://doi.org/10.5281/zenodo.24536366), tag `mahonian-superdiagonals-v1`). Hexagon: [2612.03541](https://hexagonmath.org/2612.03541).

AI use: the proof was found with Claude (Anthropic), which also wrote the verification programs and (with a subagent) the Lean formalisation; Codex (OpenAI) ran an independent literature search, a line-by-line check of the proof and the second verification program. In version 2 the direct proof of Lemma 3 and its Lean formalisation are by Claude Opus 5.5.

## Contents

- `paper/`: `superdiagonals.tex` (with `fig_mech.tex`) and `superdiagonals.pdf`.
- `verify/` (Python 3, standard library only). Each program exits nonzero if a claim fails.
  - `explicit_check.py`: the explicit formula for $`P_i`$ against $`(1-x)^{i}(x^{i}S_{-i} - C^{-i}S_0)`$ computed from Mahonian rows, $`i \le 8`$; degree $`3i-2`$; for $`i \ge 2`$ leading coefficient $`(-1)^{i}`$ and $`c_{i-2} = 1`$; $`P_1`$–$`P_4`$ equal the polynomials printed by Claesson, Franklín and Steingrímsson. Output `explicit_check.out`.
  - `recheck_codex.py`: an independent recheck sharing no code (all permutations to $`n = 8`$, all partitions to 35, Lemmas 2–4, $`P_i`$ for $`i \le 40`$). Output `recheck_codex.out`.
  - `mutants.toml` with `mutate.py`: ten false variants of the claims (including a changed coefficient of the printed P₃); every one is rejected.
- `lean/`: a Lean 4 project pinned to the Mathlib version it was checked with. It proves Lemmas 2, 3 and 4 and Theorem 1 (`theorem1`, with the explicit $`P_i`$, its degree $`3i-2`$ and leading coefficient) with no hypotheses, standard axioms only; the Mahonian numbers enter through their generating function. 14 false variants of the stated results are all rejected. `lean/README.md` maps the Lean names to the paper.

## Reproduce

```
cd verify
python3 explicit_check.py
python3 recheck_codex.py
python3 mutate.py mutants.toml
cd ../lean && lake exe cache get && lake build && lake env lean CheckClaims.lean
cd ../paper && latexmk -pdf superdiagonals.tex
```

The programs take under a minute each; the Python mutation suite about two minutes. The Lean mutation suite: `cd lean/scripts && python3 mutate.py mutants.toml` (about 5 minutes).

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
