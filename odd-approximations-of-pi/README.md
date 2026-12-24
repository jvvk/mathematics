# An elementary inequality whose optimal constant depends on the odd rational approximations of π

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="The small divisors of the transfer function: spikes at odd near-multiples of 2π such as 333, none at the even 710"></p>

<p align="center"><b>The best constant c* in |Σ x<sub>k</sub>e<sup>ik</sup>|² ≤ (c + n/4) Σ x<sub>k</sub>² is finite exactly when Σ q<sub>r+1</sub>/q<sub>r</sub>³ over the odd denominators of 1/(2π) converges.</b><br><sub>New partial result · partly formally verified in Lean 4</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

For non-negative reals $`x_1, \dots , x_n`$, [MathOverflow 354383](https://mathoverflow.net/q/354383) (2020, no accepted answer) asks whether $`|\sum_{k\le n} x_k e^{ik}|^{2} \le (2 + n/4) \sum x_k^{2}`$ for every $`n`$. Let $`c^*`$ be the best constant in place of 2.

Earlier answers already had a lot. WimC (comment, December 2019) and Andreas ([Math.SE 3486966](https://math.stackexchange.com/q/3486966), January 2020) identified the extremal weights $`\max(\cos(k+\theta ), 0)`$. Andreas also observed the value 1.0466 numerically and gave the bound $`n/4 + 1.54`$ for $`n \le 10^9`$. Ivan Meir proved the matching upper bound by Cauchy–Schwarz on MathOverflow (March 2020), and Aleksei Kulikov gave the same argument in the continuous setting. Sangchul Lee found the extremal weights again on [Math.SE 5124924](https://math.stackexchange.com/q/5124924) (February 2026). In the accepted answer there, the user Conrad proved the bound at the continued-fraction denominators of $`1/(2\pi )`$ and related the question to the irrationality exponent of π.

This note decides exactly when $`c^*`$ is finite, and bounds it:

- $`c^*`$ is the oscillation of the solution of a cohomological equation over the rotation by one radian (Theorem A).
- For every irrational rotation, $`c^* < \infty`$ if and only if $`\sum q_{r+1}/q_r^{3} < \infty`$, the sum running over the **odd** continued-fraction denominators (Theorem B). Even denominators are harmless, and the parity cannot be dropped (Remark 5.1).
- For π: $`1.0466327 \le \max_{n \le 10^{3050}} E_n \le 1.0466384`$ (Theorem C), so in particular $`c^* \ge 1.0466327`$. This is consistent with the value 1.0466 observed by Andreas.
- For the original constant 2 there are two tests, neither exhaustive. The inequality with constant 2 holds for all $`n`$ if the odd-denominator series beyond the 3000 certified terms is at most 0.73 (Theorem D). It fails if any odd denominator has $`q_{r+1} \ge 2\pi q_r(q_r^{2}-4)`$ (Theorem E).

Deciding either alternative for π needs rational-approximation information at exponent 4, beyond what is known (the best bound on the irrationality measure is about 7.1). So the question stays open. Theorem B decides finiteness of $`c^*`$ exactly; for the constant 2, Theorems D and E give a sufficient condition and an obstruction, not an equivalence.

Preprint v1, 30 November 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.24695898](https://doi.org/10.5281/zenodo.24695898), identical to this folder at tag `odd-approximations-of-pi-v1`. Hexagon: [2612.05639](https://hexagonmath.org/2612.05639). Part of the argument is formally verified in Lean 4 (`lean/`, standard axioms only). This covers the reformulation, the Fourier expansion, the bound $`E_n \le B_J + n T_J`$, Theorem E(1) with its failure criterion, and the Fourier-side halves of Theorem B; `lean/README.md` lists what is not formalised; the 3000-term interval certificate is in `verify/`, with an independent recheck. The author used AI tools (Claude, Anthropic, for the analysis, code, Lean and text; Codex, OpenAI, which first obtained the lower bounds of Theorem E and the implication (2)⇒(4) of Theorem B, and audited the certificate) and is responsible for the content.

## Contents

- `paper/`: `oddpi.tex` and `oddpi.pdf`; `make_fig_En.py`, `make_fig_bm.py` and `make_visual.py` draw the figures.
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0. `lean/README.md` maps each result to its Lean name and lists what is not formalised. `CheckClaims.lean` prints the statements and axioms. `scripts/mutants.toml` (run by `scripts/mutate.py`) holds 41 changes to statements and definitions, each of which must stop the build. Forty are false claims; one (a lower bound extended from odd to all $`j`$) is of unknown truth and is kept as a check that the proof uses oddness. `axiom-validation.txt`, `build-validation.log` and `mutation-validation.log` record the isolated build.
- `verify/`:
  - `certify.py` (SageMath, MPFI interval arithmetic; every advertised bound is an assertion): the 3000 guaranteed partial quotients of $`1/(2\pi )`$, $`B_J`$ for $`J = 200001`$, the dyadic and range-lemma tails, and the ranges $`n \le 10^{3061}`$ (constant 2) of Theorem C.
  - `constant.py` (SageMath, with assertions and outward decimal rounding): the enclosure $`\operatorname{osc}(g_{601}) \le 1.046634831`$, the tail above mode 601, and the lower bound $`E_{693} \ge 1.0466327`$.
  - `recheck_arb.py`: an independent recheck of every number in Theorems C and D in python-flint (Arb balls), including the two remainder budgets of $`10^-1500`$ in the proof of Theorem D, sharing no code with the Sage scripts. Exit status nonzero on any failure.
  - `mutants.toml` with `harness/mutate.py`: seven implementation mutants of `recheck_arb.py`, each of which must make the unchanged checks fail.

## Reproduce

```
cd verify
python3 -I recheck_arb.py                    # python-flint; a few seconds
python3 -I harness/mutate.py mutants.toml    # seven mutants, each rejected
sage -python certify.py                      # SageMath 10; a few seconds
sage -python constant.py                     # about 25 seconds
cd ../paper && latexmk -pdf oddpi.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
cd scripts && python3 -I mutate.py mutants.toml   # 41 mutants (long); then `lake build LeanProofs` again
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE). Mathlib is a pinned dependency (Apache-2.0), fetched by `lake`, not redistributed here.
