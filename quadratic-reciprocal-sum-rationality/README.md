# When is Σ 1/(an² + bn + c) rational? The answer when a divides b

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A grid of cases by the sign of D and whether a divides b. With a dividing b the sum is transcendental for D below zero, D equal to zero and D a positive nonsquare (the new case, from Schanuel). For D a positive square it is rational exactly when D = k²a², otherwise transcendental. With a not dividing b and D not a positive square the question is open."></p>

<p align="center"><b>For integers a ≠ 0, b, c, the sum S = Σₙ≥₁ 1/(an² + bn + c) is rational only when it telescopes (D = b² − 4ac = k²a²),<br>whenever a divides b or D is a positive square; otherwise S is transcendental. New: a positive nonsquare D with a | b, from Schanuel's theorem.</b><br><sub>Partial answer to <a href="https://mathoverflow.net/q/498167">MathOverflow 498167</a> · every case formally verified in Lean, cited theorems as hypotheses</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Frank asked on [MathOverflow 498167](https://mathoverflow.net/q/498167) (2025): for integers $`a \ne 0, b, c`$ with $`an^2 + bn + c \ne 0`$ for $`n \ge 1`$, is $`S = \sum_{n\ge1} 1/(an^2+bn+c)`$ rational only when $`D = b^2 - 4ac = k^2a^2`$ for a positive integer $`k`$, the case in which the series telescopes?

**Theorem.** (a) If $`D = k^2a^2`$, $`S`$ is rational. (b) If $`D`$ is any other positive square, $`S`$ is transcendental. If $`a \mid b`$, $`S`$ is transcendental also when (c) $`D < 0`$, (d) $`D = 0`$, or (e) $`D > 0`$ is not a square.

So the converse holds whenever $`a \mid b`$ or $`D`$ is a positive square. Parts (a) to (d) were in [our earlier answer](https://mathoverflow.net/a/516262), from Adhikari–Saradha–Shorey–Tijdeman, Nesterenko and the transcendence of π. Part (e) is new: with $`x = b/(2a) \in \tfrac12\mathbb Z`$ and $`d = \sqrt D/(2|a|)`$, the bilateral cotangent sum gives $`S = \tfrac{1}{2a}\cdot\tfrac{\pi}{2d}\bigl(\cot\pi(u-d) - \cot\pi(u+d)\bigr) + \text{rational}`$, a nonzero algebraic rational function of $`E = e^{2\pi i d}`$ times π, and Schanuel's theorem (proved by OpenAI in December 2026) makes π and $`E`$ algebraically independent. For example $`\sum_{n\ge1} 1/(n^2-2) = \tfrac14 - \pi\cot(\pi\sqrt2)/(2\sqrt2)`$ is transcendental. Open: $`a \nmid b`$ with $`D`$ not a positive square, such as $`\sum 1/(3n+1)^2`$.

Preprint v1, 29 December 2026, not peer reviewed. Zenodo: [doi:10.5281/zenodo.25766582](https://doi.org/10.5281/zenodo.25766582). Hexagon: [2612.11523](https://hexagonmath.org/2612.11523). Partial progress. All five parts are proved in Lean 4 (`lean/`, standard axioms only), with the cited theorems (Schanuel, copied verbatim from OpenAI's formal statement; Nesterenko; Lindemann; the degree-two criterion of Adhikari–Saradha–Shorey–Tijdeman, which Google DeepMind's formalisation of Yuan–Li proves in Lean) as named hypotheses. The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found the argument for part (e); Anthropic's Claude (Opus 5.5) checked it, wrote the Lean formalisation and the numerical checks, and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` (5 pages), and `make_visual.py`, which draws `visual.svg`.
- `lean/`: a Lake project pinned to Lean 4.36.0 and Mathlib v4.36.0. `lean/README.md` maps each part to its Lean name; `CheckClaims.lean` prints the axioms of each; `scripts/` holds two mutation suites (14 and 4 mutants, all rejected) and their run summaries.
- `verify/check.py`: numerical and exact checks of the formulas (the bilateral sum and its exponential form to 40 digits at real and imaginary d, the two examples, exact telescoped values against the sums, the square-case factorisation and congruence, the reindexing from n ≥ 1 to n ≥ 0), with three mutants that must fail (`check.log`, `mutants.log`). Needs `mpmath`.

## Reproduce

```
cd verify && python3 check.py                     # about 5 seconds
cd ../paper && latexmk -pdf note.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
