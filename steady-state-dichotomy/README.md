# A determinant dichotomy for quadratic zero-one systems

<!-- visual:start -->
<p align="center"><img src="https://raw.githubusercontent.com/jvvk/jvvk/2c8c0a471a4eca97ef8c252419e874f69e25e3cf/assets/steady-states.svg" width="760" alt="A determinant dichotomy for quadratic zero-one systems"></p>

<p align="center"><b>For three-species quadratic zero-one networks in the strict sign class with a nonzero determinant, one 3 × 3 determinant of quadratic rate constants decides the global dynamics: negative means an absorbing box and, for regular systems, an odd number of steady states; positive means finite-time escape and, for regular systems, an even number. Four and five steady states are attained, with seven and eight reactions.</b><br><sub>Partial answer to Tang and Zhang's question · both extreme examples in Lean</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean proof</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Tang and Zhang ([arXiv:2608.01116](https://arxiv.org/abs/2608.01116)) proved by computer classification that a three-species quadratic zero-one reaction network with six reactions has at most three nondegenerate positive steady states, and asked why; Bernstein's theorem allows five. This paper studies the sign class behind their question: three-variable quadratic systems in which a monomial's coefficient in the $`i`$-th equation is negative exactly when the monomial contains $`x_{i}`$.

- **Theorem 2.1 (the dichotomy).** For systems with all 21 admissible coefficients nonzero, let $`B`$ be the 3 × 3 matrix of quadratic coefficients and $`\Delta = \det B \ne 0`$. If $`\Delta < 0`$, every positive solution is global, a box absorbs every trajectory, the Brouwer degree is $`-1`$, and a regular system has 1, 3 or 5 positive steady states. If $`\Delta > 0`$, an open set of initial conditions escapes in finite time, the degree is `0`, and the count is 0, 2 or 4.
- **Corollary 2.2.** The bound four in the escape region holds for sparse systems too, and it is sharp.
- **Section 5.** An elementary seven-reaction network with integer rates has exactly four positive steady states, two of them stable, coexisting with an explicit finite-time escape region.
- **Theorem 6.1.** An eight-reaction network has exactly five positive steady states (the Bernstein bound), three of them stable; its determinant is negative, as the dichotomy requires.

Odd parity in the dissipative case is already part of the degree framework of Conradi, Feliu, Mincheva and Wiuf, and the vertex technique is due to Belta–Habets and Ben Sassi–Girard; the paper's contribution is the coefficient-level combination for this sign class, the sharp bound, the link to finite-time escape, and the two extreme examples. The attainment and minimality claims concern zero-one networks; with larger stoichiometric coefficients, an unrefereed October 2026 deposit (Zenodo [10.5281/zenodo.23146115](https://doi.org/10.5281/zenodo.23146115)) claims four states with five reactions, the case Banaji and Feliu left open. Whether five steady states need eight zero-one reactions or already occur with seven is open.

Preprint v3, 20 November 2026 (v1: 20 October 2026), not peer reviewed. Zenodo: [doi:10.5281/zenodo.24406573](https://doi.org/10.5281/zenodo.24406573), identical to this folder at tag `steady-state-dichotomy-v3`. This version predates the author's line-by-line read. Both extreme examples (exact steady-state sets, root intervals and Jacobian signs) are formally verified in Lean 4 (`lean/`, standard axioms only); the dichotomy itself is proved by hand from standard degree theory, and the stability counts are exact Routh–Hurwitz certificates (`verify_dichotomy.py` for the seven-reaction network, `certify_five.py` for the five-state network). Two AI tools were used in this work under the author's direction (OpenAI Codex and Claude, Anthropic), as described in the paper's acknowledgements, and the author is responsible for its content.


**Version 3** (20 November 2026, tag `steady-state-dichotomy-v3`): after a further literature search, the introduction cites Banaji and Feliu (J. Math. Biol. 2026), Phillipson and Rojas (arXiv:1011.4128), the October 2026 Zenodo deposit above and Takimoto's certificate for Tang and Zhang's 375 six-reaction networks, and every least-reaction-count statement now says it concerns zero-one networks. No theorem, proof, example, certificate or Lean file has changed.

**Version 2** (25 October 2026, tag `steady-state-dichotomy-v2`): after a Codex referee report, Corollary 2.3 assumes $`\Delta \ne 0`$ (its proof needs it); the five-state stability claim, which v1 called exact but checked in 60-digit arithmetic, is now certified exactly (`verify/certify_five.py`); the banner states the theorem's hypotheses; the Lean statements are described as transcribed mass-action systems; the mutation harness accepts only errors in the mutated file; the reproduce commands no longer hide failures behind `tail`. The theorem and the examples are unchanged.

## Contents

- `paper/`: `steady-state-dichotomy.tex` and `steady-state-dichotomy.pdf`.
- `verify/` (Python 3 with SymPy):
  - `recheck_paper.py`: an independent recheck of every finite claim in the paper from the reaction lists (37 checks: the mass-action systems, eliminants, root counts, determinant signs, the escape region and its time bound, the five-state network, Routh–Hurwitz stability counts, the last evaluated at 60 digits; the exact certificate is `certify_five.py`). Shares no code with the verifier. About 1 second.
  - `certify_five.py`: exact stability certificate for the five-state network (rational isolating intervals and Sturm sign certificates for each Routh–Hurwitz quantity). Under a minute.
  - `verify_dichotomy.py`, `certify_exact.py`: the exact verifier. For strict examples with $`N = 0, \dots , 4`$ positive states (`strict_*.json`) it rebuilds the exact root certificates (`certificate_*.json`) and checks the determinant signs, degree sums and the inward or outward barrier inequalities; `dichotomy_evidence.json` is its output. About 1 second.
- `lean/`: a Lake project pinned to Lean 4.34.0 and Mathlib v4.34.0; `lean/README.md` maps results to Lean names, `CheckClaims.lean` prints their axioms, `scripts/mutants.py` runs the 21 mutation tests.

## Reproduce

```
cd verify && python3 recheck_paper.py && python3 verify_dichotomy.py && python3 certify_five.py
cd ../paper && latexmk -pdf steady-state-dichotomy.tex
cd ../lean && lake exe cache get && lake build LeanProofs && lake env lean CheckClaims.lean
```

## Licence

The paper is released under [CC BY 4.0](../LICENSE-PAPERS), the code under the [MIT licence](../LICENSE-CODE).
