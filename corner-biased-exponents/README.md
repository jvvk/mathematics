# Universal exponents for corner percolation with biased line labels

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A corner percolation sample with biased line labels; the largest closed loop in the window is highlighted"></p>

<p align="center"><b>Biasing the line labels does not change Pete's exponents (1 + √17)/4 and (5 − √17)/4.</b><br><sub>Answers the question Gábor Pete singled out in Section 7 of <a href="https://doi.org/10.1214/07-AOP373">Ann. Probab. 36 (2008)</a>.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

On each vertical line of the square lattice keep every other unit edge, starting with the edges whose lower endpoint has even ordinate with probability $`p`$ and odd ordinate otherwise; do the same on horizontal lines with probability $`q`$, all choices independent. Every vertex has degree two. Let $`D`$ be the larger side of the bounding rectangle of a loop and $`\ell`$ its number of edges, and sample a typical loop of diameter $`n`$ by loop intensity.

**Theorem.** For all fixed $`0<p,q<1`$, almost surely every component is finite, and

$$P\{D(C_0)>n\}\asymp n^{-\gamma},\qquad E_{\mathrm{typical}}[\ell\mid D=n]\asymp n^{\delta}\quad(n\text{ odd}),\qquad \gamma=\tfrac{5-\sqrt{17}}{4},\ \delta=\tfrac{1+\sqrt{17}}{4},$$

with constants that may depend on the biases. Pete found these exponents for fair labels and singled out the possible vanishing of the dominant coefficient under biased labels. A four-dimensional recurrence reduces the question to the nonvanishing of its slowest mode, and vanishing would force a nonconstant rectifiable path in a level set of additive Brownian motion.

Preprint, 16 December 2026, not peer reviewed; open problem solved. Zenodo: [doi:10.5281/zenodo.25462946](https://doi.org/10.5281/zenodo.25462946), identical to this folder at the tag `corner-biased-exponents-v1` (version 1, [doi:10.5281/zenodo.25338187](https://doi.org/10.5281/zenodo.25338187), holds the same paper and Lean sources). Hexagon: [2612.02840](https://hexagonmath.org/2612.02840).

AI use: earlier project notes identified Pete's question and reported simulations for biased line labels; OpenAI Codex (GPT-6) developed the proofs, reviewed related work, drafted the text and wrote the Lean formalisation and verification code. The author directed the research and is responsible for the content.

## Contents

- `paper/`: `corner.tex` and `corner.pdf` (ten pages), the finite-scale supplement `discrete.tex` and `discrete.pdf` (two pages), and the editing inputs `main.tex`, `proof-map.tex`, `scope.tex` with `format.py`, which regenerates `corner.tex` from them.
- `lean/`: Lean 4 (v4.34.0, Mathlib pinned in `lake-manifest.json`), 207 modules. `Corner.full` proves the theorem for arbitrary biases and `Corner.exponents` states it with the integrand and radicals expanded; `lean/Target.lean` defines the events and quantifiers. Standard axioms only. `PROOF-GUIDE.md` maps every named result to its role. `Corner.lean` at the folder root is all 207 modules combined, and `lean/audit.py` checks it in one fresh Lean process (`lean/audit.txt`). Separate per-module build: `build-validation.log`; statement mutants: `mutation-validation.log`. Lean replaces the Brownian argument by a finite-scale obstruction; the box-limit interpretation and the phase-wise asymptotic are on paper.
- `verify/check.py` (SymPy): traces 1,343 excursion pairs with durations at most 12 and checks 224 duration and phase cases at $`p=1/3`$, $`q=2/5`$; recorded output `verify/results/finite-checks.txt`. Lean uses none of it.

## Reproduce

```
python3 verify/check.py                 # compare with verify/results/finite-checks.txt
cd lean && lake exe cache get && python3 audit.py      # combined check, Lean 4.34.0
sh verify.sh                            # per-module build
cd ../paper && pdflatex corner.tex && pdflatex corner.tex
```

## Licence

The paper and documentation are released under [CC BY 4.0](../LICENSE-PAPERS), the code and Lean sources under the [MIT licence](../LICENSE-CODE).
