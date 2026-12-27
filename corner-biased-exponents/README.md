# Universal exponents for corner percolation with biased line labels

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A corner percolation sample with biased line labels; the largest closed loop in the window is highlighted"></p>

<p align="center"><b>Biasing the line labels does not change Pete's exponents (1 + √17)/4 and (5 − √17)/4.</b><br><sub>On the question Gábor Pete singled out in Section 7 of <a href="https://doi.org/10.1214/07-AOP373">Ann. Probab. 36 (2008)</a>, reported answered for a common bias other than 1/2 in a preprint of Zixuan He (<a href="https://doi.org/10.5281/zenodo.25181279">Zenodo, 14 Dec 2026</a>, removed by Zenodo on 18 Dec 2026); this paper adds unequal biases, the diameter-tail exponent and the exponent of the mean length at exact diameter.</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

On each vertical line of the square lattice keep every other unit edge, starting with the edges whose lower endpoint has even ordinate with probability $`p`$ and odd ordinate otherwise; do the same on horizontal lines with probability $`q`$, all choices independent. Every vertex has degree two. Let $`D`$ be the larger side of the bounding rectangle of a loop and $`\ell`$ its number of edges, and sample a typical loop of diameter $`n`$ by loop intensity.

**Theorem.** For all fixed $`0<p,q<1`$, almost surely every component is finite, and

$$P\{D(C_0)>n\}\asymp n^{-\gamma},\qquad E_{\mathrm{typical}}[\ell\mid D=n]\asymp n^{\delta}\quad(n\text{ odd}),\qquad \gamma=\tfrac{5-\sqrt{17}}{4},\ \delta=\tfrac{1+\sqrt{17}}{4},$$

with constants that may depend on the biases. Pete found these exponents for fair labels and singled out the possible vanishing of the dominant coefficient under biased labels. For a common bias $`p=q\ne 1/2`$, Zixuan He ([doi:10.5281/zenodo.25181279](https://doi.org/10.5281/zenodo.25181279), 14 December 2026; Zenodo removed the record on 18 December 2026; only its abstract was seen, retrieved from OpenAlex in December 2026, which no longer returns it) reported that the leading coefficient of the mean contour length at exact excursion height does not vanish, two days before version 1 of this paper and by a different argument; version 1 did not cite him. What is new here is $`p\ne q`$; the exponent $`\gamma`$ of the diameter tail and the exponent $`\delta`$ of the mean length at exact diameter; almost sure finiteness for $`p\ne q`$ (Pete notes in Section 7 that his finiteness proof goes through for a common bias); and the Lean proof. A four-dimensional recurrence reduces the question to the nonvanishing of its slowest mode, and vanishing would force a nonconstant rectifiable path in a level set of additive Brownian motion.

Preprint v3, 27 December 2026 (v2: 21 December 2026; v1: 16 December 2026), not peer reviewed; extends the answer to Pete's question that He reported for a common bias (Pete proved the fair case). Version 2 cites He's two December 2026 preprints and restates the contribution accordingly; the mathematics, the Lean proof and the checks are unchanged. Zenodo: [doi:10.5281/zenodo.25338186](https://doi.org/10.5281/zenodo.25338186) (all versions; v1 is [25338187](https://doi.org/10.5281/zenodo.25338187) and v1.1, identical to the tag `corner-biased-exponents-v1`, is [25462946](https://doi.org/10.5281/zenodo.25462946); v2 is [25499864](https://doi.org/10.5281/zenodo.25499864); v3 is [25671441](https://doi.org/10.5281/zenodo.25671441)). Version 3 credits Pete with the fair case, presents He's results as reported in abstracts that can no longer be retrieved, and records Zenodo's removal of his records; the mathematics is unchanged. Hexagon: [2612.02840](https://hexagonmath.org/2612.02840).

AI use: earlier project notes identified Pete's question and reported simulations for biased line labels; OpenAI Codex (GPT-6) developed the proofs, reviewed related work, drafted the text and wrote the Lean formalisation and verification code. The related-work review for v1 missed He's preprints; a reading of the released paper by Claude Opus 5.5 (Anthropic) found them, and Claude drafted version 2. The author directed the research and is responsible for the content.

## Contents

- `paper/`: `corner.tex` and `corner.pdf` (eleven pages), the finite-scale supplement `discrete.tex` and `discrete.pdf` (two pages), and the editing inputs `main.tex`, `proof-map.tex`, `scope.tex` with `format.py`, which regenerates `corner.tex` from them.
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
