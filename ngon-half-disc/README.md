# When does a random inscribed polygon cover half the disc?

<!-- visual:start -->
<p align="center"><img src="visual.svg" width="760" alt="A hexagon inscribed in a circle covering 0.82 of the disc, and a log plot of the certified failure probability 1 - p_n for n = 4 to 25 lying just above the line n / 2^(n-1)."></p>

<p align="center"><b>Join n random points on a circle in circular order. The polygon fails to cover half the disc with probability<br>1 − p<sub>n</sub> = n 2<sup>−(n−1)</sup> E R<sup>n−1</sup>, asymptotic to n / 2<sup>n−1</sup>, the chance that the points lie in a semicircle.</b><br><sub><a href="https://math.stackexchange.com/q/2388421">Mathematics Stack Exchange 2388421</a> (2017) · Lean 4 and certified computation</sub></p>

<p align="center"><sub><a href="paper">paper</a> · <a href="lean">Lean</a> · <a href="verify">code</a> · <a href="../">all results</a></sub></p>
<!-- visual:end -->

Choose $`n`$ points independently and uniformly on the unit circle and join them in circular order. [Mathematics Stack Exchange 2388421](https://math.stackexchange.com/q/2388421) (August 2017) asks for the probability $`p_n`$ that the polygon covers more than half of the disc. In the comments user856 reduced the area to $`\tfrac12\sum\sin\theta_i`$ over gaps uniform on a simplex, and Chris Culter's answer evaluated $`p_4\approx0.1264937239602`$ from a double integral. Nothing more was known.

**Results.** Write $`m=n-1`$ and $`q_n=1-p_n`$.

- $`p_1=p_2=p_3=0`$, and for $`n\ge4`$, $`p_n`$ is one explicit integral over a simplex of dimension $`n-2`$.
- $`q_n=\dfrac{n}{2^m}\,\mathbb E R^m`$, where $`R\ge1`$ is an explicit function of the normalised gaps other than the largest. Since $`R\ge1`$, $`q_n`$ is at least $`n/2^m`$, the probability that the points lie in a closed semicircle.
- $`q_n\sim n/2^m`$, $`m\bigl(2^mq_n/n-1\bigr)\to\pi^2/2`$, and with $`w=\pi^2`$,
  $`q_n=\dfrac{n}{2^m}\Bigl[1+\dfrac{w}{2m}+\dfrac{w(w-12)}{8m^2}+\dfrac{w(w^2+30w+168)}{48m^3}+O(m^{-4})\Bigr]`$.
- $`1-12n/2^{m}\le p_n\le1-n/2^{m}`$ for every $`n\ge26`$.
- $`p_4=0.126493723960229563174324314039927184784534718569`$ (correctly rounded to 48 places), and certified six-place intervals for $`5\le n\le25`$.

Preprint v1, 30 December 2026; not peer reviewed. Zenodo: [doi:10.5281/zenodo.25790870](https://doi.org/10.5281/zenodo.25790870). Hexagon: [2612.12237](https://hexagonmath.org/2612.12237). Everything except the 48 digits of $`p_4`$ and the six-place table is proved in Lean 4 (Mathlib, standard axioms only, 522 declarations audited); Lean also proves $`0.126493723960228<p_4<0.126493723960231`$ and its own interval for each $`5\le n\le25`$. The 48 digits and the table are certified computations (ball arithmetic; a C++ subdivision with a priori floating-point error bounds). The author used AI tools in this work: OpenAI's Codex (GPT-6.3-Astra) found the integral, the largest-gap identity, the asymptotics and the certificates, wrote the Lean formalisation, and refereed the draft; Anthropic's Claude (Opus 5.5) rebuilt and mutation-tested the Lean, wrote the independent checks, checked the referee's findings against the sources and drafted the text. The author is responsible for the content.

## Contents

- `paper/`: `note.tex`, `note.pdf` (7 pages), and `make_visual.py`, which draws `visual.svg`.
- `verify/certificates/` (Codex): `solution.md`, the full derivation; `certify.cpp`, the subdivision certificate for the table (`table.txt`); `quadrilateral.py`, the 48-digit $`p_4`$; `asymptotic.py`, the expansion coefficients (`coefficients.txt`); `check.py`, constants, rounding margins and a check that the paper's table is the outward rounding of `table.txt` (`checks.txt`); `reproduce.sh`, which regenerates everything into `out/` and compares it with the archive.
- `verify/independent/` (Claude, sharing no code with the certificates): `expansion.py`, the coefficients by a separate symbolic route; `p4_cube.py`, $`p_4`$ by tanh-sinh quadrature of the cube formula (28 digits); `recheck.py`, Monte Carlo with $`2\times10^7`$ trials for seven values of $`n`$, with a 3-standard-error acceptance rule.
- `verify/mutants/`: eight planted errors in the claims these scripts check (`mutants.toml`, runner `run_checks.sh`), all rejected (`mutation-run.txt`).
- `lean/`: the Lean project; `lean/README.md` maps results to Lean names, and `LeanProofs/NgonHalfDisc/STATUS.md` is Codex's account of the formalisation.

## Reproduce

Requirements: Python 3.11 or later with NumPy, SciPy, SymPy, mpmath and python-flint; a C++17 compiler; Lean via `elan`; LaTeX.

```
cd verify/independent && python3 expansion.py && python3 p4_cube.py && python3 recheck.py   # each exits 1 on disagreement
cd ../certificates && sh reproduce.sh                       # hours: the full-depth table; compares out/ with the archive
cd .. && python3 mutants/mutate.py mutants/mutants.toml       # 8 of 8 rejected (from verify/)
cd ../lean && lake exe cache get && lake build                # see lean/README.md
lake env lean CheckClaims.lean                                # 522 declarations, standard axioms only
cd scripts && python3 mutate.py mutants.toml                  # 14 of 14 rejected
cd ../../paper && latexmk -pdf note.tex
```

## Licence

Text and figures CC BY 4.0; code MIT; vendored Lean files keep their own licences (see `lean/LICENSES`).
